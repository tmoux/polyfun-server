module

public import Std.Http.Transport
public import Std.Sync.Semaphore
public import PolyFunServer.Tls.Ffi

/-!
# Sans-I/O `Std.Http.Transport` over OpenSSL memory BIOs

Wraps any `[Std.Http.Transport t]` (TCP sockets, in-memory mocks, etc.) with an OpenSSL
`TlsEngine`, serializing encryption and `wbio` drains under an async FIFO binary semaphore
(`Std.Semaphore 1`) so TLS record sequence ordering is preserved under concurrent I/O.
-/

public section

namespace PolyFunServer.Tls

open Std.Async

/-- Maximum plaintext slice encrypted per `SSL_write` call so `wbio` memory stays bounded. -/
private def maxWriteSlice : Nat := 65536

/-- Maximum decrypted bytes requested per `SSL_read` call (bounded to avoid eager allocation). -/
private def maxPlainRead : Nat := 65536

/-- Error message emitted when a TLS handshake exceeds its deadline. -/
def handshakeTimeoutErrorMsg : String := "TLS handshake timed out"

/-- Asynchronous TLS channel layering an OpenSSL memory-BIO engine over an underlying transport. -/
structure TlsChannel (t : Type) where
  /-- Underlying byte-stream transport (TCP socket, mock channel, etc.). -/
  transport : t
  /-- In-memory OpenSSL TLS state machine. -/
  engine : TlsEngine
  /-- Async FIFO binary semaphore serializing `SSL_write` and `wbio` drains onto `transport`. -/
  writeSem : Std.Semaphore
  /-- Idempotent close guard. -/
  closed : IO.Ref Bool

namespace TlsChannel

/-- Wrap an accepted transport with a server-mode OpenSSL memory-BIO engine. -/
def accept {t : Type} (ctx : TlsServerCtx) (transport : t) : IO (TlsChannel t) := do
  let engine ← tlsEngineNewServer ctx
  let writeSem ← Std.Semaphore.new 1
  let closed ← IO.mkRef false
  pure { transport, engine, writeSem, closed }

/-- Wrap a connected transport with a client-mode OpenSSL memory-BIO engine. -/
def connect {t : Type} (ctx : TlsClientCtx) (transport : t) (serverName : String) :
    IO (TlsChannel t) := do
  let engine ← tlsEngineNewClient ctx serverName
  let writeSem ← Std.Semaphore.new 1
  let closed ← IO.mkRef false
  pure { transport, engine, writeSem, closed }

/-- Run `action` while holding the channel's async FIFO write lock. -/
private def withWriteLock {t α : Type} (ch : TlsChannel t) (action : Async α) : Async α := do
  await (← ch.writeSem.acquire)
  try action finally ch.writeSem.release

/-- Race `base` against optional cancellation and deadline selectors. -/
private def selectWithCancelAndDeadline {α : Type} (base : Array (Selectable α))
    (deadlineMs? : Option Nat) (cancel? : Option (Selector Unit))
    (onCancel : Async α) : Async α := do
  let mut sels := base
  if let some cancelSel := cancel? then
    sels := sels.push (.case cancelSel fun _ ↦ onCancel)
  if let some dl := deadlineMs? then
    let now ← IO.monoMsNow
    if now ≥ dl then throw (IO.userError handshakeTimeoutErrorMsg)
    let sleepSel ← Selector.sleep (.ofNat (min (dl - now) (UInt64.size - 1)))
    sels := sels.push (.case sleepSel fun _ ↦ throw (IO.userError handshakeTimeoutErrorMsg))
  Selectable.one sels

/-- Drain pending encrypted bytes from `wbio` and send them on `transport` (caller holds lock). -/
private def flushOutUnlocked {t : Type} [Std.Http.Transport t]
    (ch : TlsChannel t) : Async Unit := do
  let out ← tlsEngineDrainOut ch.engine
  if !out.isEmpty then Std.Http.Transport.sendAll ch.transport #[out]

/-- Drain pending encrypted bytes from `wbio` and send them in order under `writeSem`. -/
private def flushOut {t : Type} [Std.Http.Transport t] (ch : TlsChannel t) : Async Unit :=
  ch.withWriteLock ch.flushOutUnlocked

/-- Flush pending handshake output bounded by `deadlineMs?` and `cancel?`. -/
private def flushOutBounded {t : Type} [Std.Http.Transport t] (ch : TlsChannel t)
    (deadlineMs? : Option Nat) (cancel? : Option (Selector Unit)) : Async Unit := do
  if deadlineMs?.isNone && cancel?.isNone then return ← ch.flushOut
  let prom ← (IO.Promise.new (α := Except IO.Error Unit) : IO _)
  let claimed ← (IO.mkRef false : IO (IO.Ref Bool))
  let base : Array (Selectable Unit) :=
    #[.case { tryFn := pure none
              registerFn := fun w ↦
                IO.chainTask prom.result? fun
                  | none => pure ()
                  | some r => w.race (pure ()) (fun p ↦ p.resolve r)
              unregisterFn := pure () } (fun () ↦ pure ())]
  Std.Async.background do
    let res ← try pure (Except.ok (← ch.flushOut)) catch err => pure (Except.error err)
    if !(← (claimed.swap true : IO Bool)) then prom.resolve res
  try
    selectWithCancelAndDeadline base deadlineMs? cancel?
      (throw (IO.userError "TLS handshake cancelled"))
  finally let _ ← (claimed.swap true : IO Bool)

/-- Read one encrypted wire chunk during handshake, honoring optional timeout and cancellation. -/
private def recvHandshakeChunk {t : Type} [Std.Http.Transport t] (ch : TlsChannel t)
    (deadlineMs? : Option Nat) (cancel? : Option (Selector Unit)) : Async (Option ByteArray) := do
  if deadlineMs?.isNone && cancel?.isNone then
    return ← Std.Http.Transport.recv ch.transport 16384
  let base : Array (Selectable (Option (Option ByteArray))) :=
    #[.case (Std.Http.Transport.recvSelector ch.transport 16384) (fun x ↦ pure (some x))]
  match ← selectWithCancelAndDeadline base deadlineMs? cancel? (pure none) with
  | some chunk => pure chunk
  | none => throw (IO.userError "TLS handshake cancelled")

/-- Drive the TLS handshake to completion over `ch.transport` with optional deadline and cancel
selector. Always flushes any queued final TLS flight (e.g. Finished) before exiting, and
best-effort flushes TLS alerts when `tlsEngineHandshakeStep` itself fails. -/
def handshake {t : Type} [Std.Http.Transport t] (ch : TlsChannel t)
    (timeoutMs? : Option Nat := none) (cancel? : Option (Selector Unit) := none) :
    Async Unit := do
  let deadlineMs? ← match timeoutMs? with
    | none => pure none
    | some 0 => throw (IO.userError handshakeTimeoutErrorMsg)
    | some ms => pure (some ((← IO.monoMsNow) + ms))
  for _ in [0:4096] do
    let (done, hasOut) ←
      try tlsEngineHandshakeStep ch.engine
      catch err =>
        try ch.flushOutBounded deadlineMs? cancel? catch _ => pure ()
        throw err
    if hasOut then ch.flushOutBounded deadlineMs? cancel?
    if done then return ()
    match ← ch.recvHandshakeChunk deadlineMs? cancel? with
    | none => throw (IO.userError "TLS handshake failed: unexpected EOF")
    | some raw =>
      if raw.isEmpty then throw (IO.userError "TLS handshake failed: unexpected EOF")
      tlsEngineFeed ch.engine raw
  throw (IO.userError "TLS handshake exceeded step limit")

/-- Clamp requested plaintext and wire receive sizes for `SSL_read` and `Transport.recv`. -/
private def clampSizes (expect : UInt64) : UInt32 × UInt64 :=
  let maxBytes : UInt32 := (max 1 (min expect.toNat maxPlainRead)).toUInt32
  let wireSize : UInt64 := max 4096 (min expect 65536)
  (maxBytes, wireSize)

/-- Run `SSL_read`, best-effort flushing `wbio` on errors (fatal alerts) and on `close_notify`
(`status == 2`) so a peer closing immediately after `close_notify` cannot mask clean EOF. -/
private def readEngine {t : Type} [Std.Http.Transport t] (ch : TlsChannel t)
    (maxBytes : UInt32) : Async (UInt8 × ByteArray) := do
  let (status, plain, hasOut) ←
    try tlsEngineRead ch.engine maxBytes
    catch err =>
      try ch.flushOut catch _ => pure ()
      throw err
  if hasOut then
    if status == 2 then
      try ch.flushOut catch _ => pure ()
    else
      ch.flushOut
  pure (status, plain)

/-- Notify OpenSSL of underlying transport EOF and distinguish authenticated `close_notify`
(`none`) from unauthenticated truncation (throws `IO.Error`). -/
private def handleTransportEof {t : Type} [Std.Http.Transport t] (ch : TlsChannel t)
    (maxBytes : UInt32) : Async (Option ByteArray) := do
  tlsEngineSignalEof ch.engine
  let (status, plain) ← ch.readEngine maxBytes
  match status with
  | 0 => return some plain
  | 2 => return none
  | _ => throw (IO.userError "TLS read failed: unexpected EOF without close_notify")

/-- Receive decrypted plaintext bytes, looping on `WANT_READ` so `some #[]` is never returned. -/
def recv {t : Type} [Std.Http.Transport t] (ch : TlsChannel t) (expect : UInt64) :
    Async (Option ByteArray) := do
  let (maxBytes, wireSize) := clampSizes expect
  repeat
    let (status, plain) ← ch.readEngine maxBytes
    match status with
    | 0 => if !plain.isEmpty then return some plain
    | 2 => return none
    | _ =>
      match ← Std.Http.Transport.recv ch.transport wireSize with
      | none => return ← ch.handleTransportEof maxBytes
      | some raw =>
        if raw.isEmpty then return ← ch.handleTransportEof maxBytes
        tlsEngineFeed ch.engine raw
  return none

/-- Feed ciphertext received from a selector and run one non-blocking `SSL_read` step. -/
private def feedAndRead {t : Type} [Std.Http.Transport t] (ch : TlsChannel t)
    (maxBytes : UInt32) (raw? : Option ByteArray) : Async (Option ByteArray) := do
  match raw? with
  | none => ch.handleTransportEof maxBytes
  | some raw =>
    if raw.isEmpty then ch.handleTransportEof maxBytes
    else
      tlsEngineFeed ch.engine raw
      let (status, plain) ← ch.readEngine maxBytes
      match status with
      | 0 => return some plain
      | 2 => return none
      | _ => return some ByteArray.empty

/-- Build a cancellable `Selector` draining buffered plaintext before polling `ch.transport`.
May yield `some #[]` when `SSL_read` returns `WANT_READ` after consuming wire bytes (e.g. partial
TLS records or post-handshake control messages) so callers remain timer- and cancel-responsive. -/
def recvSelector {t : Type} [Std.Http.Transport t] (ch : TlsChannel t) (expect : UInt64) :
    Selector (Option ByteArray) :=
  let (maxBytes, wireSize) := clampSizes expect
  let sub := Std.Http.Transport.recvSelector ch.transport wireSize
  { tryFn := do
      let (status, plain) ← ch.readEngine maxBytes
      match status with
      | 0 => return some (some plain)
      | 2 => return some none
      | _ =>
        for _ in [0:16] do
          match ← sub.tryFn with
          | none => return none
          | some raw? =>
            match ← ch.feedAndRead maxBytes raw? with
            | some bs => if !bs.isEmpty then return some (some bs)
            | none => return some none
        return some (some ByteArray.empty)
    registerFn := fun waiter ↦ do
      let innerProm ← IO.Promise.new (α := Except IO.Error (Option ByteArray))
      sub.registerFn (waiter.withPromise innerProm)
      discard <| IO.bindTask (t := innerProm.result?) fun
        | none => return Task.pure (.ok ())
        | some res =>
          let deliver : Async Unit := do
            try
              let raw? ← IO.ofExcept res
              waiter.promise.resolve (.ok (← ch.feedAndRead maxBytes raw?))
            catch err =>
              waiter.promise.resolve (.error err)
          deliver.toBaseIO
    unregisterFn := sub.unregisterFn }

/-- Encrypt and flush `chunks` in bounded ≤ 64 KiB slices atomically under `writeSem`. -/
def sendAll {t : Type} [Std.Http.Transport t] (ch : TlsChannel t) (chunks : Array ByteArray) :
    Async Unit := do
  for chunk in chunks do
    let mut off := 0
    while off < chunk.size do
      let stop := min (off + maxWriteSlice) chunk.size
      let slice := if off == 0 && stop == chunk.size then chunk else chunk.extract off stop
      ch.withWriteLock do
        tlsEngineWrite ch.engine slice
        ch.flushOutUnlocked
      off := stop

/-- Send TLS `close_notify` and half-close the underlying transport under `writeSem`. -/
def shutdown {t : Type} [Std.Http.Transport t] (ch : TlsChannel t) : Async Bool :=
  ch.withWriteLock do
    if ← ch.closed.get then return false
    try
      let _ ← tlsEngineShutdown ch.engine
      ch.flushOutUnlocked
      Std.Http.Transport.shutdown ch.transport
    catch _ =>
      pure false

/-- Idempotently free the OpenSSL engine and close the underlying transport. -/
def close {t : Type} [Std.Http.Transport t] (ch : TlsChannel t) : IO Unit := do
  if !(← ch.closed.swap true) then
    try tlsEngineClose ch.engine catch _ => pure ()
    try Std.Http.Transport.close ch.transport catch _ => pure ()

end TlsChannel

instance {t : Type} [Std.Http.Transport t] : Std.Http.Transport (TlsChannel t) where
  recv := TlsChannel.recv
  sendAll := TlsChannel.sendAll
  recvSelector := TlsChannel.recvSelector
  close := TlsChannel.close
  shutdown := TlsChannel.shutdown

end PolyFunServer.Tls
