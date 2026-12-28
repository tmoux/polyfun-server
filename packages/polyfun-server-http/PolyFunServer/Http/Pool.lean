module

public import Std.Sync.Mutex
public import PolyFunServer.Http.Client

/-!
# HTTP/1.1 keep-alive connection pool (`TransportPool` / `HttpPool`)

Reuses persistent connections over any `[Std.Http.Transport t]` across requests to a single
upstream origin, evicting expired idle sockets on both acquire and release and retrying
idempotent requests cleanly when a previously pooled connection fails before receiving bytes.
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api Std.Async

/-- Configuration for a `TransportPool` / `HttpPool`. -/
structure PoolConfig where
  /-- Underlying client configuration (target address, body limits, timeouts). -/
  client : ClientConfig
  /-- Maximum number of idle keep-alive connections retained in the pool. -/
  maxIdle : Nat := 8
  /-- Maximum idle age in milliseconds before a pooled connection is evicted and closed. -/
  idleTimeoutMs : Nat := 30000
  /-- Number of retries allowed when a reused pooled connection fails on an idempotent request
  before receiving any response bytes. -/
  maxRetriesOnStale : Nat := 1
  /-- Optional upper bound on simultaneous in-flight requests through the pool (`none` = none). -/
  maxInFlight : Option Nat := none
  /-- Optional timeout in milliseconds while waiting for an in-flight slot (`none` = wait). -/
  acquireTimeoutMs : Option Nat := some 5000
  /-- Monotonic millisecond clock for idle expiration (defaults to `IO.monoMsNow`). -/
  clockMs : IO Nat := IO.monoMsNow

private structure PooledConn (t : Type) where
  conn : t
  lastUsedMs : Nat

private structure PoolState (t : Type) where
  idle : Array (PooledConn t) := #[]
  closed : Bool := false
  inFlight : Nat := 0
  nextWaiterId : Nat := 0
  waiters : Array (Nat × IO.Promise Bool) := #[]

/-- Thread-safe HTTP/1.1 keep-alive connection pool parameterized over `[Std.Http.Transport t]`. -/
structure TransportPool (t : Type) where
  /-- Pool configuration. -/
  config : PoolConfig
  /-- Dialer establishing a fresh transport connection respecting an optional connect timeout. -/
  dial : Option Nat → Async (Except TransportError t)
  private state : Std.Mutex (PoolState t)

/-- TCP specialization of `TransportPool`. -/
abbrev HttpPool := TransportPool Std.Async.TCP.Socket.Client

/-- Return `true` for RFC 9110 idempotent HTTP methods safe to retry on a stale connection. -/
def isIdempotentMethod : Std.Http.Method → Bool
  | .get | .head | .put | .delete | .options | .trace => true
  | _ => false

/-- Return `true` for transport errors indicative of a peer-closed stale pooled connection. -/
def isRetryableStaleError : TransportError → Bool
  | .ioError _ => true
  | .protocolError msg => msg == errClosedBeforeHeaders || msg == errUnexpectedEof
  | _ => false

namespace TransportPool

private def closeQuiet {t : Type} [Std.Http.Transport t] (conn : t) : IO Unit :=
  try (Std.Http.Transport.close conn : IO Unit) catch _ => pure ()

/-- Allocate a new empty `TransportPool` using `dial` for fresh connections. -/
def new {t : Type} (config : PoolConfig)
    (dial : Option Nat → Async (Except TransportError t)) : IO (TransportPool t) := do
  let st ← Std.Mutex.new ({} : PoolState t)
  pure ⟨config, dial, st⟩

/-- Current number of callers waiting for an in-flight pool slot. -/
def waiterCount {t : Type} (pool : TransportPool t) : IO Nat :=
  pool.state.atomically do pure (← get).waiters.size

/-- Close all idle connections in the pool, mark it closed, and wake blocked slot waiters. -/
def close {t : Type} [Std.Http.Transport t] (pool : TransportPool t) : IO Unit := do
  let toClose ← pool.state.atomically do
    let st ← get
    set ({ st with idle := #[], closed := true, waiters := #[] } : PoolState t)
    for (_, prom) in st.waiters do
      prom.resolve false
    pure st.idle
  for entry in toClose do
    closeQuiet entry.conn

/-- Bracket an `IO` computation with a `TransportPool`, closing all pooled connections on exit. -/
def withPool {t α : Type} [Std.Http.Transport t] (config : PoolConfig)
    (dial : Option Nat → Async (Except TransportError t))
    (f : TransportPool t → IO α) : IO α := do
  let pool ← TransportPool.new config dial
  try f pool finally pool.close

/-- Release one in-flight slot, transferring ownership directly to the oldest waiter if open. -/
private def releaseSlot {t : Type} (pool : TransportPool t) : IO Unit := do
  if pool.config.maxInFlight.isNone then return ()
  pool.state.atomically do
    let st ← get
    if !st.closed && !st.waiters.isEmpty then
      match st.waiters[0]? with
      | some (_, prom) =>
        set { st with waiters := st.waiters.extract 1 st.waiters.size }
        prom.resolve true
      | none =>
        set { st with inFlight := st.inFlight - 1 }
    else
      set { st with inFlight := st.inFlight - 1 }

private def tryAcquireSlot {t : Type} (pool : TransportPool t) (cap : Nat)
    (eff? : Option Nat) : IO (Sum (Except TransportError Unit) (Nat × IO.Promise Bool)) :=
  pool.state.atomically do
    let st ← get
    if st.closed then
      pure (.inl (.error (.ioError "HTTP connection pool is closed")))
    else if cap == 0 then
      pure (.inl (.error (.ioError "HTTP connection pool maxInFlight is 0")))
    else if st.inFlight < cap then
      set { st with inFlight := st.inFlight + 1 }
      pure (.inl (.ok ()))
    else if eff? == some 0 then
      pure (.inl (.error .timedOut))
    else
      let wid := st.nextWaiterId
      let prom ← liftM (IO.Promise.new : IO (IO.Promise Bool))
      set { st with nextWaiterId := wid + 1, waiters := st.waiters.push (wid, prom) }
      pure (.inr (wid, prom))

private def cancelWaiter {t : Type} (pool : TransportPool t) (wid : Nat)
    (prom : IO.Promise Bool) (retErr : TransportError) : IO (Except TransportError Unit) := do
  let stillQueued ← pool.state.atomically do
    let st ← get
    let filtered := st.waiters.filter (fun (id, _) ↦ id != wid)
    if filtered.size < st.waiters.size then
      set { st with waiters := filtered }
      pure true
    else
      pure false
  if stillQueued then return .error retErr
  match prom.result?.get with
  | some true =>
    releaseSlot pool
    return .error retErr
  | _ => return .error (.ioError "HTTP connection pool is closed")

private def acquireSlotAsync {t : Type} (pool : TransportPool t) (deadlineMs? : Option Nat) :
    Async (Except TransportError Unit) := do
  let some cap := pool.config.maxInFlight | return .ok ()
  if (← (effectiveTimeoutMs none deadlineMs? : IO (Option Nat))) == some 0 then
    return .error .timedOut
  let eff? ← (effectiveTimeoutMs pool.config.acquireTimeoutMs deadlineMs? : IO (Option Nat))
  match ← (tryAcquireSlot pool cap eff? : IO _) with
  | .inl res => return res
  | .inr (wid, prom) =>
    let pTask : Async (Except TransportError Bool) := do
      try pure (.ok (← Async.ofPurePromise (pure prom)))
      catch _ => pure (.error (.ioError "HTTP connection pool is closed"))
    let waitRes ←
      try withTimeout eff? pTask
      catch err =>
        let _ ← (cancelWaiter pool wid prom .timedOut : IO _)
        throw err
    match waitRes with
    | .ok true => return .ok ()
    | .ok false => return .error (.ioError "HTTP connection pool is closed")
    | .error err => cancelWaiter pool wid prom err

private def partitionIdle {t : Type} (entries : Array (PooledConn t)) (now timeout : Nat) :
    Array (PooledConn t) × Array (PooledConn t) := Id.run do
  let mut fresh : Array (PooledConn t) := #[]
  let mut expired : Array (PooledConn t) := #[]
  for entry in entries do
    if now - entry.lastUsedMs ≤ timeout then fresh := fresh.push entry
    else expired := expired.push entry
  return (fresh, expired)

/-- Pop the freshest non-expired idle connection, returning expired ones to close outside lock. -/
private def acquireIdle {t : Type} (pool : TransportPool t) :
    IO (Option t × Array (PooledConn t) × Bool) := do
  let now ← pool.config.clockMs
  pool.state.atomically do
    let st ← get
    if st.closed then pure (none, #[], true)
    else
      let (fresh, expired) := partitionIdle st.idle now pool.config.idleTimeoutMs
      match fresh.back? with
      | none =>
        set ({ st with idle := #[] } : PoolState t)
        pure (none, expired, false)
      | some last =>
        set { st with idle := fresh.pop }
        pure (some last.conn, expired, false)

/-- Evict expired idle sockets before checking `maxIdle`, then retain `conn` if space remains. -/
private def releaseSocket {t : Type} [Std.Http.Transport t] (pool : TransportPool t) (conn : t) :
    IO Unit := do
  let now ← try pool.config.clockMs catch err => closeQuiet conn; throw err
  let (keep, expired) ← pool.state.atomically do
    let st ← get
    if st.closed then pure (false, #[])
    else
      let (fresh, expired) := partitionIdle st.idle now pool.config.idleTimeoutMs
      if fresh.size ≥ pool.config.maxIdle then
        set { st with idle := fresh }
        pure (false, expired)
      else
        set { st with idle := fresh.push ⟨conn, now⟩ }
        pure (true, expired)
  for entry in expired do
    closeQuiet entry.conn
  if !keep then closeQuiet conn

private def isClosed {t : Type} (pool : TransportPool t) : IO Bool :=
  pool.state.atomically do pure (← get).closed

private def attempt {t : Type} [Std.Http.Transport t] (pool : TransportPool t)
    (req : HttpRequest HttpBody) (head : Std.Http.Request.Head) (reqBytes : ByteArray)
    (deadlineMs? : Option Nat) (allowPooled : Bool) (retriesLeft : Nat) :
    Async (Except TransportError (HttpResponse HttpBody)) := do
  let (reused?, expired, closed) ←
    if allowPooled then (acquireIdle pool : IO _)
    else pure (none, #[], ← (isClosed pool : IO Bool))
  for entry in expired do
    closeQuiet entry.conn
  if closed then return .error (.ioError "HTTP connection pool is closed")
  let (conn, isReused) ← match reused? with
    | some c => pure (c, true)
    | none =>
      let connTimeout? ←
        (effectiveTimeoutMs pool.config.client.connectTimeoutMs deadlineMs? : IO (Option Nat))
      match ← pool.dial connTimeout? with
      | .ok c => pure (c, false)
      | .error err => return .error err
  let outcome ←
    try exchangeOverTransport pool.config.client conn req head reqBytes true deadlineMs?
    catch err => closeQuiet conn; throw err
  match outcome.result with
  | .ok (resp, reusable) =>
    if reusable then (releaseSocket pool conn : IO Unit) else closeQuiet conn
    return .ok resp
  | .error err =>
    closeQuiet conn
    match retriesLeft with
    | r + 1 =>
      if isReused && !outcome.receivedAnyBytes && isIdempotentMethod req.method &&
          isRetryableStaleError err then
        attempt pool req head reqBytes deadlineMs? (r > 0) r
      else
        return .error err
    | 0 => return .error err

/-- Send one `HttpRequest HttpBody` asynchronously using a pooled keep-alive connection. -/
def sendAsync {t : Type} [Std.Http.Transport t] (pool : TransportPool t)
    (req : HttpRequest HttpBody) : Async (Except TransportError (HttpResponse HttpBody)) := do
  match toStdRequestHead pool.config.client.effectiveHostHeader req with
  | .error msg => return .error (.invalidRequest msg)
  | .ok (head, reqBytes) =>
    let deadlineMs? ← (computeDeadlineMs pool.config.client.requestTimeoutMs : IO (Option Nat))
    match ← acquireSlotAsync pool deadlineMs? with
    | .error err => return .error err
    | .ok () =>
      try attempt pool req head reqBytes deadlineMs? true pool.config.maxRetriesOnStale
      finally (releaseSlot pool : IO Unit)

/-- Send one `HttpRequest HttpBody` over the pool in `IO`. -/
def send {t : Type} [Std.Http.Transport t] (pool : TransportPool t)
    (req : HttpRequest HttpBody) : IO (Except TransportError (HttpResponse HttpBody)) :=
  Async.block (pool.sendAsync req)

/-- Wire-level pooled HTTP/1.1 client as a `PFunctor.Handler` in `ExceptT TransportError IO`. -/
@[expose, simps]
def wireHandler {t : Type} [Std.Http.Transport t] (pool : TransportPool t) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (pool.send req)

/-- Derive a curried typed HTTP client for any stateless `ApiSpec PUnit PUnit` backed by `pool`. -/
def apiClient {t : Type} [Std.Http.Transport t] (pool : TransportPool t)
    (api : ApiSpec PUnit PUnit) (hff : api.isFocusFree = true := by rfl) :
    api.ClientT (ExceptT TransportError IO) ClientError :=
  api.toClient ((httpClient api).apply pool.wireHandler) hff

end TransportPool

namespace HttpPool

/-- Return `true` for RFC 9110 idempotent HTTP methods safe to retry on a stale socket. -/
def isIdempotentMethod (m : Std.Http.Method) : Bool :=
  PolyFunServer.Http.isIdempotentMethod m

/-- Return `true` for transport errors indicative of a peer-closed stale pooled socket. -/
def isRetryableStaleError (e : TransportError) : Bool :=
  PolyFunServer.Http.isRetryableStaleError e

/-- Allocate a new empty TCP `HttpPool`. -/
def new (config : PoolConfig) : IO HttpPool :=
  TransportPool.new config (fun t ↦ connectTarget config.client t)

/-- Bracket an `IO` computation with a TCP `HttpPool`, closing all pooled sockets on exit. -/
def withPool {α : Type} (config : PoolConfig) (f : HttpPool → IO α) : IO α :=
  TransportPool.withPool config (fun t ↦ connectTarget config.client t) f

/-- Current number of callers waiting for an in-flight pool slot. -/
def waiterCount (pool : HttpPool) : IO Nat := TransportPool.waiterCount pool

/-- Close all idle sockets in `pool`, mark it closed, and wake blocked waiters. -/
def close (pool : HttpPool) : IO Unit := TransportPool.close pool

/-- Send one `HttpRequest HttpBody` asynchronously using a pooled TCP connection. -/
def sendAsync (pool : HttpPool) (req : HttpRequest HttpBody) :
    Async (Except TransportError (HttpResponse HttpBody)) :=
  TransportPool.sendAsync pool req

/-- Send one `HttpRequest HttpBody` using a pooled TCP connection in `IO`. -/
def send (pool : HttpPool) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) :=
  TransportPool.send pool req

/-- Wire-level pooled TCP client handler. -/
@[expose]
def wireHandler (pool : HttpPool) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) :=
  TransportPool.wireHandler pool

/-- Derive a curried typed HTTP client for any stateless `ApiSpec PUnit PUnit`. -/
def apiClient (pool : HttpPool) (api : ApiSpec PUnit PUnit)
    (hff : api.isFocusFree = true := by rfl) :
    api.ClientT (ExceptT TransportError IO) ClientError :=
  TransportPool.apiClient pool api hff

end HttpPool

end PolyFunServer.Http
