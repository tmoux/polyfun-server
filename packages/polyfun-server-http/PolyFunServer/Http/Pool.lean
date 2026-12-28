module

public import Std.Sync.Mutex
public import PolyFunServer.Http.Client

/-!
# HTTP/1.1 keep-alive connection pool (`HttpPool`)

Reuses persistent TCP connections across requests to a single upstream origin, evicting
expired idle sockets and transparently retrying idempotent requests on a fresh connection
when a previously pooled socket fails before returning any response bytes.
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api Std.Async

/-- Configuration for an `HttpPool`. -/
structure PoolConfig where
  /-- Underlying client configuration (target address, body limits, timeouts). -/
  client : ClientConfig
  /-- Maximum number of idle keep-alive sockets retained in the pool. -/
  maxIdle : Nat := 8
  /-- Maximum idle age in milliseconds before a pooled socket is evicted and closed. -/
  idleTimeoutMs : Nat := 30000
  /-- Number of fresh-connection retries allowed when a reused pooled socket fails on an
  idempotent request before receiving any response bytes. -/
  maxRetriesOnStale : Nat := 1
  /-- Optional upper bound on simultaneous in-flight requests through the pool. `none` means
  unbounded. -/
  maxInFlight : Option Nat := none
  /-- Optional timeout in milliseconds while waiting for an in-flight slot when `maxInFlight`
  is reached. `none` waits until a slot opens or the pool closes. -/
  acquireTimeoutMs : Option Nat := some 5000

private structure PooledSocket where
  socket : TCP.Socket.Client
  lastUsedMs : Nat

private structure PoolState where
  idle : Array PooledSocket := #[]
  closed : Bool := false
  inFlight : Nat := 0
  nextWaiterId : Nat := 0
  waiters : Array (Nat × IO.Promise Bool) := #[]

/-- Thread-safe HTTP/1.1 keep-alive connection pool for a single target `PoolConfig.client`. -/
structure HttpPool where
  /-- Pool configuration. -/
  config : PoolConfig
  private state : Std.Mutex PoolState

namespace HttpPool

/-- Return `true` for RFC 9110 idempotent HTTP methods safe to retry on a stale socket. -/
def isIdempotentMethod : Std.Http.Method → Bool
  | .get | .head | .put | .delete | .options | .trace => true
  | _ => false

/-- Return `true` for transport errors indicative of a peer-closed stale pooled socket (never
retrying timeouts, request serialization errors, or response size/decode errors). -/
def isRetryableStaleError : TransportError → Bool
  | .ioError _ => true
  | .protocolError msg => msg == errClosedBeforeHeaders || msg == errUnexpectedEof
  | _ => false

/-- Allocate a new empty `HttpPool`. -/
def new (config : PoolConfig) : IO HttpPool := do
  let st ← Std.Mutex.new ({} : PoolState)
  pure ⟨config, st⟩

/-- Close all idle sockets currently in the pool, mark the pool closed, and wake any callers
blocked waiting for an in-flight slot. -/
def close (pool : HttpPool) : IO Unit := do
  let (toClose, toWake) ← pool.state.atomically do
    let st ← get
    set { st with idle := #[], closed := true, waiters := #[] }
    pure (st.idle, st.waiters)
  for entry in toClose do
    try (entry.socket.close : IO Unit) catch _ => pure ()
  for (_, prom) in toWake do
    prom.resolve false

/-- Bracket an `IO` computation with an `HttpPool`, closing all pooled sockets on exit. -/
def withPool {α : Type} (config : PoolConfig) (f : HttpPool → IO α) : IO α := do
  let pool ← HttpPool.new config
  try
    f pool
  finally
    pool.close

/-- Release one in-flight slot, transferring ownership directly to the oldest waiting caller
when present and the pool is still open. -/
private def releaseSlot (pool : HttpPool) : IO Unit := do
  if pool.config.maxInFlight.isNone then
    return ()
  let waiter? ← pool.state.atomically do
    let st ← get
    if !st.closed && !st.waiters.isEmpty then
      match st.waiters[0]? with
      | some (_, prom) =>
        set { st with waiters := st.waiters.extract 1 st.waiters.size }
        pure (some prom)
      | none =>
        set { st with inFlight := st.inFlight - 1 }
        pure none
    else
      set { st with inFlight := st.inFlight - 1 }
      pure none
  if let some prom := waiter? then
    prom.resolve true

/-- Acquire one in-flight slot respecting `config.maxInFlight`, `config.acquireTimeoutMs`,
and the overall request deadline. Handles `maxInFlight = some 0`, already-elapsed deadlines,
`acquireTimeoutMs = some 0`, pool shutdown, exceptions during waiting, and waiter races on
timeout without leaking slots. -/
private def acquireSlot (pool : HttpPool) (deadlineMs? : Option Nat) :
    IO (Except TransportError Unit) := do
  let some cap := pool.config.maxInFlight
    | return .ok ()
  let dlEff? ← effectiveTimeoutMs none deadlineMs?
  if dlEff? == some 0 then
    return .error .timedOut
  let eff? ← effectiveTimeoutMs pool.config.acquireTimeoutMs deadlineMs?
  let fast ← pool.state.atomically do
    let st ← get
    if st.closed then
      pure (Sum.inl (Except.error (.ioError "HTTP connection pool is closed")))
    else if cap == 0 then
      pure (Sum.inl (Except.error (.ioError "HTTP connection pool maxInFlight is 0")))
    else if st.inFlight < cap then
      set { st with inFlight := st.inFlight + 1 }
      pure (Sum.inl (Except.ok ()))
    else if eff? == some 0 then
      pure (Sum.inl (Except.error .timedOut))
    else
      let wid := st.nextWaiterId
      let prom ← liftM (IO.Promise.new : IO (IO.Promise Bool))
      set { st with nextWaiterId := wid + 1, waiters := st.waiters.push (wid, prom) }
      pure (Sum.inr (wid, prom))
  match fast with
  | .inl res => pure res
  | .inr (wid, prom) =>
    let cancelWaiter (retErr : TransportError) : IO (Except TransportError Unit) := do
      let stillQueued ← pool.state.atomically do
        let st ← get
        let filtered := st.waiters.filter (fun (id, _) ↦ id != wid)
        if filtered.size < st.waiters.size then
          set { st with waiters := filtered }
          pure true
        else
          pure false
      if stillQueued then
        pure (.error retErr)
      else
        -- `releaseSlot` or `close` already popped us and will resolve `prom`.
        match prom.result?.get with
        | some true =>
          releaseSlot pool
          pure (.error retErr)
        | _ =>
          pure (.error (.ioError "HTTP connection pool is closed"))
    let pTask : Async (Except TransportError Bool) := do
      try
        pure (.ok (← Async.ofPurePromise (pure prom)))
      catch _ =>
        pure (.error (.ioError "HTTP connection pool is closed"))
    let waitRes ←
      try
        Async.block (withTimeout eff? pTask)
      catch err =>
        let _ ← cancelWaiter .timedOut
        throw err
    match waitRes with
    | .ok true => pure (.ok ())
    | .ok false => pure (.error (.ioError "HTTP connection pool is closed"))
    | .error err => cancelWaiter err

/-- Pop the freshest non-expired idle socket, returning any expired sockets to close outside
the mutex. Reads the monotonic clock inside the lock to avoid scheduling skew. -/
private def acquireIdle (pool : HttpPool) :
    IO (Option TCP.Socket.Client × Array PooledSocket × Bool) := do
  let timeout := pool.config.idleTimeoutMs
  pool.state.atomically do
    let st ← get
    if st.closed then
      pure (none, #[], true)
    else
      let now ← liftM IO.monoMsNow
      let mut fresh : Array PooledSocket := #[]
      let mut expired : Array PooledSocket := #[]
      for entry in st.idle do
        if now - entry.lastUsedMs ≤ timeout then
          fresh := fresh.push entry
        else
          expired := expired.push entry
      match fresh.back? with
      | none =>
        set { st with idle := #[] }
        pure (none, expired, false)
      | some last =>
        set { st with idle := fresh.pop }
        pure (some last.socket, expired, false)

/-- Return a clean reusable socket to the pool, or close it if the pool is closed or at
`maxIdle` capacity. Reads the monotonic clock inside the lock to avoid scheduling skew. -/
private def releaseSocket (pool : HttpPool) (sock : TCP.Socket.Client) : IO Unit := do
  let keep ← pool.state.atomically do
    let st ← get
    if st.closed || st.idle.size ≥ pool.config.maxIdle then
      pure false
    else
      let now ← liftM IO.monoMsNow
      set { st with idle := st.idle.push ⟨sock, now⟩ }
      pure true
  if !keep then
    try (sock.close : IO Unit) catch _ => pure ()

/-- Check whether the pool has been closed without modifying state. -/
private def isClosed (pool : HttpPool) : IO Bool :=
  pool.state.atomically do
    pure (← get).closed

/-- Send one `HttpRequest HttpBody` using a pooled keep-alive connection when available.
Enforces `config.maxInFlight` and a single overall `ClientConfig.requestTimeoutMs` deadline
across attempts. Retries on a fresh connection up to `config.maxRetriesOnStale` times only when
a reused socket fails with a retryable stale-socket error on an idempotent method before
receiving response bytes. -/
partial def send (pool : HttpPool) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) :=
  match toStdRequestHead pool.config.client.effectiveHostHeader req with
  | .error msg => pure (.error (.invalidRequest msg))
  | .ok (head, reqBytes) => do
    let deadlineMs? ← computeDeadlineMs pool.config.client.requestTimeoutMs
    match ← acquireSlot pool deadlineMs? with
    | .error err => pure (.error err)
    | .ok () =>
      try
        attempt req head reqBytes deadlineMs? true pool.config.maxRetriesOnStale
      finally
        releaseSlot pool
where
  attempt (req : HttpRequest HttpBody) (head : Std.Http.Request.Head) (reqBytes : ByteArray)
      (deadlineMs? : Option Nat) (allowPooled : Bool) (retriesLeft : Nat) :
      IO (Except TransportError (HttpResponse HttpBody)) := do
    let (reused?, expired, closed) ←
      if allowPooled then
        acquireIdle pool
      else
        pure (none, #[], ← isClosed pool)
    for entry in expired do
      try (entry.socket.close : IO Unit) catch _ => pure ()
    if closed then
      return .error (.ioError "HTTP connection pool is closed")
    let (sock, isReused) ← match reused? with
      | some s => pure (s, true)
      | none =>
        let connTimeout? ← effectiveTimeoutMs pool.config.client.connectTimeoutMs deadlineMs?
        match ← Async.block (connectSocket pool.config.client.socketAddress connTimeout?) with
        | .ok s => pure (s, false)
        | .error err => return .error err
    let outcome ←
      try
        Async.block (exchangeOverSocket pool.config.client sock req head reqBytes true deadlineMs?)
      catch err =>
        try (sock.close : IO Unit) catch _ => pure ()
        throw err
    match outcome.result with
    | .ok (resp, reusable) =>
      if reusable then
        releaseSocket pool sock
      else
        try (sock.close : IO Unit) catch _ => pure ()
      pure (.ok resp)
    | .error err =>
      try (sock.close : IO Unit) catch _ => pure ()
      if isReused && !outcome.receivedAnyBytes && isIdempotentMethod req.method &&
          isRetryableStaleError err && retriesLeft > 0 then
        attempt req head reqBytes deadlineMs? false (retriesLeft - 1)
      else
        pure (.error err)

/-- Wire-level pooled HTTP/1.1 client as a `PFunctor.Handler` in `ExceptT TransportError IO`. -/
@[expose, simps]
def wireHandler (pool : HttpPool) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (pool.send req)

/-- Derive a curried typed HTTP client for any stateless `ApiSpec PUnit PUnit` backed by
`pool.wireHandler`. -/
def apiClient (pool : HttpPool) (api : ApiSpec PUnit PUnit)
    (hff : api.isFocusFree = true := by rfl) :
    api.ClientT (ExceptT TransportError IO) ClientError :=
  api.toClient ((httpClient api).apply pool.wireHandler) hff

end HttpPool

end PolyFunServer.Http
