module

public import PolyFunServer.Auth.Http.Mount
public import PolyFunServer.Http.App
public import PolyFunServer.Http.Clock
public import PolyFunServer.Seal.KeyRing

/-!
# Session authentication strategies and `HttpApp.ofService`

Provides `SessionServerConfig`, the pluggable `SessionAuth` strategy (`ofSealer*`, `hmac*`),
and `HttpApp.ofService` wiring a `VerifiedService` and its flat handlers into a mounted
`HttpApp`.
-/

@[expose] public section

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Seal

/-- Shared HTTP/session runtime defaults extendable by concrete service configurations. -/
structure SessionServerConfig where
  /-- TCP/HTTP server settings. -/
  http : PolyFunServer.Http.ServerConfig := {}
  /-- Session token TTL in seconds. -/
  tokenTtlSec : Nat := 3600
  /-- Wall-clock seconds provider for token expiry. -/
  wallClockSec : IO Nat := PolyFunServer.Http.systemSecondsClock
  /-- Monotonic millisecond clock provider. -/
  monoClockMs : IO Nat := PolyFunServer.Http.monotonicMillisClock
  /-- Bearer header layout. -/
  bearer : BearerConfig := {}

/-- Pluggable session authentication strategy wiring a `VerifiedServiceSpec`'s protocol server into
an `IO` HTTP wire handler. -/
structure SessionAuth {S : Type} (svc : VerifiedServiceSpec S) where
  /-- Token transport error-header configuration shared with `mountPublicAndSession`. -/
  errorCfg : AuthErrorConfig := {}
  /-- Optional startup hook run once when `HttpApp.ofService` builds (e.g. nullifier pruning). -/
  onStartup : IO Unit := pure ()
  /-- Compile the application's session server into a wire-level HTTP handler. -/
  buildSession : svc.protocol.Server IO → IO (Handler IO (HttpWire HttpBody))

namespace SessionAuth

/-- Generic sealer-backed `SessionAuth` builder parameterized over `HttpTokenTransport`. -/
def ofSealerWith {S Id Time Tok Seed TokErr : Type} [LE Time] [DecidableLE Time]
    {svc : VerifiedServiceSpec S} (policy : TokenPolicy S Time)
    (clock : IO Time) (nullifier : Handler IO (NullifierE Id Time))
    (issue : Handler IO (IssueE S Time Tok))
    (sealer : Sealer (TokenClaims S Id Time) Tok Seed TokErr)
    (transport : HttpTokenTransport Tok)
    (onStartup : IO Unit := pure ()) :
    SessionAuth svc where
  errorCfg := transport.errorCfg
  onStartup := onStartup
  buildSession srv := do
    let infra : AuthInfra IO S Id Time Tok TokErr :=
      { clock := ⟨fun _ ↦ clock⟩
        nullifier
        issue
        verify := ⟨fun tok ↦ pure (sealer.verify tok)⟩ }
    let backend := infra.withServer srv
    pure <| ((transport.serverMiddleware svc.sessionApi).andThen
      (compile policy svc.toProtocolCodec)).wrap backend

/-- Generic sealer-backed Bearer `SessionAuth` builder using `[TokenTextCodec Tok]`. -/
def ofSealer {S Id Time Tok Seed TokErr : Type} [LE Time] [DecidableLE Time]
    [tokCodec : TokenTextCodec Tok]
    {svc : VerifiedServiceSpec S} (policy : TokenPolicy S Time)
    (clock : IO Time) (nullifier : Handler IO (NullifierE Id Time))
    (issue : Handler IO (IssueE S Time Tok))
    (sealer : Sealer (TokenClaims S Id Time) Tok Seed TokErr)
    (bearer : BearerConfig := {})
    (onStartup : IO Unit := pure ()) :
    SessionAuth svc :=
  SessionAuth.ofSealerWith policy clock nullifier issue sealer
    (bearer.transport tokCodec) onStartup

/-- Generic sealer-backed cookie `SessionAuth` builder using `[TokenTextCodec Tok]`. -/
def ofSealerCookie {S Id Time Tok Seed TokErr : Type} [LE Time] [DecidableLE Time]
    [tokCodec : TokenTextCodec Tok]
    {svc : VerifiedServiceSpec S} (policy : TokenPolicy S Time)
    (clock : IO Time) (nullifier : Handler IO (NullifierE Id Time))
    (issue : Handler IO (IssueE S Time Tok))
    (sealer : Sealer (TokenClaims S Id Time) Tok Seed TokErr)
    (cookie : CookieConfig := {})
    (onStartup : IO Unit := pure ()) :
    SessionAuth svc :=
  SessionAuth.ofSealerWith policy clock nullifier issue sealer
    (cookie.transport tokCodec) onStartup

/-- Shared HMAC `HmacKeyRing` backend builder constructing `Sealer.ofMacKeyRing` and pruning
expired nullifiers on startup. -/
def hmacWith {S : Type} [WireCodec S] {svc : VerifiedServiceSpec S}
    (policy : TokenPolicy S Nat) (keyRing : HmacKeyRing) (store : NullifierStore IO Nat Nat)
    (transport : HttpTokenTransport KeyedToken)
    (mac : Sealer.MacBackend := .pureHmacSha256)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock) :
    SessionAuth svc :=
  let sealer := Sealer.ofMacKeyRing mac keyRing (ByteCodec.binary (TokenClaims S Nat Nat))
  SessionAuth.ofSealerWith policy clock store.nullifier
    (store.issueHandler sealer (fun _ ↦ pure ()))
    sealer transport (onStartup := do let _ ← store.pruneExpired (← clock))

/-- Turnkey HMAC `HmacKeyRing` Bearer session backend constructing `Sealer.ofMacKeyRing`
internally, wiring `store : NullifierStore IO Nat Nat`, and pruning expired nullifiers on start. -/
def hmac {S : Type} [WireCodec S] {svc : VerifiedServiceSpec S}
    (policy : TokenPolicy S Nat) (keyRing : HmacKeyRing) (store : NullifierStore IO Nat Nat)
    (mac : Sealer.MacBackend := .pureHmacSha256)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (bearer : BearerConfig := {}) :
    SessionAuth svc :=
  SessionAuth.hmacWith policy keyRing store (bearer.transport KeyedToken.textCodec) mac clock

/-- Turnkey HMAC `HmacKeyRing` session-cookie backend constructing `Sealer.ofMacKeyRing`
internally, wiring `store : NullifierStore IO Nat Nat`, and pruning expired nullifiers on start. -/
def hmacCookie {S : Type} [WireCodec S] {svc : VerifiedServiceSpec S}
    (policy : TokenPolicy S Nat) (keyRing : HmacKeyRing) (store : NullifierStore IO Nat Nat)
    (mac : Sealer.MacBackend := .pureHmacSha256)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (cookie : CookieConfig := {}) :
    SessionAuth svc :=
  SessionAuth.hmacWith policy keyRing store (cookie.transport KeyedToken.textCodec) mac clock

end SessionAuth

/-- Build a mounted `HttpApp` from a `VerifiedService`, its unified `svc.Server IO`
handlers, and a pluggable `SessionAuth` strategy. -/
def _root_.PolyFunServer.Http.HttpApp.ofService {S : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{0} G₁ PUnit PUnit] [RouteGroup.{0} G₂ S S] [ServiceJoin.{0} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedService S pubRoutes sessRoutes)
    (handlers : svc.Server IO)
    (auth : SessionAuth svc.toSpec) : PolyFunServer.Http.HttpApp where
  build := do
    let pub := (routerMiddleware svc.publicApi).wrap
      (RouteGroup.toPFunctorHandler (svc.publicServer handlers))
    let sess ← auth.buildSession (RouteGroup.toServer (svc.sessionServer handlers))
    auth.onStartup
    pure (mountPublicAndSession svc.publicApi svc.sessionApi pub sess auth.errorCfg)
  rateMatcher? := some (fun tags dflt ↦ svc.metaRateMatcher tags dflt)

end PolyFunServer.Auth
