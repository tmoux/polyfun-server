import PolyFunServer.Auth.Http
import PolyFunServer.Throttle.Http
import PolyFunServer.Biscuit.Http
import BiscuitDocs.Store
import BiscuitDocs.Api
/-! # Layered HTTP server assembly for BiscuitDocs -/
namespace BiscuitDocs
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle
open PolyFunServer.Http PolyFunServer.Biscuit PolyFunServer.Crypto
/-- Shared server runtime settings for full and verifier-only BiscuitDocs deployments. -/
structure CommonServerConfig extends ServiceRuntimeConfig, RateLimitConfig where
  /-- SQLite database path. -/ dbPath : System.FilePath := "docshare.db"
  /-- Biscuit verification limits. -/ biscuit : BiscuitConfig := docShareBiscuitConfig
/-- Runtime configuration for the full BiscuitDocs issuer + workspace server. -/
structure DocShareServerConfig extends CommonServerConfig where
  /-- Ed25519 Biscuit signing ring. -/ keyRing : BiscuitKeyRing
  /-- Argon2id hash parameters. -/ argon2Params : Sodium.Argon2Params := .interactive
  /-- Rate-limit cost for auth routes. -/ authRequestCost : Nat := 10
/-- Runtime configuration for the **public-key-only** verifier microservice. -/
structure DocsVerifierConfig extends CommonServerConfig where
  /-- Public-key-only verify ring. -/ publicKeyRing : BiscuitPublicKeyRing
/-- Per-state Biscuit token time-to-live policy. -/
def docShareAuthConfig (ttl : Nat) : AuthConfig DocSessionState Nat :=
  AuthConfig.ofTtl (fun | .closed => some 60 | _ => some ttl) (checkRevocationOnBorrow := true)
/-- Shared document CRUD handlers for both servers. -/
def docsHandlers (s : DocStore) : ApiGroup.Server IO DocsRoutes.routes :=
  { list := s.listDocs, create := s.createDoc, get := s.getDoc
    update := s.updateDoc, delete := s.deleteDoc }
/-- Unified flat handlers for the full BiscuitDocs server. -/
def docShareHandlers (s : DocStore) (pkRing : BiscuitPublicKeyRing) : DocShareService.Server IO :=
  { health := pure "ok", publicKeys := pure (toPublicKeyRingResp pkRing), register := s.registerUser
    auth := { login := fun r ↦ do
                pure <| (← s.verifyUser r.username.val r.password.val).elim
                  (.error .invalidCredentials) (fun role ↦ .ok ⟨r.username.val, role⟩)
              delegate := fun (uid, role) ↦ pure (DelegateResp.mk uid role), logout := pure () }
    docs := docsHandlers s }
/-- Unified flat handlers for the public-key-only verifier microservice. -/
def docsVerifierHandlers (store : DocStore) : DocsVerifierService.Server IO :=
  { health := pure "ok", docs := docsHandlers store }
/-- Build the composable `HttpApp` for the full BiscuitDocs server. -/
def docShareApp (store : DocStore) (cfg : DocShareServerConfig) : HttpApp :=
  HttpApp.ofService DocShareService (docShareHandlers store cfg.keyRing.toVerifyRing)
      (SessionAuth.biscuit (docShareAuthConfig cfg.tokenTtlSeconds) cfg.keyRing
        store.sql.tokenStore cfg.biscuit cfg.wallClockSec (bearer := cfg.bearer))
    |>.withRateLimit cfg.toRateLimitConfig [("auth", some cfg.authRequestCost)]
        (clock := cfg.monoClockMs) |>.withSecurityHeaders
/-- Build the composable `HttpApp` for the public-key-only verifier microservice. -/
def docsVerifierApp (s : DocStore) (c : DocsVerifierConfig) : HttpApp :=
  HttpApp.ofService DocsVerifierService (docsVerifierHandlers s)
      (SessionAuth.biscuitVerifier (docShareAuthConfig c.tokenTtlSeconds) c.publicKeyRing
        s.sql.revocationCheckHandler c.biscuit (clock := c.wallClockSec) (bearer := c.bearer))
    |>.withRateLimit c.toRateLimitConfig (clock := c.monoClockMs) |>.withSecurityHeaders
/-- Open `c.dbPath`, build `docShareApp`, and serve until shutdown. -/
def serveDocShare (c : DocShareServerConfig) : IO Unit := do
  (docShareApp (← DocStore.openDb c.dbPath c.argon2Params) c).serve c.http
/-- Start the full server, run `f`, and shut down cleanly. -/
def withDocShareServer {α : Type} (c : DocShareServerConfig) (f : Std.Http.Server → IO α) : IO α :=
  do (docShareApp (← DocStore.openDb c.dbPath c.argon2Params) c).withServer c.http f
/-- Open `c.dbPath`, build `docsVerifierApp`, and serve until shutdown. -/
def serveDocsVerifier (c : DocsVerifierConfig) : IO Unit := do
  (docsVerifierApp (← DocStore.openDb c.dbPath .testFast) c).serve c.http
/-- Start the verifier server, run `f`, and shut down cleanly. -/
def withDocsVerifierServer {α} (c : DocsVerifierConfig) (f : Std.Http.Server → IO α) : IO α :=
  do (docsVerifierApp (← DocStore.openDb c.dbPath .testFast) c).withServer c.http f
end BiscuitDocs
