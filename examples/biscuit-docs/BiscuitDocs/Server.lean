import PolyFunServer.Http
import PolyFunServer.Auth.Http
import PolyFunServer.Throttle.Http
import PolyFunServer.Biscuit
import PolyFunServer.Biscuit.Http
import BiscuitDocs.Store
import BiscuitDocs.Api

/-! # Layered HTTP server assembly for BiscuitDocs -/

namespace BiscuitDocs

open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle
open PolyFunServer.Http PolyFunServer.Biscuit PolyFunServer.Crypto

/-- Shared server runtime settings for full and verifier-only BiscuitDocs deployments. -/
structure CommonServerConfig extends ServiceRuntimeConfig, RateLimitConfig where
  /-- SQLite database path. -/
  dbPath : System.FilePath := "docshare.db"
  /-- Biscuit authorization and decode configuration. -/
  biscuit : BiscuitConfig := docShareBiscuitConfig

/-- Runtime configuration for the full BiscuitDocs issuer + workspace server. -/
structure DocShareServerConfig extends CommonServerConfig where
  /-- Ed25519 signing key ring supporting `rootKeyId` rotation. -/
  keyRing : BiscuitKeyRing
  /-- Argon2id password-hashing cost parameters. -/
  argon2Params : Sodium.Argon2Params := .interactive
  /-- Rate-limit weight charged for KDF/auth endpoints. -/
  authRequestCost : Nat := 10

/-- Runtime configuration for the **public-key-only** verifier microservice. -/
structure DocsVerifierConfig extends CommonServerConfig where
  /-- Public-key-only Ed25519 ring (holds zero secret key material). -/
  publicKeyRing : BiscuitPublicKeyRing

/-- Session auth configuration checking revocation on `.borrow`/`.spawn` calls. -/
def docShareAuthConfig (tokenTtlSeconds : Nat) : AuthConfig DocSessionState Nat :=
  AuthConfig.ofTtl
    (fun
      | .closed => some 60
      | _ => some tokenTtlSeconds)
    (checkRevocationOnBorrow := true)

/-- Typed per-endpoint rate-limit weights for `DocShareService` (`none` exempts `/health`). -/
def docShareRatePolicies (c : Nat) : DocShareService.Policies (Option Nat) :=
  { pub := { health := none, publicKeys := some 1, register := some c }
    session :=
      { auth := { login := some c, delegate := some 1, logout := some 1 }
        docs := ApiGroup.Policies.const (some 1) } }

/-- Typed per-endpoint rate-limit weights for `DocsVerifierService`. -/
def docsVerifierRatePolicies : DocsVerifierService.Policies (Option Nat) :=
  { pub := { health := none }, session := { docs := ApiGroup.Policies.const (some 1) } }

/-- Shared document CRUD handlers mounted by both full and verifier-only servers. -/
def docsHandlers (s : DocStore) : ApiGroup.Server IO DocsRoutes.routes :=
  { list := s.listDocs, create := s.createDoc, get := s.getDoc
    update := s.updateDoc, delete := s.deleteDoc }

/-- Unified handlers for the full BiscuitDocs server. -/
def docShareHandlers (s : DocStore) (pkRing : BiscuitPublicKeyRing) :
    DocShareService.Server IO :=
  { pub := { health := return "ok", publicKeys := return toPublicKeyRingResp pkRing
             register := s.registerUser }
    session :=
      { auth :=
          { login := fun r ↦ do
              match ← s.verifyUser r.username r.password with
              | some role => return .ok ⟨r.username, role⟩
              | none => return .error .invalidCredentials
            delegate := fun (uid, role) ↦ return ⟨uid, role⟩
            logout := fun _ ↦ return () }
        docs := docsHandlers s } }

/-- Unified handlers for the public-key-only verifier microservice. -/
def docsVerifierHandlers (store : DocStore) : DocsVerifierService.Server IO :=
  { pub := { health := return "ok" }
    session := { docs := docsHandlers store } }

/-- Build the composable `HttpApp` for the full BiscuitDocs server. -/
def docShareApp (store : DocStore) (cfg : DocShareServerConfig) : HttpApp :=
  let policy := cfg.toRateLimitConfig.toPolicy
    (DocShareService.policyMatcher (docShareRatePolicies cfg.authRequestCost))
  HttpApp.ofService DocShareService (docShareHandlers store cfg.keyRing.toVerifyRing)
      (SessionAuth.biscuit DocShareService (docShareAuthConfig cfg.tokenTtlSeconds) cfg.keyRing
        cfg.biscuit store.nullifierHandler store.nextTokenId cfg.wallClockSec
        (bearer := cfg.bearer))
    |>.onStartup (do let _ ← store.pruneExpiredNullifiers (← cfg.wallClockSec))
    |>.withThrottle policy cfg.monoClockMs
    |>.withSecurityHeaders

/-- Build the composable `HttpApp` for the public-key-only verifier microservice. -/
def docsVerifierApp (store : DocStore) (cfg : DocsVerifierConfig) : HttpApp :=
  let policy := cfg.toRateLimitConfig.toPolicy
    (DocsVerifierService.policyMatcher docsVerifierRatePolicies)
  HttpApp.ofService DocsVerifierService (docsVerifierHandlers store)
      (SessionAuth.biscuitVerifier DocsVerifierService DocsVerifierService.allBorrow
        (docShareAuthConfig cfg.tokenTtlSeconds) cfg.publicKeyRing cfg.biscuit
        store.revocationCheckHandler cfg.wallClockSec (bearer := cfg.bearer))
    |>.withThrottle policy cfg.monoClockMs
    |>.withSecurityHeaders

/-- Open `cfg.dbPath`, build `docShareApp`, and serve until shutdown. -/
def serveDocShare (cfg : DocShareServerConfig) : IO Unit := do
  (docShareApp (← DocStore.openDb cfg.dbPath cfg.argon2Params) cfg).serve cfg.http

/-- Open `cfg.dbPath`, start the full BiscuitDocs server, run `action`, and shut down cleanly. -/
def withDocShareServer {α : Type} (cfg : DocShareServerConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  (docShareApp (← DocStore.openDb cfg.dbPath cfg.argon2Params) cfg).withServer cfg.http action

/-- Open `cfg.dbPath`, build `docsVerifierApp`, and serve until shutdown. -/
def serveDocsVerifier (cfg : DocsVerifierConfig) : IO Unit := do
  (docsVerifierApp (← DocStore.openDb cfg.dbPath .testFast) cfg).serve cfg.http

/-- Open `cfg.dbPath`, start the public-key-only verifier server, run `action`, and shut down. -/
def withDocsVerifierServer {α : Type} (cfg : DocsVerifierConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  (docsVerifierApp (← DocStore.openDb cfg.dbPath .testFast) cfg).withServer cfg.http action

end BiscuitDocs
