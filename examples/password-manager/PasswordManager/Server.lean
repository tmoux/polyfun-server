module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PolyFunServer.Throttle.Http
public import PasswordManager.Store
public import PasswordManager.Api

/-! # Password manager HTTP server assembly -/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Seal PolyFunServer.Api PolyFunServer.Auth
open PolyFunServer.Throttle PolyFunServer.Http PolyFunServer.Crypto

/-- Runtime configuration for the password manager HTTP server. -/
structure VaultServerConfig extends ServiceRuntimeConfig, RateLimitConfig where
  /-- SQLite database path. -/
  dbPath : System.FilePath := "vault.db"
  /-- HMAC-SHA256 signing key ring supporting `kid` rotation. -/
  keyRing : KeyRing
  /-- Argon2id password-hashing cost parameters. -/
  argon2Params : Sodium.Argon2Params := .interactive
  /-- Rate-limit weight charged for KDF/auth endpoints. -/
  authRequestCost : Nat := 10

/-- Per-state token time-to-live policy. -/
def vaultAuthConfig (ttl : Nat) : AuthConfig SessionState Nat :=
  AuthConfig.ofTtl fun
    | .mfaPending _ _ => some (min ttl 300)
    | .stepUp _ => some (min ttl 120)
    | .closed => some 60
    | _ => some ttl

/-- Typed per-endpoint rate-limit weights (`none` exempts `/health`). -/
def vaultRatePolicies (c : Nat) : VaultService.Policies (Option Nat) :=
  { pub := { health := none, register := some c }
    session :=
      { auth := { login := some c, mfa := some c, logout := some 1 }
        entries := ApiGroup.Policies.const (some 1)
        lifecycle := { lock := some 1, unlock := some c, stepUp := some c
                       exportVault := some 1 } } }

/-- Verify `r.masterPassword` for `u`. -/
def verifyUnlock (s : VaultStore) (u : String) (r : UnlockReq) : IO (Except VaultError Unit) := do
  if ← s.verifyUserPassword u r.masterPassword then return .ok ()
  else return .error .invalidCredentials

/-- Unified public and session handlers for `VaultService`. -/
def vaultHandlers (s : VaultStore) (clock : IO Nat) : VaultService.Server IO :=
  { pub := { health := return "ok", register := s.registerUser }
    session :=
      { auth :=
          { login := fun r ↦ do
              if ← s.verifyUserPassword r.username r.masterPassword then
                return .ok ⟨r.username, true⟩
              else return .error .invalidCredentials
            mfa := fun (u, _) r ↦ do
              if ← s.verifyUserMfa u r.code ((← clock) / 30) then return .ok ⟨u⟩
              else return .error .invalidMfa
            logout := fun _ ↦ return () }
        entries := { list := s.listEntries, create := s.createEntry, get := s.getEntry
                     update := s.updateEntry, delete := s.deleteEntry }
        lifecycle := { lock := fun _ ↦ return (), unlock := verifyUnlock s
                       stepUp := verifyUnlock s, exportVault := s.exportVault } } }

/-- Build the composable `HttpApp` for `VaultService`. -/
def vaultApp (store : VaultStore) (cfg : VaultServerConfig) : HttpApp :=
  let sealer := vaultSealer cfg.keyRing
  let policy := cfg.toRateLimitConfig.toPolicy
    (VaultService.policyMatcher (vaultRatePolicies cfg.authRequestCost))
  HttpApp.ofService VaultService (vaultHandlers store cfg.wallClockSec)
      (SessionAuth.hmac VaultService (vaultAuthConfig cfg.tokenTtlSeconds) cfg.wallClockSec
        store.nullifierHandler (store.issueHandler sealer) sealer cfg.bearer)
    |>.onStartup (do let _ ← store.pruneExpiredNullifiers (← cfg.wallClockSec))
    |>.withThrottle policy cfg.monoClockMs
    |>.withSecurityHeaders

/-- Open `cfg.dbPath`, build `vaultApp`, and serve blocking until shutdown. -/
def serveVault (cfg : VaultServerConfig) : IO Unit := do
  (vaultApp (← VaultStore.openDb cfg.dbPath cfg.argon2Params) cfg).serve cfg.http

/-- Open `cfg.dbPath`, start the server, run `action`, and always shut down cleanly. -/
def withVaultServer {α : Type} (cfg : VaultServerConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  (vaultApp (← VaultStore.openDb cfg.dbPath cfg.argon2Params) cfg).withServer cfg.http action

end PasswordManager
