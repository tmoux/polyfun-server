import Cli
import PasswordManager

/-!
# `vault_server` executable

Starts the persistent SQLite-backed password manager HTTP/1.1 server with `KeyRing` signing-key
rotation using `Cli` v4.37.0.
-/

open Cli PasswordManager PolyFunServer.Seal PolyFunServer.Http

private def minSecretBytes : Nat := 16

private def isValidKeyId (kid : String) : Bool :=
  !kid.isEmpty && kid.toList.all fun c ↦ c.toNat ≥ 32 && c.toNat ≠ 127

private def optFlag? {α : Type} [ParseableType α] (p : Parsed) (name : String) :
    Except String (Option α) :=
  match p.flag? name with
  | none => .ok none
  | some f =>
    match f.as? α with
    | some v => .ok (some v)
    | none => .error s!"invalid value for --{name}"

private def flagOr {α : Type} [ParseableType α] (p : Parsed) (name : String) (dflt : α) :
    Except String α :=
  (·.getD dflt) <$> optFlag? p name

private def parseRetiredSecret (raw : String) : Except String (String × ByteArray) :=
  match raw.splitOn ":" with
  | [] | [_] => .error "--retired-secret must be KID:SECRET (value redacted)"
  | kid :: rest =>
    let bytes := (":".intercalate rest).toUTF8
    if !isValidKeyId kid then
      .error "--retired-secret key ID must be non-empty without control characters"
    else if bytes.size < minSecretBytes then
      .error s!"retired signing secret for '{kid}' must be at least {minSecretBytes} bytes"
    else
      .ok (kid, bytes)

private def buildKeyRing (activeKid : String) (activeKey : ByteArray)
    (retired : List (String × ByteArray)) : Except String KeyRing :=
  let rec go (seen : KeyRing) (acc : List (String × ByteArray)) :
      List (String × ByteArray) → Except String KeyRing
    | [] => .ok { seen with retiredKeys := acc.reverse }
    | (kid, key) :: rest =>
      if seen.containsKid kid then .error s!"duplicate signing key ID '{kid}'"
      else go { seen with retiredKeys := (kid, key) :: seen.retiredKeys } ((kid, key) :: acc) rest
  go (KeyRing.single activeKid activeKey) [] retired

private def resolveKeyRing (keyId : String) (secret? : Option String) (ephemeral : Bool)
    (retired : List (String × ByteArray)) : IO (Except String KeyRing) := do
  if !isValidKeyId keyId then
    return .error "--key-id must be non-empty without control characters"
  let envSecret? ← IO.getEnv "VAULT_SIGNING_SECRET"
  if (secret?.isSome || envSecret?.isSome) && ephemeral then
    return .error "cannot combine --ephemeral-secret with --secret or VAULT_SIGNING_SECRET"
  match secret?.or envSecret? with
  | some s =>
    let bytes := s.toUTF8
    if bytes.size < minSecretBytes then
      pure (.error s!"signing secret must be at least {minSecretBytes} bytes")
    else
      pure (buildKeyRing keyId bytes retired)
  | none =>
    if ephemeral then
      IO.eprintln
        "warning: using ephemeral random signing secret; sessions will not survive restarts"
      pure (buildKeyRing keyId (← IO.getRandomBytes 32) retired)
    else
      pure (.error
        ("missing signing secret: pass --secret KEY, set VAULT_SIGNING_SECRET (>= 16 bytes), " ++
         "or pass --ephemeral-secret"))

private def runVaultServer (p : Parsed) : IO UInt32 := do
  let parsed := do
    let portNat ← flagOr p "port" 8080
    if portNat == 0 || portNat > 65535 then
      throw s!"--port must be between 1 and 65535 (got {portNat})"
    let dbPath ← flagOr p "db" "vault.db"
    let keyId ← flagOr p "key-id" "k1"
    let secret? ← optFlag? (α := String) p "secret"
    let retiredRaw ← flagOr (α := Array String) p "retired-secret" #[]
    let retired ← retiredRaw.toList.mapM parseRetiredSecret
    let ttl ← flagOr p "ttl" 3600
    if ttl == 0 then throw "--ttl must be positive"
    let rateLimit ← flagOr p "rate-limit" 120
    if rateLimit == 0 then throw "--rate-limit must be positive"
    pure (UInt16.ofNat portNat, System.FilePath.mk dbPath, keyId, secret?,
      retired, ttl, rateLimit)
  let (port, dbPath, keyId, secret?, retired, ttl, rateLimit) ← match parsed with
    | .ok v => pure v
    | .error msg => IO.eprintln s!"vault_server: {msg}"; return 2
  let keyRing ← match ← resolveKeyRing keyId secret? (p.hasFlag "ephemeral-secret") retired with
    | .ok kr => pure kr
    | .error msg => IO.eprintln s!"vault_server: {msg}"; return 2
  let cfg : VaultServerConfig := {
    http := {
      port := port
      onHandlerError := fun err ↦ IO.eprintln s!"vault_server handler error: {err}"
    }
    dbPath := dbPath
    keyRing := keyRing
    tokenTtlSeconds := ttl
    rateLimitPerWindow := rateLimit
  }
  IO.println (s!"vault_server listening on 127.0.0.1:{port} " ++
    s!"(db: {dbPath}, kid: {keyRing.activeKid})")
  serveVault cfg
  return 0

private def vaultServerCmd : Cmd := `[Cli|
  vault_server VIA runVaultServer; ["0.1.0"]
  "Persistent SQLite-backed password manager HTTP/1.1 server."
  FLAGS:
    port : Nat; "TCP port to bind on 127.0.0.1 (1..65535)."
    db : String; "Path to the SQLite database file."
    "key-id" : String; "Active HMAC signing key identifier."
    secret : String; "Active HMAC signing secret (>= 16 bytes, or VAULT_SIGNING_SECRET)."
    "retired-secret" : Array String; "Comma-separated retired KID:SECRET entries."
    "ephemeral-secret"; "Generate an ephemeral random signing key (dev only)."
    ttl : Nat; "Session token time-to-live in seconds."
    "rate-limit" : Nat; "Maximum rate-limit units per window per client IP."
  EXTENSIONS:
    helpSubCommand;
    defaultValues! #[("port", "8080"), ("db", "vault.db"), ("key-id", "k1"),
      ("ttl", "3600"), ("rate-limit", "120")]
]

/-- Entry point for `vault_server`. -/
def main (args : List String) : IO UInt32 :=
  vaultServerCmd.validate args
