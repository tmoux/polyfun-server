import PasswordManager

/-!
# `vault_server` executable

Starts the persistent SQLite-backed password manager HTTP/1.1 server with `KeyRing` signing-key
rotation.

Reads the active HMAC signing key from `VAULT_SIGNING_SECRET` (at least 16 bytes), or
`--secret KEY`, or generates an ephemeral 32-byte key when `--ephemeral-secret` is explicitly
passed for local dev. Retired keys still accepted during verification may be passed repeatedly via
`--retired-secret KID:SECRET`.

Usage:
```
vault_server [--port PORT] [--db PATH] [--key-id KID]
             [--secret KEY | --ephemeral-secret]
             [--retired-secret KID:SECRET]...
             [--ttl SEC] [--rate-limit N]
```
-/

open PasswordManager PolyFunServer.Seal PolyFunServer.Http

private structure CliOpts where
  port : UInt16 := 8080
  dbPath : System.FilePath := "vault.db"
  keyId : String := "k1"
  secret : Option String := none
  retiredSecrets : List (String × ByteArray) := []
  ephemeralSecret : Bool := false
  ttl : Nat := 3600
  rateLimit : Nat := 120

private def minSecretBytes : Nat := 16

private def isValidKeyId (kid : String) : Bool :=
  !kid.isEmpty && kid.toList.all fun c ↦ c.toNat ≥ 32 && c.toNat ≠ 127

private def parseRetiredSecret (raw : String) : Except String (String × ByteArray) :=
  match raw.splitOn ":" with
  | [] | [_] => .error s!"--retired-secret must be KID:SECRET (got '{raw}')"
  | kid :: rest =>
    let secret := ":".intercalate rest
    let bytes := secret.toUTF8
    if !isValidKeyId kid then
      .error "--retired-secret key ID must be non-empty without control characters"
    else if bytes.size < minSecretBytes then
      .error s!"retired signing secret for '{kid}' must be at least {minSecretBytes} bytes"
    else
      .ok (kid, bytes)

private def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | ["--port"], _ => .error "missing value for --port"
  | "--port" :: v :: rest, opts =>
    match v.toNat? with
    | some p =>
      if 1 ≤ p && p ≤ 65535 then parseArgs rest { opts with port := UInt16.ofNat p }
      else .error s!"--port must be between 1 and 65535 (got {v})"
    | none => .error s!"invalid --port: {v}"
  | ["--db"], _ => .error "missing value for --db"
  | "--db" :: v :: rest, opts => parseArgs rest { opts with dbPath := v }
  | ["--key-id"], _ => .error "missing value for --key-id"
  | "--key-id" :: v :: rest, opts =>
    if !isValidKeyId v then .error "--key-id must be non-empty without control characters"
    else parseArgs rest { opts with keyId := v }
  | ["--secret"], _ => .error "missing value for --secret"
  | "--secret" :: v :: rest, opts => parseArgs rest { opts with secret := some v }
  | ["--retired-secret"], _ => .error "missing value for --retired-secret"
  | "--retired-secret" :: v :: rest, opts =>
    match parseRetiredSecret v with
    | .ok entry => parseArgs rest { opts with retiredSecrets := opts.retiredSecrets ++ [entry] }
    | .error msg => .error msg
  | "--ephemeral-secret" :: rest, opts => parseArgs rest { opts with ephemeralSecret := true }
  | ["--ttl"], _ => .error "missing value for --ttl"
  | "--ttl" :: v :: rest, opts =>
    match v.toNat? with
    | some n =>
      if n > 0 then parseArgs rest { opts with ttl := n }
      else .error "--ttl must be positive"
    | none => .error s!"invalid --ttl: {v}"
  | ["--rate-limit"], _ => .error "missing value for --rate-limit"
  | "--rate-limit" :: v :: rest, opts =>
    match v.toNat? with
    | some n =>
      if n > 0 then parseArgs rest { opts with rateLimit := n }
      else .error "--rate-limit must be positive"
    | none => .error s!"invalid --rate-limit: {v}"
  | arg :: _, _ => .error s!"unknown argument: {arg}"

private def buildKeyRing (activeKid : String) (activeKey : ByteArray)
    (retired : List (String × ByteArray)) : Except String KeyRing :=
  let rec go (seen : KeyRing) (acc : List (String × ByteArray)) :
      List (String × ByteArray) → Except String KeyRing
    | [] => .ok { seen with retiredKeys := acc.reverse }
    | (kid, key) :: rest =>
      if seen.containsKid kid then
        .error s!"duplicate signing key ID '{kid}'"
      else
        go { seen with retiredKeys := (kid, key) :: seen.retiredKeys } ((kid, key) :: acc) rest
  go (KeyRing.single activeKid activeKey) [] retired

private def resolveKeyRing (opts : CliOpts) : IO (Except String KeyRing) := do
  let envSecret? ← IO.getEnv "VAULT_SIGNING_SECRET"
  if opts.secret.isSome && opts.ephemeralSecret then
    return .error "cannot combine --secret and --ephemeral-secret"
  match opts.secret.or envSecret? with
  | some s =>
    let bytes := s.toUTF8
    if bytes.size < minSecretBytes then
      pure (.error s!"signing secret must be at least {minSecretBytes} bytes")
    else
      pure (buildKeyRing opts.keyId bytes opts.retiredSecrets)
  | none =>
    if opts.ephemeralSecret then
      IO.eprintln
        "warning: using ephemeral random signing secret; sessions will not survive restarts"
      pure (buildKeyRing opts.keyId (← IO.getRandomBytes 32) opts.retiredSecrets)
    else
      pure (.error
        "missing signing secret: pass --secret KEY, set VAULT_SIGNING_SECRET (>= 16 bytes), \
         or pass --ephemeral-secret")

/-- Entry point for `vault_server`. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error msg =>
    IO.eprintln s!"vault_server: {msg}"
    IO.eprintln
      "usage: vault_server [--port PORT] [--db PATH] [--key-id KID] \
       [--secret KEY | --ephemeral-secret] [--retired-secret KID:SECRET]... \
       [--ttl SEC] [--rate-limit N]"
    return 2
  | .ok opts =>
    match ← resolveKeyRing opts with
    | .error msg =>
      IO.eprintln s!"vault_server: {msg}"
      return 2
    | .ok keyRing =>
      let cfg : VaultServerConfig := {
        http := {
          port := opts.port
          onHandlerError := fun err ↦ IO.eprintln s!"vault_server handler error: {err}"
        }
        dbPath := opts.dbPath
        keyRing := keyRing
        tokenTtlSeconds := opts.ttl
        rateLimitPerWindow := opts.rateLimit
      }
      IO.println (s!"vault_server listening on 127.0.0.1:{opts.port} " ++
        s!"(db: {opts.dbPath}, kid: {keyRing.activeKid})")
      serveVault cfg
      return 0
