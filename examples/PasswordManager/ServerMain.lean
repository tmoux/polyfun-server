import PasswordManager

/-!
# `vault_server` executable

Starts the persistent SQLite-backed password manager HTTP/1.1 server.

Reads the HMAC signing key from `VAULT_SIGNING_SECRET` (at least 16 bytes), or `--secret KEY`, or
generates an ephemeral 32-byte key when `--ephemeral-secret` is explicitly passed for local dev.

Usage:
```
vault_server [--port PORT] [--db PATH] [--secret KEY | --ephemeral-secret]
             [--ttl SEC] [--rate-limit N]
```
-/

open PasswordManager PolyFunServer.Http

private structure CliOpts where
  port : UInt16 := 8080
  dbPath : System.FilePath := "vault.db"
  secret : Option String := none
  ephemeralSecret : Bool := false
  ttl : Nat := 3600
  rateLimit : Nat := 120

private def minSecretBytes : Nat := 16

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
  | ["--secret"], _ => .error "missing value for --secret"
  | "--secret" :: v :: rest, opts => parseArgs rest { opts with secret := some v }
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

private def resolveSigningSecret (opts : CliOpts) : IO (Except String ByteArray) := do
  let envSecret? ← IO.getEnv "VAULT_SIGNING_SECRET"
  match opts.secret.or envSecret? with
  | some s =>
    let bytes := s.toUTF8
    if bytes.size < minSecretBytes then
      pure (.error s!"signing secret must be at least {minSecretBytes} bytes")
    else
      pure (.ok bytes)
  | none =>
    if opts.ephemeralSecret then
      IO.eprintln
        "warning: using ephemeral random signing secret; sessions will not survive restarts"
      pure (.ok (← IO.getRandomBytes 32))
    else
      pure (.error
        "missing signing secret: set VAULT_SIGNING_SECRET (>= 16 bytes) or pass --ephemeral-secret")

/-- Entry point for `vault_server`. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error msg =>
    IO.eprintln s!"vault_server: {msg}"
    IO.eprintln
      "usage: vault_server [--port PORT] [--db PATH] [--secret KEY | --ephemeral-secret] \
       [--ttl SEC] [--rate-limit N]"
    return 2
  | .ok opts =>
    match ← resolveSigningSecret opts with
    | .error msg =>
      IO.eprintln s!"vault_server: {msg}"
      return 2
    | .ok secretBytes =>
      let cfg : VaultServerConfig := {
        http := {
          port := opts.port
          onHandlerError := fun err ↦ IO.eprintln s!"vault_server handler error: {err}"
        }
        dbPath := opts.dbPath
        signingSecret := secretBytes
        tokenTtlSeconds := opts.ttl
        rateLimitPerWindow := opts.rateLimit
      }
      IO.println s!"vault_server listening on 127.0.0.1:{opts.port} (db: {opts.dbPath})"
      serveVault cfg
      return 0
