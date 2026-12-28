module

public import PasswordManager.Model
public import PasswordManager.Crypto
public import PasswordManager.Store
public import PasswordManager.Api
public import PasswordManager.Server
public import PasswordManager.Client

/-!
# `PasswordManager` example library

End-to-end persistent password manager demonstrating `polyfun-server`:
* Stateful authentication and privilege protocol (`unauth → mfaPending → active ↔ locked / stepUp →
  closed`) declared via `routes` and `service` (`VaultService`).
* Argon2id password hashing (`PolyFunServer.Crypto.Sodium`) and RFC 6238 TOTP-SHA256 MFA codes.
* Ownership-refined dependent responses enforcing tenant isolation at the type level.
* Shared SQLite persistence (`PolyFunServer.Sqlite`) for users, encrypted vault entries, optimistic
  concurrency versions, spent token nullifiers, and monotonic token IDs.
* `HttpApp`-composed HTTP/1.1 TCP server, `ServiceClient`, and `Cli`-based executables.
-/
