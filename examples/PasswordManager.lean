module

public import PasswordManager.Model
public import PasswordManager.Crypto
public import PasswordManager.Store
public import PasswordManager.Api
public import PasswordManager.Proofs
public import PasswordManager.Server
public import PasswordManager.Client

/-!
# `PasswordManager` example library

End-to-end persistent password manager demonstrating `polyfun-server`:
* Stateful authentication & privilege protocol (`unauth → mfaPending → active ↔ locked / stepUp →
  closed`) with cryptographic HMAC-SHA256 session tokens and replay protection.
* Ownership-refined dependent responses enforcing tenant isolation at the type level.
* Persistent SQLite storage (`leansqlite`) for users, encrypted vault entries, optimistic
  concurrency versions, spent token nullifiers, and token IDs.
* HTTP/1.1 TCP server and typed CLI client with RFC 9110 rate limiting.
-/
