import BiscuitDocs.Model
import BiscuitDocs.Keys
import BiscuitDocs.Api
import BiscuitDocs.Store
import BiscuitDocs.Server
import BiscuitDocs.Client

/-!
# `BiscuitDocs`

End-to-end Eclipse Biscuit document workspace example demonstrating:
* Ed25519 Biscuit root-signed session tokens with `rootKeyId` rotation and pruning.
* Offline client-side Datalog attenuation (read-only, single-document, expiring, arbitrary).
* Cryptographic sealing against further attenuation.
* Delegated child tokens (`.spawn`) with immediate cascading revocation on `.borrow` calls.
* Split-key public-key-only verifier microservice (`docsVerifierService_allBorrow`).
* Argon2id password hashing, shared `PolyFunServer.Sqlite` persistence, `routes`/`service`,
  `HttpApp`, `ServiceClient`, and `Cli`-based executables.
-/
