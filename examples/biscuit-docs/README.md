# BiscuitDocs — Eclipse Biscuit Document Workspace Example

BiscuitDocs is a persistent, multi-user HTTP/1.1 document workspace backed by SQLite that
demonstrates how to build real-world, zero-trust authorization with **Eclipse Biscuit** tokens
(`polyfun-server-biscuit` + `biscuit-lean`) and `polyfun-server`.

Users register accounts, log in to receive a root-signed Ed25519 Biscuit session token, create
and edit private documents, and delegate **narrowly-scoped, revocable access** to others.

## Why Eclipse Biscuit Here?

With ordinary symmetric bearer tokens (like HMAC tokens), a client can only hand over its full
session token, and every microservice that checks tokens must hold the shared signing secret.

Using Eclipse Biscuit solves three concrete problems in this example:

1. **Offline client-side attenuation (public key only).** A client holding a valid token can
   append Datalog check blocks—restricting it to read-only methods, a single document ID, an
   expiry timestamp, or custom rules—without the root secret key and without calling the server.
   Anyone can also cryptographically **seal** the token to block further attenuation.
2. **Public-key-only downstream microservices.** The same server binary runs in
   `--verifier-only` mode, holding only the Ed25519 public key ring fetched from
   `GET /auth/public-keys` and serving `/docs/*` with zero signing secret.
3. **Request-aware Datalog authorization.** On every authenticated request, the server injects
   live HTTP/route facts and the current wall-clock time into the Biscuit authorizer before
   touching session state or burning token nullifiers.

## How It Works

### 1. Accounts & Session State Machine

Every Biscuit token encodes its server session state inside **authority block 0** (under the
`polyfun_claims` predicate using the kernel-verified binary codec), alongside the domain tag
`app("docshare");`:

```text
unauth
  └─ POST /auth/login (.consumeOnOk) ──▶ active(userId, role)
                                           ├─ POST /auth/delegate (.spawn) ──▶ child active token
                                           ├─ /docs* (.borrow) ──▶ stays active
                                           └─ POST /auth/logout (.consume) ──▶ closed (burned)
```

- `POST /auth/register` hashes passwords with `libsodium` Argon2id (`PolyFunServer.Crypto.Sodium`),
  storing PHC strings that embed per-user random salts and cost parameters. Public registration
  always assigns `.member`; admin elevation is out-of-band via `DocStore.setUserRole`.
- `POST /auth/login` verifies credentials via Argon2id (performing a dummy verification on unknown
  usernames) and mints a root-signed Ed25519 Biscuit with a unique monotonic `token_id` from
  SQLite (`token_counter`) and an expiry timestamp.
- `POST /auth/logout` burns the token's `token_id` in `spent_nullifiers` so it cannot be replayed.

### 2. Document CRUD, Ownership Isolation & Optimistic Locking

Each user owns private documents stored in SQLite (`id`, `owner`, `title`, `body`, `version`):

- **Compile-time + SQLite IDOR protection:** Document endpoints return ownership-refined dependent
  types (`OwnedDoc uid` and `OwnedDocList uid`), paired with `WHERE owner = ?` SQL predicates. A
  handler cannot compile if it returns a document not proven to belong to the caller, and accessing
  or deleting another user's document returns `404 Not Found`.
- **Optimistic concurrency:** Updates (`PUT /docs/:id`) include `expectedVersion`. If another
  writer has already bumped `version`, the server rejects the update with `409 Conflict` carrying
  the current version.

### 3. Offline Attenuation, Sealing & Request-Time Datalog Facts

Before passing a request to `Auth.compile`, `SessionAuth.biscuit` / `SessionAuth.biscuitVerifier`
invoke `withBiscuitSession` using the public key ring and inject these authorizer facts:

- Built-in HTTP & route facts: `http_method`, `http_path`, `http_segment`, `operation` (e.g.,
  `"read"` for `GET`/`HEAD`/`OPTIONS`), `route_template` (e.g., `"/docs/:id"`), `route_param`, and
  `resource_id` (e.g., `"1"`).
- Application fact: `current_time(<unix_seconds>)` (clamped to `Int64.maxValue` on overflow).
- Domain check: `docShareBiscuitConfig` enforces `allow if app("docshare");` against authority
  block 0 so tokens minted for another service under the same root key are rejected.

Clients can attenuate any unsealed token offline with only the server's public key:

- **Read-only:** `check if operation("read");`
- **Single document:** `check if route_template("/docs/:id"); check if resource_id({id});`
- **Time-bounded:** `check if current_time($t), $t <= {deadline};`
- **Custom Datalog:** arbitrary check expressions appended as a new block.
- **Sealing:** `sealBiscuitToken` replaces the trailing ephemeral key proof with a final signature
  so no further attenuation blocks can be appended.

Because authority claims are extracted strictly from block 0 (`extractAuthorityClaims_eq_ok_iff`),
appended attenuation blocks can only **narrow** permissions—they can never forge state claims or
escalate privileges. Because policy evaluation runs **outside** `Auth.compile`, a denied attenuated
request (such as calling `POST /auth/logout` with a read-only token) returns `403 Forbidden`
**without burning** the parent token's nullifier.

### 4. Delegation & Immediate Cascading Revocation

`POST /auth/delegate` uses `.spawn` token usage to mint an independent child Biscuit with its own
`token_id` without invalidating the caller's primary session. Because `checkRevocationOnBorrow` is
enabled in `docShareAuthConfig`, every `.borrow` request checks `spent_nullifiers`:

- Calling `POST /auth/logout` with the child token burns its `token_id`.
- Every offline-attenuated copy derived from that child token shares the same authority-block
  `token_id`, so all of them are immediately rejected with `409` on both the primary server and
  the verifier microservice—while the parent session remains active.

### 5. Split-Key Verifier & Zero-Downtime Key Rotation

- **Split-key microservice (`--verifier-only`):** Runs only `GET /health` and `/docs/*` with a
  `BiscuitPublicKeyRing` (never a secret key) and a read-only nullifier handler. Passing
  `--secret-key` or `DOCSHARE_SECRET_KEY` with `--verifier-only` is rejected at startup.
- **Zero-downtime rotation:** `docshare_server` accepts `--key-id N` for the active signing key
  and comma-separated `--retired-pubkey <id>:<b64url>,...` (via `Cli`) for previously active public
  keys. Existing tokens signed by retired keys continue verifying while new logins/delegations mint
  under the active key; removing a retired key cleanly prunes old tokens (`401`). Duplicate
  `rootKeyId` values are rejected on both server and client.

## HTTP API Overview

| Endpoint | State | Usage | Statuses | Verifier | Purpose |
| --- | --- | --- | --- | --- | --- |
| `GET /health` | public | — | `200` | Yes | Liveness (rate-limit exempt) |
| `GET /auth/public-keys` | public | — | `200` | No | Active & retired Ed25519 keys |
| `POST /auth/register` | public | — | `201`, `400`, `409` | No | Create account (`.member`) |
| `POST /auth/login` | `.unauth` | `.consumeOnOk` | `200`, `401` | No | Login & mint Biscuit |
| `POST /auth/delegate` | `.active` | `.spawn` | `200` | No | Mint revocable child token |
| `POST /auth/logout` | `.active` | `.consume` | `204` | No | Burn nullifier, close session |
| `GET /docs` | `.active` | `.borrow` | `200` | Yes | List caller's doc summaries |
| `POST /docs` | `.active` | `.borrow` | `201`, `400` | Yes | Create doc (`version = 1`) |
| `GET /docs/:id` | `.active` | `.borrow` | `200`, `404` | Yes | Fetch caller's document |
| `PUT /docs/:id` | `.active` | `.borrow` | `200`, `400`, `404`, `409` | Yes | Update w/ version |
| `DELETE /docs/:id` | `.active` | `.borrow` | `204`, `404` | Yes | Delete caller's document |

Authentication failures return `401` (missing/invalid/expired/unknown-key token), `403` (wrong
session state or denied Datalog attenuation check, with `x-auth-error: forbidden`), or `409`
(revoked/replayed token). Rate-limit rejections return `429` with a numeric `Retry-After` header.

## Architecture & Middleware Stack

```text
Client / docshare_cli
  ├─ Online:  register, login, delegate (.spawn), CRUD (.borrow), logout (.consume)
  └─ Offline: attenuate-readonly / attenuate-doc / attenuate-expires / attenuate-datalog /
              seal / inspect   (uses ONLY public key from GET /auth/public-keys)

Full Server (docshare_server)                  Verifier Microservice (--verifier-only)
  └─ HttpApp.withSecurityHeaders                 └─ HttpApp.withSecurityHeaders
       └─ HttpApp.withRateLimit (429)                 └─ HttpApp.withRateLimit (429)
            └─ HttpApp.ofService                           └─ HttpApp.ofService
                 ├─ DocShareService.publicApi                   ├─ GET /health (TrieRouter)
                 └─ SessionAuth.biscuit                         └─ SessionAuth.biscuitVerifier
                      └─ Auth.compile (BiscuitKeyRing)               └─ Auth.compileVerifier
                           └─ SqliteStore + users/docs                  (VerifierAuthInfra:
                              (Argon2id PHC hashes)                      no IssueE / no burn)
```

Layers from innermost to outermost:

1. **Trie router (`httpServer`):** Dispatches public routes before session routes.
2. **Single-pass Biscuit session layer (`SessionAuth.biscuit` / `SessionAuth.biscuitVerifier`):**
   Parses `Authorization: Bearer`, verifies Ed25519 signature chain and Datalog policies once against
   live HTTP/route facts and `current_time`, and forwards the `VerifiedBiscuit` into
   `Auth.compile` (or `Auth.compileVerifier` in `--verifier-only` mode) so policy denials return
   `403` without burning nullifiers.
3. **Mount layer (`HttpApp.ofService`):** Dispatches public routes first, falling through to
   the session pipeline with merged `405 Allow` headers.
4. **Outer guards (`HttpApp`):** Bounded, evicting per-IP fixed-window `HttpApp.withRateLimit`
   driven by inline `| noRateLimit` / `| tag "auth"` metadata plus security headers.

> **Security & demo notes:**
> - `SessionAuth.biscuit` and `SessionAuth.biscuitVerifier` encapsulate the single-pass verifier
>   handler so policy checks always run before `Auth.compile`.
> - In this single-SQLite demo, `--verifier-only` enforces read-only revocation access via
>   `revocationCheckHandler : Handler IO (RevocationCheckE Nat)` and `VerifierAuthInfra`
>   (no `IssueE`, no `NullifierOp.burn`) while keeping `docs` writable; production deployments can
>   split nullifiers into a separate read-only database replica.
> - Each authenticated request performs a single Ed25519 chain verification and Datalog
>   authorization pass before `Auth.compile` inspects claims. Use TLS in front of non-loopback
>   bindings (the server warns otherwise).
> - Token files written by `docshare_cli` use `SessionStore.atomicFile`, writing inside an
>   exclusive `0700` temporary directory with `0600` file permissions before atomic rename.

## Codebase Map

- [BiscuitDocs/Model.lean](BiscuitDocs/Model.lean): `Role`, `DocSessionState`, `DocError`
  (`deriving Wire, HttpError`), `BoundedString` request DTOs, `OwnedDoc`/`OwnedDocList`, and
  validation delegating to `PolyFunServer.Sqlite`.
- [BiscuitDocs/Keys.lean](BiscuitDocs/Keys.lean): `PublicKeyRingResp` parsing/validation,
  `docShareBiscuitConfig`, and offline attenuate/seal/inspect wrappers (reusing
  `PolyFunServer.Biscuit` key helpers).
- [BiscuitDocs/Api.lean](BiscuitDocs/Api.lean): declarative `routes` and cohesive `service` specs
  (`DocsRoutes`, `DocShareService`, `DocsVerifierService`) with inline `| noRateLimit`,
  `| tag "auth"`, `| when ... => ...` mount guards, and `PUnit`-elided transitions.
- [BiscuitDocs/Store.lean](BiscuitDocs/Store.lean): `DocStore` built on shared
  `PolyFunServer.Sqlite.SqliteStore` (using `store.sql.tokenStore` and
  `store.sql.revocationCheckHandler` directly) with Argon2id PHC password hashes, exception-safe
  `withStmt` queries, and out-of-band `setUserRole`.
- [BiscuitDocs/Server.lean](BiscuitDocs/Server.lean): `CommonServerConfig` + `HttpApp.ofService`
  assembly (`docShareApp`, `docsVerifierApp`) sharing `docsHandlers`, zero-repeat
  `HttpApp.withRateLimit`, and `SessionAuth.biscuit` / `SessionAuth.biscuitVerifier`.
- [BiscuitDocs/ServerMain.lean](BiscuitDocs/ServerMain.lean): `docshare_server` CLI on `Cli`
  (full and `--verifier-only` modes, `--print-routes`, `--print-mermaid`, reusing
  `ClientConfig.parseHostAddr`).
- [BiscuitDocs/CliMain.lean](BiscuitDocs/CliMain.lean): `docshare_cli` executable on `Cli`
  using `SessionStore.atomicFile`, `DocShareService.sessionClient` (`StoredServiceClient`), and
  `ClientConfig.parseHostAddr` (online workspace commands and offline Biscuit commands).
- [BiscuitDocsTest/Main.lean](BiscuitDocsTest/Main.lean): live loopback TCP + SQLite + Ed25519
  test suite using `DocShareService.{withLoopbackClient,testClient}` and
  `DocsVerifierService.testClient`.

### Formal Guarantees

- **Service-level proofs (`service` macro):** `DocShareService` and `DocsVerifierService`
  automatically discharge codec lawfulness, well-formedness, borrow-safety, and public/session
  disjointness at elaboration time.
- **Least-privilege verifier (`DocsVerifierService.allBorrow`):** `VerifiedServiceGroup.allBorrow`
  discharges its `allBorrow = true` obligation by default tactic at the call site, feeding
  `SessionAuth.biscuitVerifier` / `compileVerifier` so neither `IssueE` nor `NullifierOp.burn`
  exists in the verifier's effect signature.

## Build & Test

Requires `libsodium` and `libcrypto` (provided automatically by the repository's `nix develop`
shell):

```bash
nix develop -c bash -c 'cd examples/biscuit-docs && lake build && lake test && lake lint'
```

The test suite exercises live TCP + SQLite scenarios plus zero-socket `testClient` checks: public
endpoints and validation, login and offline inspection, CRUD / optimistic locking / IDOR /
concurrent creates / flat `ServiceClient`, read-only attenuation (confirming denied logout does
not burn parent), chained doc-scoped attenuation and Datalog injection resistance, time-bounded
attenuation, sealing, `.spawn` delegation, split-key verifier enforcement, cascading revocation,
zero-downtime key rotation and pruning, rate limiting (`429 Retry-After`), and static
route/manifest/Mermaid export.

## Step-by-Step Walkthrough

### 1. Start the full server

```bash
cd examples/biscuit-docs
lake build
SERVER=../../.lake/build/bin/docshare_server
CLI=../../.lake/build/bin/docshare_cli

$SERVER --port 8090 --db /tmp/docshare.db --ephemeral-key
```

Note the printed active public key line, e.g. `1:<base64url-pubkey>`. You can also inspect the
auto-generated route table with `--print-routes` or the session state diagram with
`--print-mermaid`.

### 2. Register, log in, create docs, and save the public key

```bash
$CLI public-keys --port 8090 --save /tmp/docshare.pub
$CLI register alice 'alice-pass!' --port 8090
$CLI login alice 'alice-pass!' --port 8090 --token-file /tmp/alice.tok
$CLI create "Design Spec" "Secret v1" --port 8090 --token-file /tmp/alice.tok
$CLI create "Roadmap" "Q1 plan" --port 8090 --token-file /tmp/alice.tok
```

### 3. Spawn a revocable delegate token and attenuate it **offline**

```bash
# Mint an independent child token without invalidating alice.tok
$CLI delegate /tmp/child.tok --port 8090 --token-file /tmp/alice.tok

# Restrict strictly to read-only GETs on document #1 (zero network calls!)
$CLI attenuate-readonly /tmp/child.tok /tmp/child-ro.tok --pubkey-file /tmp/docshare.pub
$CLI attenuate-doc 1 /tmp/child-ro.tok /tmp/child-ro-doc1.tok --pubkey-file /tmp/docshare.pub
$CLI seal /tmp/child-ro-doc1.tok /tmp/share.tok --pubkey-file /tmp/docshare.pub
$CLI inspect /tmp/share.tok --pubkey-file /tmp/docshare.pub
```

### 4. Use the attenuated token against a **public-key-only verifier**

In another terminal, start the verifier microservice holding **only** the public key (no
signing secret):

```bash
$SERVER --verifier-only --port 8091 --db /tmp/docshare.db \
  --public-key "$(cat /tmp/docshare.pub)"
```

Test authorization against port `8091`:

```bash
$CLI get 1 --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok    # 200 OK
$CLI get 2 --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok    # 403
$CLI delete 1 --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok # 403
```

### 5. Cascading revocation

```bash
# Revoke child.tok on the issuer server (alice.tok stays active!)
$CLI logout --port 8090 --token-file /tmp/child.tok

# The offline-attenuated share.tok is now immediately rejected (409) on the verifier:
$CLI get 1 --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok
```

### 6. Zero-downtime key rotation

Restart the issuer with a new active secret key (`--key-id 2`) while keeping the old public key
as retired:

```bash
DOCSHARE_SECRET_KEY="<new-b64url-32-byte-secret>" \
  $SERVER --port 8090 --db /tmp/docshare.db --key-id 2 \
  --retired-pubkey "$(cat /tmp/docshare.pub)"
```

Existing `keyId = 1` tokens continue to verify, revoked nullifiers stay revoked, and new logins or
delegations mint under `keyId = 2`. Once old tokens expire, remove `--retired-pubkey` to reject
`keyId = 1` with `401`.

## CLI & Server Reference

**`docshare_server` flags:** `--host` (`127.0.0.1`), `--port` (`8090`), `--db` (`docshare.db`),
`--key-id N|none` (`1`), `--secret-key B64` (or `DOCSHARE_SECRET_KEY`), `--retired-pubkey SPEC,...`
(comma-separated), `--ephemeral-key`, `--verifier-only`, `--public-key SPEC`, `--ttl` (`3600`),
`--rate-limit` (`120`), `--window-ms` (`60000`), `--print-routes`, `--print-mermaid`, `--help`,
plus the `help` subcommand.

**`docshare_cli` shared subcommand flags:** `--host` (`127.0.0.1`), `--port` (`8090`),
`--token-file` (`.docshare.token`), `--pubkey SPEC`, `--pubkey-file PATH` (pass at most one of
`--pubkey` or `--pubkey-file`).

**`docshare_cli` subcommands:**
- Online: `health`, `public-keys [--save PATH]`, `register <user> <pass>`, `login <user> <pass>`,
  `delegate <out>`, `logout`, `list`, `create <title> <body>`, `get <id>`,
  `update <id> <version> <title> <body>`, `delete <id>`.
- Offline (public-key-only): `attenuate-readonly <in> <out>`, `attenuate-doc <id> <in> <out>`,
  `attenuate-expires <unix-sec> <in> <out>`, `attenuate-datalog <code> <in> <out>`,
  `seal <in> <out>`, `inspect <token>`.
