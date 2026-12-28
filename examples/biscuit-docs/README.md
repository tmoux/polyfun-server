# BiscuitDocs — Eclipse Biscuit End-to-End Example

A complete, zero-trust document workspace demonstrating how to use **Eclipse Biscuit** tokens
(`polyfun-server-biscuit` + `biscuit-lean`) with `polyfun-server`:

- **Root-signed Ed25519 Biscuit sessions** carrying state-typed `TokenClaims DocSessionState`
  strictly inside authority block 0 (`extractAuthorityClaims_eq_ok_iff`).
- **Offline client-side attenuation** using only the public key fetched from
  `GET /auth/public-keys` (no root secret key, no network calls):
  - Read-only (`check if operation("read");`)
  - Single-document (`check if route_template("/docs/:id"); check if resource_id({id});`)
  - Time-bounded (`check if current_time($t), $t <= {deadline};`)
  - Arbitrary custom Datalog checks
  - Cryptographic sealing (`sealBiscuitToken`) blocking further attenuation
- **Delegated child tokens** (`POST /auth/delegate`, `.spawn`) with immediate **cascading
  revocation** on `.borrow` calls (revoking a delegate token immediately rejects every
  offline-attenuated copy derived from it while keeping the parent session active).
- **Split-key public-key-only verifier microservice** (`docshare_server --verifier-only`):
  statically proven (`docsVerifierApi_allBorrow`) to contain only `.borrow` endpoints, taking
  only `BiscuitPublicKeyRing` and a read-only SQLite nullifier lookup.
- **Zero-downtime Ed25519 `rootKeyId` rotation** and retired-key pruning.
- **Ownership-refined responses** (`OwnedDoc`, `OwnedDocList`) preventing IDOR at compile time.
- **Compiled prefix-trie routing** (`httpServerFast`), rate limiting (`429 Retry-After`),
  security headers, persistent SQLite storage (`leansqlite`), and `SessionHandle` over `HttpPool`.

## Architecture

```text
Client / docshare_cli
  ├─ Online:  register, login, delegate (.spawn), CRUD (.borrow), logout (.consume)
  └─ Offline: attenuate-readonly / attenuate-doc / attenuate-expires / attenuate-datalog /
              seal / inspect   (uses ONLY public key from GET /auth/public-keys)

Full Server (docshare_server)                  Verifier Microservice (--verifier-only)
  └─ securityHeadersMiddleware                   └─ securityHeadersMiddleware
       └─ httpThrottle (429 Retry-After)              └─ httpThrottle (429 Retry-After)
            └─ mountPublicAndSession                       └─ mountPublicAndSession
                 ├─ publicApi (TrieRouter)                      ├─ GET /health (TrieRouter)
                 └─ biscuitRequestPolicyMiddleware              └─ biscuitRequestPolicyMiddleware
                      └─ bearerServerMiddleware                      └─ bearerServerMiddleware
                           └─ Auth.compile (BiscuitKeyRing)               └─ Auth.compile
                                └─ SQLite (users, docs,                      (BiscuitPublicKeyRing
                                   spent_nullifiers, counter)                + read-only nullifiers)
```

> **Security & demo notes:**
> - Accounts registered via `POST /auth/register` always receive `.member`; admin elevation is
>   out-of-band (`DocStore.setUserRole`).
> - `docShareBiscuitConfig` enforces `allow if app("docshare");` against authority block 0 to
>   reject cross-service tokens if a root key is ever shared.
> - In this single-SQLite demo, `--verifier-only` enforces read-only nullifier access in Lean
>   (`readOnlyNullifierHandler`) while keeping `docs` writable; production deployments can split
>   nullifiers into a separate read-only database replica.
> - Each authenticated request runs full Ed25519 chain verification in Layer 3 (policy) and
>   Layer 2 (claims); use TLS in front of non-loopback bindings.

## Build & Test

Requires `libsodium` and `libcrypto` (provided automatically by the repository's `nix develop`
shell):

```bash
nix develop -c bash -c 'cd examples/biscuit-docs && lake build && lake test && lake lint'
```

## Step-by-Step Walkthrough

### 1. Start the full server

```bash
cd examples/biscuit-docs
lake build
SERVER=../../.lake/build/bin/docshare_server
CLI=../../.lake/build/bin/docshare_cli

$SERVER --port 8090 --db /tmp/docshare.db --ephemeral-key
```

Note the printed active public key line, e.g. `1:<base64url-pubkey>`.

### 2. Register, log in, create docs, and save the public key

```bash
$CLI --port 8090 public-keys --save /tmp/docshare.pub
$CLI --port 8090 register alice 'alice-pass!'
$CLI --port 8090 --token-file /tmp/alice.tok login alice 'alice-pass!'
$CLI --port 8090 --token-file /tmp/alice.tok create "Design Spec" "Secret v1"
$CLI --port 8090 --token-file /tmp/alice.tok create "Roadmap" "Q1 plan"
```

### 3. Spawn a revocable delegate token and attenuate it **offline**

```bash
# Mint an independent child token without invalidating alice.tok
$CLI --port 8090 --token-file /tmp/alice.tok delegate /tmp/child.tok

# Restrict strictly to read-only GETs on document #1 (zero network calls!)
$CLI --pubkey-file /tmp/docshare.pub attenuate-readonly /tmp/child.tok /tmp/child-ro.tok
$CLI --pubkey-file /tmp/docshare.pub attenuate-doc 1 /tmp/child-ro.tok /tmp/child-ro-doc1.tok
$CLI --pubkey-file /tmp/docshare.pub seal /tmp/child-ro-doc1.tok /tmp/share.tok
$CLI --pubkey-file /tmp/docshare.pub inspect /tmp/share.tok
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
$CLI --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok get 1  # 200 OK
$CLI --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok get 2  # 403 Forbidden
$CLI --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok delete 1 # 403
```

### 5. Cascading revocation

```bash
# Revoke child.tok on the issuer server (alice.tok stays active!)
$CLI --port 8090 --token-file /tmp/child.tok logout

# The offline-attenuated share.tok is now immediately rejected (409) on the verifier:
$CLI --port 8091 --pubkey-file /tmp/docshare.pub --token-file /tmp/share.tok get 1
```
