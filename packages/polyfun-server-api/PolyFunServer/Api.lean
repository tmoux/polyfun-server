module

public import PolyFunServer.Api.Wire
public import PolyFunServer.Api.Error
public import PolyFunServer.Api.Response
public import PolyFunServer.Api.Negotiation
public import PolyFunServer.Api.Parts
public import PolyFunServer.Api.Request
public import PolyFunServer.Api.Cookie
public import PolyFunServer.Api.Form
public import PolyFunServer.Api.Multipart
public import PolyFunServer.Api.Endpoint
public import PolyFunServer.Api.Spec
public import PolyFunServer.Api.Compile
public import PolyFunServer.Api.Group
public import PolyFunServer.Api.Route
public import PolyFunServer.Api.Soundness
public import PolyFunServer.Api.TrieRouter
public import PolyFunServer.Api.Policy
public import PolyFunServer.Api.Middleware
public import PolyFunServer.Api.Derive
public import PolyFunServer.Api.Verify
public import PolyFunServer.Api.Syntax

/-!
# `polyfun-server-api`

Pure, transport-independent typed HTTP API specification DSL (combinators and declarative
`routes`/`service` commands), compiled `Type 0` prefix-trie router and `PolicyMatcher`,
polynomial-functor middleware, `VerifiedApi`/`VerifiedService` bundles with diagnostic tactics,
and kernel-verified routing and response codec soundness theorems. Static introspection lives in
the opt-in `PolyFunServer.Api.Introspect` module.
-/
