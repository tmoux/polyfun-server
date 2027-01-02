module

public import PolyFunServer.Api.Wire
public import PolyFunServer.Schema

/-!
# HTTP error types and codecs

Supports both error handling styles:

* **Typed fallible endpoints (`Except E α`)**: `ErrorStatus E` pairs with `[WireCodec E]` to map
  domain errors to statically proven non-success HTTP status codes plus canonical JSON payloads.
* **Ad-hoc handler errors (`ExceptT HttpError m`)**: `HttpError` carries status,
  machine-readable code, message, and optional extra headers.
* **Routing and client errors**: `RouteError` (404 / 405 + `Allow` / 400) and
  `ResponseDecodeError`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- Structured HTTP error value for ad-hoc short-circuiting via `ExceptT HttpError m`. -/
structure HttpError where
  /-- HTTP status code (typically 4xx or 5xx). -/
  status : Std.Http.Status
  /-- Short machine-readable error code (e.g. `"not_found"`, `"unauthorized"`). -/
  code : String
  /-- Human-readable error description. -/
  message : String
  /-- Optional extra response headers (e.g. `Retry-After`, `Allow`). -/
  headers : List (String × String) := []
  deriving Repr

namespace HttpError

/-- Construct a `400 Bad Request` error. -/
def badRequest (message : String) (code : String := "bad_request") : HttpError :=
  ⟨.badRequest, code, message, []⟩

/-- Construct a `401 Unauthorized` error. -/
def unauthorized (message : String) (code : String := "unauthorized") : HttpError :=
  ⟨.unauthorized, code, message, []⟩

/-- Construct a `403 Forbidden` error. -/
def forbidden (message : String) (code : String := "forbidden") : HttpError :=
  ⟨.forbidden, code, message, []⟩

/-- Construct a `404 Not Found` error. -/
def notFound (message : String) (code : String := "not_found") : HttpError :=
  ⟨.notFound, code, message, []⟩

/-- Construct a `405 Method Not Allowed` error with a deduplicated `allow` header. -/
def methodNotAllowed (allowed : List Std.Http.Method) : HttpError :=
  let allowVal := String.intercalate ", " (allowed.eraseDups.map toString)
  ⟨.methodNotAllowed, "method_not_allowed", "Method not allowed", [("allow", allowVal)]⟩

/-- Construct a `409 Conflict` error. -/
def conflict (message : String) (code : String := "conflict") : HttpError :=
  ⟨.conflict, code, message, []⟩

/-- Construct a `413 Payload Too Large` error. -/
def payloadTooLarge (message : String := "Payload too large") : HttpError :=
  ⟨.payloadTooLarge, "payload_too_large", message, []⟩

/-- Construct a `429 Too Many Requests` error with a `retry-after` header. -/
def tooManyRequests (retryAfter : String) (message : String := "Too many requests") : HttpError :=
  ⟨.tooManyRequests, "too_many_requests", message, [("retry-after", retryAfter)]⟩

/-- Construct a `500 Internal Server Error`. -/
def internalServerError (message : String := "Internal server error") : HttpError :=
  ⟨.internalServerError, "internal_server_error", message, []⟩

/-- Render an `HttpError` as a JSON `HttpResponse`. -/
def toHttpResponse (e : HttpError) : HttpResponse HttpBody where
  status := e.status
  headers := e.headers
  body := .json (Lean.Json.mkObj [("code", Lean.Json.str e.code),
    ("message", Lean.Json.str e.message)])

end HttpError

/-- Typeclass mapping a typed domain error `E` to a 4xx/5xx HTTP error status code. -/
class ErrorStatus (E : Type) where
  /-- Client or server error HTTP status code (`400..599`) emitted when this error is returned. -/
  toStatus : E → Std.Http.Status
  /-- Every error value maps to a 4xx/5xx HTTP status. -/
  status_isError : ∀ e : E, isErrorStatus (toStatus e) = true := by
    intro e; cases e <;> rfl

/-- Every `ErrorStatus` value maps to a non-2xx HTTP status. -/
theorem ErrorStatus.status_nonSuccess {E : Type} [es : ErrorStatus E] (e : E) :
    isSuccessStatus (es.toStatus e) = false :=
  isSuccessStatus_eq_false_of_isErrorStatus (es.status_isError e)

/-- Outcome of routing a request that did not match an active endpoint. -/
inductive RouteError : Type where
  /-- Route exists in another protocol state and requires authentication (`401`). -/
  | unauthorized
  /-- Route exists in another protocol state not reachable from the caller's state (`403`). -/
  | forbidden
  /-- No route matched the request path (`404`). -/
  | notFound
  /-- Path matched at least one route, but not with the request's HTTP method (`405`). -/
  | methodNotAllowed (allowed : List Std.Http.Method)
  /-- Path and method matched, but a capture, query, header, or body failed to decode (`400`). -/
  | badRequest (detail : String)
  deriving DecidableEq, BEq, Repr

namespace RouteError

/-- Convert a `RouteError` into a standard `HttpError`. -/
def toHttpError : RouteError → HttpError
  | .unauthorized => HttpError.unauthorized "authentication required"
  | .forbidden => HttpError.forbidden "endpoint not available in current session state"
  | .notFound => HttpError.notFound "Route not found"
  | .methodNotAllowed allowed => HttpError.methodNotAllowed allowed
  | .badRequest detail => HttpError.badRequest detail

/-- Render a `RouteError` directly to an `HttpResponse`. -/
def toHttpResponse (e : RouteError) : HttpResponse HttpBody :=
  e.toHttpError.toHttpResponse

end RouteError

/-- Errors surfaced by a typed HTTP client when decoding a server response. -/
inductive ResponseDecodeError : Type where
  /-- Response status, headers, or body failed to decode. -/
  | decodeError (detail : String)
  deriving DecidableEq, BEq, Repr

/-! ## Handler monad and short-circuiting helpers -/

universe v

/-- Server handler monad combining an effect monad `m : Type → Type` (defaulting to `IO`) with
typed domain errors `E`. Definitionally equal to `m (Except E α)`. -/
abbrev ApiM (E : Type) (m : Type → Type := IO) : Type → Type :=
  ExceptT E m

/-- Run an `ExceptT E m α` / `ApiM E m α` computation directly as `m (Except E α)`. -/
abbrev ApiM.run {E : Type} {m : Type → Type v} {α : Type} (act : ExceptT E m α) :
    m (Except E α) :=
  act

/-- Short-circuit with `err` when `cond` is `false`. -/
def ensure {E : Type} {f : Type → Type v} [Pure f] [MonadExceptOf E f]
    (cond : Bool) (err : E) : f Unit :=
  if cond then pure () else throwThe E err

/-- Unwrap an `Option α`, throwing `err` on `none`. -/
def _root_.Option.orThrow {E : Type} {f : Type → Type v} {α : Type} [Pure f] [MonadExceptOf E f]
    (o : Option α) (err : E) : f α :=
  match o with
  | some a => pure a
  | none => throwThe E err

/-- Map a monadic `Bool` check directly into `Except E α`. -/
def _root_.Except.condM {m : Type → Type v} [Functor m] {E α : Type}
    (cond : m Bool) (onTrue : α) (onFalse : E) : m (Except E α) :=
  (fun b ↦ if b then .ok onTrue else .error onFalse) <$> cond

end PolyFunServer.Api
