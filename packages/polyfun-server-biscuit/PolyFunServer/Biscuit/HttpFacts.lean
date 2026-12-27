import Biscuit
import PolyFunServer.Api

/-!
# Per-request HTTP and `ApiSpec` Datalog facts for Biscuit authorization

Constructs structured `Biscuit.Datalog.Fact` values directly from `HttpRequest HttpBody` and
`ApiSpec` route templates, interning every predicate name and string value straight into
`Authorizer.symbols` without parsing Datalog text. This guarantees URL path segments and
resource identifiers can never inject Datalog syntax or rules.

Reserved predicate names emitted by this module (do not reuse in caller `extraFacts`):
`http_method`, `http_path`, `http_segment`, `operation`, `route_template`, `route_param`,
and `resource_id`.

Note: because `http_path` and `.captureAll` values join decoded segments with `"/"`,
segments containing literal `"/"` (from `%2F`) can alias in the joined string; prefer
`http_segment(i, seg)` or single-segment `.capture` (`route_param` / `resource_id`) when
exact segment identity matters.
-/

namespace PolyFunServer.Biscuit

open PolyFunServer.Api
open _root_.Biscuit.Datalog _root_.Biscuit.Format

/-- Default maximum number of decoded path segments emitted as `http_segment` facts,
bounding symbol-table interning work and staying well under `RunLimits.specDefault.maxFacts`. -/
def defaultMaxHttpSegments : Nat := 64

/-- Typed ground Datalog value injected into a Biscuit `Authorizer` without string parsing. -/
inductive DatalogValue where
  /-- UTF-8 string value (interned into `Authorizer.symbols`). -/
  | str (val : String)
  /-- Signed 64-bit integer value. -/
  | int (val : Int64)
  /-- Boolean value. -/
  | bool (val : Bool)
  /-- Raw byte array value. -/
  | bytes (val : ByteArray)
  deriving DecidableEq

/-- A ground Datalog fact `(predicate, args)` constructed structurally. -/
structure DatalogFact where
  /-- Predicate name (e.g. `"http_method"`, `"operation"`, `"route_param"`). -/
  predicate : String
  /-- Ordered ground term arguments. -/
  args : List DatalogValue
  deriving DecidableEq

/-- Convert a `DatalogValue` into a Biscuit `Term`, interning strings into `st`. -/
private def internDatalogValue (st : SymbolTable) : DatalogValue → SymbolTable × Term
  | .str s =>
    let (st', idx) := st.intern s
    (st', .string idx)
  | .int n => (st, .integer n)
  | .bool b => (st, .bool b)
  | .bytes bs => (st, .bytes bs)

/-- Add a single structured `DatalogFact` directly to `auth` (no Datalog text parsing),
invalidating any cached `world` state so rule closure incorporates the new fact. -/
def addDatalogFact (auth : _root_.Biscuit.Authorizer) (fact : DatalogFact) :
    _root_.Biscuit.Authorizer :=
  let (st1, predIdx) := auth.symbols.intern fact.predicate
  let (st2, revTerms) :=
    fact.args.foldl (init := (st1, ([] : List Term))) fun (st, acc) v ↦
      let (st', term) := internDatalogValue st v
      (st', term :: acc)
  let built : Fact := { predicate := { name := predIdx, terms := revTerms.reverse.toArray } }
  { auth with
    symbols := st2
    facts := auth.facts.push built
    world := {}
    worldConverged := false }

/-- Add a list of structured `DatalogFact`s directly to `auth` in order. -/
def addDatalogFacts (auth : _root_.Biscuit.Authorizer) (facts : List DatalogFact) :
    _root_.Biscuit.Authorizer :=
  facts.foldl addDatalogFact auth

/-- Canonical uppercase HTTP method name for Datalog facts. -/
def httpMethodName (m : Std.Http.Method) : String :=
  toString m |>.toUpper

/-- Default operation classification derived from an HTTP method:
safe read methods (`GET`, `HEAD`, `OPTIONS`) map to `"read"`; all others (including `TRACE`)
map to `"write"`. -/
def defaultOperationOfMethod : Std.Http.Method → String
  | .get | .head | .options => "read"
  | _ => "write"

/-- Extract structured per-request HTTP facts directly from `req`:
* `http_method(<METHOD>)`
* `http_path("/seg1/seg2")`
* `http_segment(<index>, <segment>)` for up to `maxSegments` decoded path segments
* `operation("read" | "write")` -/
def httpRequestFacts (req : HttpRequest HttpBody)
    (maxSegments : Nat := defaultMaxHttpSegments) : List DatalogFact :=
  let base : List DatalogFact :=
    [ { predicate := "http_method", args := [.str (httpMethodName req.method)] }
    , { predicate := "http_path", args := [.str ("/" ++ String.intercalate "/" req.path)] }
    , { predicate := "operation", args := [.str (defaultOperationOfMethod req.method)] } ]
  let segFacts :=
    ((req.path.take maxSegments).mapIdx fun i seg ↦
      { predicate := "http_segment", args := [.int (Int64.ofNat i), .str seg] })
  base ++ segFacts

/-- Soundly extract `(paramName, decodedValue)` pairs for `.capture` and `.captureAll` parts
of a route specification against decoded path `segs`. Checks literal equality, explicitly skips
non-path `RoutePart`s, and returns `none` if the path shape does not match. -/
def extractEndpointCaptures : List RoutePart → List String → Option (List (String × String))
  | [], [] => some []
  | [], _ :: _ => none
  | .lit s :: rest, seg :: segs =>
    if s == seg then extractEndpointCaptures rest segs else none
  | .lit _ :: _, [] => none
  | .capture name _ _ :: rest, seg :: segs =>
    (extractEndpointCaptures rest segs).map ((name, seg) :: ·)
  | .capture _ _ _ :: _, [] => none
  | .captureAll name _ _ :: rest, segs =>
    -- Trailing catch-all consumes all remaining segments; remaining parts must be non-path.
    if (RequestSpec.pathPattern rest).isEmpty then
      some [(name, String.intercalate "/" segs)]
    else
      none
  | .queryParam _ _ _ :: rest, segs
  | .queryParamReq _ _ _ :: rest, segs
  | .queryParams _ _ _ :: rest, segs
  | .queryFlag _ :: rest, segs
  | .header _ _ _ :: rest, segs
  | .headerReq _ _ _ :: rest, segs
  | .headers _ _ _ :: rest, segs
  | .cookie _ _ _ :: rest, segs
  | .cookieReq _ _ _ :: rest, segs
  | .jsonBody _ _ :: rest, segs
  | .rawBody _ :: rest, segs
  | .formBody :: rest, segs
  | .multipartBody :: rest, segs =>
    extractEndpointCaptures rest segs

/-- Match `req` by HTTP method and path pattern against **all** endpoints in `api.endpoints`
and emit structured route facts only when all matching endpoints agree on `(template, captures)`
(preventing cross-state parameter-name aliasing when two states share a route shape).
Emits `resource_id(<value>)` only when the `"id"` capture appears uniquely. -/
def apiRouteFacts {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (req : HttpRequest HttpBody) : List DatalogFact :=
  let matches_ := api.endpoints.filterMap fun ep ↦
    if ep.method == req.method then
      (extractEndpointCaptures ep.parts req.path).map fun caps ↦
        (formatPathTemplate (RequestSpec.pathPattern ep.parts), caps)
    else
      none
  match matches_ with
  | [] => []
  | first :: rest =>
    if !rest.all (· == first) then
      []
    else
      let (tmpl, captures) := first
      let tmplFact : DatalogFact := { predicate := "route_template", args := [.str tmpl] }
      let paramFacts := captures.map fun (n, v) ↦
        { predicate := "route_param", args := [.str n, .str v] }
      let idVals := captures.filterMap fun (n, v) ↦ if n == "id" then some v else none
      let resFacts :=
        match idVals with
        | [v] => [{ predicate := "resource_id", args := [.str v] }]
        | _ => []
      tmplFact :: paramFacts ++ resFacts

end PolyFunServer.Biscuit
