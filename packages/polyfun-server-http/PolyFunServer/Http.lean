module

public import PolyFunServer.Http.Config
public import PolyFunServer.Http.Clock
public import PolyFunServer.Http.Codec
public import PolyFunServer.Http.Middleware
public import PolyFunServer.Http.Observability
public import PolyFunServer.Http.Server
public import PolyFunServer.Http.Stream
public import PolyFunServer.Http.Client
public import PolyFunServer.Http.Pool

/-!
# `PolyFunServer.Http`

HTTP/1.1 I/O runtime, wall clocks, wire translation codecs, TCP client, and keep-alive
connection pool (`HttpPool`) bridging `PolyFunServer.Api` onto Lean's `Std.Http.Server`
and `Std.Async.TCP`.
-/
