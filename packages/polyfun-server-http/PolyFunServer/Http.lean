module

public import PolyFunServer.Http.Config
public import PolyFunServer.Http.Clock
public import PolyFunServer.Http.Codec
public import PolyFunServer.Http.Server
public import PolyFunServer.Http.Client

/-!
# `PolyFunServer.Http`

HTTP/1.1 I/O runtime, wall clocks, wire translation codecs, and TCP client bridging
`PolyFunServer.Api` onto Lean's `Std.Http.Server` and `Std.Async.TCP`.
-/
