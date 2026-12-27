import Lake
open Lake DSL

package «polyfun-server-tls» where
  packagesDir := "../../.lake/packages"
  buildDir := "../../.lake/build"
  moreLinkArgs := #["-lssl", "-lcrypto"]
  testDriver := "tls_test"
  lintDriver := "batteries/runLinter"
  lintDriverArgs := #["PolyFunServer.Tls"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩,
    ⟨`weak.linter.style.longFile, 1500⟩
  ]

require «polyfun-server-core» from "../polyfun-server-core"
require «polyfun-server-api» from "../polyfun-server-api"
require «polyfun-server-http» from "../polyfun-server-http"

target polyfun_tls_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "polyfun_tls.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "polyfun_tls.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-Wall", "-Wextra"]
  buildO oFile srcJob weakArgs traceArgs "cc"

extern_lib libpolyfun_tls pkg := do
  let ffiO ← polyfun_tls_ffi.o.fetch
  let name := nameToStaticLib "polyfun_tls"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

@[default_target]
lean_lib «PolyFunServer.Tls» where
  roots := #[`PolyFunServer.Tls]
  globs := #[.one `PolyFunServer.Tls, .submodules `PolyFunServer.Tls]

lean_exe «tls_test» where
  root := `PolyFunServer.TlsTest.Main
