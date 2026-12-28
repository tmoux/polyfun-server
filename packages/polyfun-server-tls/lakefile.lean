import Lake
open Lake DSL

private def pkgConfigFlags (flag : String) (pkgs : Array String) (fallback : Array String) :
    IO (Array String) := do
  try
    let out ← IO.Process.output { cmd := "pkg-config", args := #[flag] ++ pkgs }
    if out.exitCode != 0 then
      return fallback
    let base := out.stdout.trimAscii.toString.splitOn " " |>.filter (!·.isEmpty) |>.toArray
    if flag != "--libs" then
      return base
    pure (base.filter fun tok =>
      tok != "-L/usr/lib" && tok != "-L/usr/lib/x86_64-linux-gnu")
  catch _ =>
    pure fallback

package «polyfun-server-tls» where
  packagesDir := "../../.lake/packages"
  buildDir := "../../.lake/build"
  moreLinkArgs := run_io pkgConfigFlags "--libs" #["libssl", "libcrypto"] #["-lssl", "-lcrypto"]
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

require «polyfun-server-schema» from "../polyfun-server-schema"
require «polyfun-server-core» from "../polyfun-server-core"
require «polyfun-server-api» from "../polyfun-server-api"
require «polyfun-server-http» from "../polyfun-server-http"
require LSpec from git
  "https://github.com/argumentcomputer/LSpec" @ "5a5b03a3918164b14ecb7c172c8109e4a73500ac"

target polyfun_tls_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "polyfun_tls.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "polyfun_tls.c"
  let cflags ← pkgConfigFlags "--cflags" #["libssl", "libcrypto"] #[]
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ cflags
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
