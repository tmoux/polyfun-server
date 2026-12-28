import Lake
open Lake DSL

package «polyfun-server-crypto» where
  packagesDir := "../../.lake/packages"
  buildDir := "../../.lake/build"
  moreLinkArgs := #["-lsodium"]
  testDriver := "crypto_test"
  lintDriver := "batteries/runLinter"
  lintDriverArgs := #["PolyFunServer.Crypto"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩,
    ⟨`weak.linter.style.longFile, 1500⟩
  ]

require «polyfun-server-core» from "../polyfun-server-core"
require «polyfun-server-seal» from "../polyfun-server-seal"

target polyfun_crypto_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "polyfun_crypto.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "polyfun_crypto.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-Wall", "-Wextra"]
  buildO oFile srcJob weakArgs traceArgs "cc"

extern_lib libpolyfun_crypto pkg := do
  let ffiO ← polyfun_crypto_ffi.o.fetch
  let name := nameToStaticLib "polyfun_crypto"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

@[default_target]
lean_lib «PolyFunServer.Crypto» where
  roots := #[`PolyFunServer.Crypto]
  globs := #[.one `PolyFunServer.Crypto, .submodules `PolyFunServer.Crypto]

lean_exe «crypto_test» where
  root := `PolyFunServer.CryptoTest.Main
