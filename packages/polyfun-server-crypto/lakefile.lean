import Lake
open Lake DSL

private def pkgConfigFlags (flag : String) (pkgs : Array String) (fallback : Array String) :
    IO (Array String) := do
  let runPc (args : Array String) : IO (Option String) :=
    try
      let out ← IO.Process.output { cmd := "pkg-config", args }
      pure (if out.exitCode == 0 then some out.stdout.trimAscii.toString else none)
    catch _ =>
      pure none
  let pcArgs := if flag == "--libs" then #["--libs", "--static"] ++ pkgs else #[flag] ++ pkgs
  let some raw ← runPc pcArgs | return fallback
  let base := raw.splitOn " " |>.filter (!·.isEmpty) |>.toArray
  if flag != "--libs" then
    return base
  let mut libDirs : Array String := #[]
  for p in pkgs do
    if let some d ← runPc #["--variable=libdir", p] then
      if !d.isEmpty && !libDirs.contains d then
        libDirs := libDirs.push d
  let mut outFlags : Array String := #[]
  for tok in base do
    if tok.startsWith "-l" then
      let libName := (tok.drop 2).toString
      let mut resolved := tok
      for d in libDirs do
        let staticPath := System.FilePath.mk d / s!"lib{libName}.a"
        if ← staticPath.pathExists then
          resolved := staticPath.toString
          break
      outFlags := outFlags.push resolved
    else if !libDirs.any (fun d => tok == s!"-L{d}") then
      outFlags := outFlags.push tok
  pure outFlags

package «polyfun-server-crypto» where
  packagesDir := "../../.lake/packages"
  buildDir := "../../.lake/build"
  moreLinkArgs := run_io pkgConfigFlags "--libs" #["libsodium"] #["-lsodium"]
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

require «polyfun-server-schema» from "../polyfun-server-schema"
require «polyfun-server-seal» from "../polyfun-server-seal"
require LSpec from git
  "https://github.com/argumentcomputer/LSpec" @ "5a5b03a3918164b14ecb7c172c8109e4a73500ac"
require plausible from git
  "https://github.com/leanprover-community/plausible" @ "a8bf4891aaf66ddc65658bd750547a9bf92d24e9"

target polyfun_crypto_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "polyfun_crypto.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "polyfun_crypto.c"
  let cflags ← pkgConfigFlags "--cflags" #["libsodium"] #[]
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ cflags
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

lean_lib «PolyFunServer.CryptoTest» where
  globs := #[.submodules `PolyFunServer.CryptoTest]

lean_exe «crypto_test» where
  root := `PolyFunServer.CryptoTest.Main
