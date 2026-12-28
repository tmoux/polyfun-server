{
  description = "Web and session-typed protocol library in Lean 4 built on polynomial functors";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      leanReleases = {
        "x86_64-linux" = {
          asset = "lean-4.37.0-linux.tar.zst";
          hash = "sha256-e4CN9gmFkafzzh1HPnptVQQ2g/yfs1JC23RM6HHyWkM=";
        };
        "aarch64-linux" = {
          asset = "lean-4.37.0-linux_aarch64.tar.zst";
          hash = "sha256-+gmaqlGAo/5e6XZerKsNuI9MfFELOf4B0DCVZD/vBIM=";
        };
        "aarch64-darwin" = {
          asset = "lean-4.37.0-darwin_aarch64.tar.zst";
          hash = "sha256-woc++fLDQyzleuM6Whd8xbs6Hn1WbBVLo69bhfDGhnY=";
        };
      };
      mkDevShell = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          rel = leanReleases.${system};
          isLinux = pkgs.stdenv.isLinux;
          lean4 = pkgs.stdenv.mkDerivation {
            pname = "lean4";
            version = "4.37.0";
            src = pkgs.fetchurl {
              url = "https://github.com/leanprover/lean4/releases/download/v4.37.0/${rel.asset}";
              inherit (rel) hash;
            };
            nativeBuildInputs = [ pkgs.zstd pkgs.makeWrapper ]
              ++ pkgs.lib.optionals isLinux [ pkgs.autoPatchelfHook ];
            buildInputs = pkgs.lib.optionals isLinux [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
            dontStrip = true;
            appendRunpaths = pkgs.lib.optionals isLinux [ "$ORIGIN/../lib/lean" ];
            installPhase = ''
              cp bin/leantar $TMPDIR/leantar.orig
              mkdir -p $out && cp -r ./* $out/
              wrapProgram $out/bin/lake \
                --set-default LEAN_CC "${pkgs.stdenv.cc}/bin/cc" \
                --suffix LIBRARY_PATH : "$out/lib"
              wrapProgram $out/bin/leanc \
                --set-default LEAN_CC "${pkgs.stdenv.cc}/bin/cc" \
                --add-flags "-L$out/lib"
            '';
            postPhases = [ "restoreLeantarPhase" ];
            restoreLeantarPhase = ''
              cp -f $TMPDIR/leantar.orig $out/bin/leantar
            '';
          };
        in pkgs.mkShell {
          packages = [ lean4 pkgs.pkg-config pkgs.libsodium pkgs.openssl ]
            ++ pkgs.lib.optionals isLinux [ pkgs.gcc ];
          shellHook = ''
            export LEAN_CC="${pkgs.stdenv.cc}/bin/cc"
          '';
        };
    in {
      devShells = nixpkgs.lib.genAttrs (builtins.attrNames leanReleases) (system: {
        default = mkDevShell system;
      });
    };
}
