#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
STRICT=0
for arg in "$@"; do
  case "$arg" in
    --strict) STRICT=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

# Ensure elan/lean binaries are discoverable when invoked from non-login shells.
if ! command -v lake >/dev/null 2>&1 && [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

# Ensure a C compiler (`cc`) is on PATH for native builds (e.g., `polyfun-server-sqlite`).
if ! command -v cc >/dev/null 2>&1; then
  if [[ -n "${LEAN_CC:-}" && -x "${LEAN_CC}" ]]; then
    export PATH="$PATH:$(dirname "$LEAN_CC")"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_PREFIX="$(cd "$REPO_ROOT/examples/password-manager" && lean --print-prefix 2>/dev/null || true)"
    if [[ -n "$LEAN_PREFIX" && -x "$LEAN_PREFIX/bin/cc" ]]; then
      export PATH="$PATH:$LEAN_PREFIX/bin"
    fi
  fi
fi

ORIG_LIBRARY_PATH="${LIBRARY_PATH-}"
ORIG_LIBRARY_PATH_SET="${LIBRARY_PATH+1}"
# When using Lean's bundled clang outside Nix, stage only static `libsodium.a` on LIBRARY_PATH
# so `-lsodium` (inherited from upstream native packages) avoids system `libsodium.so` glibc skew.
if [[ -z "${IN_NIX_SHELL:-}" ]] && command -v pkg-config >/dev/null 2>&1 &&
    pkg-config --exists libsodium; then
  LEAN_PREFIX="$(cd "$REPO_ROOT/examples/password-manager" && lean --print-prefix 2>/dev/null || true)"
  if [[ -z "${LEAN_CC:-}" || ( -n "$LEAN_PREFIX" && "$LEAN_CC" == "$LEAN_PREFIX/"* ) ]]; then
    SODIUM_LIBDIR="$(pkg-config --variable=libdir libsodium 2>/dev/null || true)"
    if [[ "$SODIUM_LIBDIR" == /* && -f "$SODIUM_LIBDIR/libsodium.a" ]]; then
      SODIUM_LINK_DIR="$(mktemp -d)"
      trap 'rm -rf "$SODIUM_LINK_DIR"' EXIT
      ln -s "$SODIUM_LIBDIR/libsodium.a" "$SODIUM_LINK_DIR/libsodium.a"
      export LIBRARY_PATH="${SODIUM_LINK_DIR}${LIBRARY_PATH:+:$LIBRARY_PATH}"
    fi
  fi
fi

echo "==> Checking lean-toolchain lockstep"
ROOT_TC="$(cat "$REPO_ROOT/lean-toolchain")"
tc_fail=0
for tc_dir in "$REPO_ROOT/packages"/* "$REPO_ROOT/examples/password-manager" \
  "$REPO_ROOT/examples/biscuit-docs"; do
  [[ -d "$tc_dir" ]] || continue
  tc_file="$tc_dir/lean-toolchain"
  if [[ ! -f "$tc_file" ]]; then
    echo "ERROR: missing lean-toolchain in $tc_dir" >&2
    tc_fail=1
  elif [[ "$(cat "$tc_file")" != "$ROOT_TC" ]]; then
    echo "ERROR: toolchain mismatch in $tc_file: $(cat "$tc_file") != $ROOT_TC" >&2
    tc_fail=1
  fi
done
if [[ "$tc_fail" -ne 0 ]]; then
  exit 1
fi

echo "==> Checking proof hygiene (no sorry / admit / omit / native_decide)"
hygiene_rc=0
grep -rnE --include='*.lean' --exclude-dir=.lake \
  '(^|[^[:alnum:]_])(sorry|admit|omit|native_decide)([^[:alnum:]_]|$)' \
  "$REPO_ROOT/packages" "$REPO_ROOT/examples" || hygiene_rc=$?
if [[ "$hygiene_rc" -eq 0 ]]; then
  echo "ERROR: disallowed proof placeholder or tactic found above." >&2
  exit 1
elif [[ "$hygiene_rc" -ne 1 ]]; then
  echo "ERROR: proof hygiene check failed (grep exit $hygiene_rc)." >&2
  exit "$hygiene_rc"
fi

pure_pkgs=(
  polyfun-server-core
  polyfun-server-seal
  polyfun-server-api
  polyfun-server-http
  polyfun-server-auth
  polyfun-server-throttle
)
if [[ -d "$REPO_ROOT/packages/polyfun-server-schema" ]]; then
  pure_pkgs=(polyfun-server-schema "${pure_pkgs[@]}")
fi

echo "==> Checking pure-Lean boundary (no unsafe / implemented_by / extern / axiom)"
pure_dirs=()
for pkg in "${pure_pkgs[@]}"; do
  pure_dirs+=("$REPO_ROOT/packages/$pkg")
done
pure_rc=0
grep -rnE --include='*.lean' --exclude-dir=.lake \
  '(^|[^[:alnum:]_])(unsafe|implemented_by|extern|axiom)([^[:alnum:]_]|$)' \
  "${pure_dirs[@]}" || pure_rc=$?
if [[ "$pure_rc" -eq 0 ]]; then
  echo "ERROR: impure construct found in a pure-Lean package above." >&2
  exit 1
elif [[ "$pure_rc" -ne 1 ]]; then
  echo "ERROR: pure-Lean boundary check failed (grep exit $pure_rc)." >&2
  exit "$pure_rc"
fi

check_axioms() {
  local pkg_dir="$1"
  local pkg_name="$2"
  shift 2
  local roots=("$@")
  echo "==> Checking kernel axioms for $pkg_name"
  local tmp_base tmp_file
  tmp_base="$(mktemp)"
  tmp_file="${tmp_base}.lean"
  mv "$tmp_base" "$tmp_file"
  trap 'rm -f "$tmp_file"' RETURN
  {
    for mod in "${roots[@]}"; do
      echo "import $mod"
    done
    cat <<'LEAN_EOF'
import Lean.Util.CollectAxioms
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut bad : Array (Name × List Name) := #[]
  let mut checked : Nat := 0
  for (modIdx, modData) in env.header.moduleData.mapIdx (·, ·) do
    let modName := env.header.moduleNames[modIdx]!
    if modName.toString.startsWith "PolyFunServer." then
      for ci in modData.constants do
        match ci with
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
          let axs ← Lean.collectAxioms ci.name
          let extra := axs.toList.filter fun a => !allowed.contains a
          checked := checked + 1
          if !extra.isEmpty then
            bad := bad.push (ci.name, extra)
        | _ => pure ()
  if !bad.isEmpty then
    for (nm, extra) in bad.extract 0 20 do
      IO.eprintln s!"DISALLOWED AXIOMS in {nm}: {extra}"
    throwError s!"found {bad.size} declaration(s) with disallowed axioms"
  IO.println s!"Axiom check passed ({checked} declarations verified)."
LEAN_EOF
  } > "$tmp_file"
  (cd "$pkg_dir" && lake env lean "$tmp_file")
}

run_pkg() {
  local pkg_dir="$1"
  local label="$2"
  echo "==> Building, testing, and linting $label"
  (
    cd "$pkg_dir"
    lake build
    lake test
    lake lint
  )
}

for pkg in "${pure_pkgs[@]}"; do
  run_pkg "$REPO_ROOT/packages/$pkg" "$pkg"
done

declare -A root_map=(
  [polyfun-server-schema]="PolyFunServer.Schema"
  [polyfun-server-core]="PolyFunServer.Core"
  [polyfun-server-seal]="PolyFunServer.Seal"
  [polyfun-server-api]="PolyFunServer.Api PolyFunServer.Api.Introspect"
  [polyfun-server-http]="PolyFunServer.Http PolyFunServer.Http.OpenApi"
  [polyfun-server-auth]="PolyFunServer.Auth PolyFunServer.Auth.Http"
  [polyfun-server-throttle]="PolyFunServer.Throttle PolyFunServer.Throttle.Http"
)
for pkg in "${pure_pkgs[@]}"; do
  # shellcheck disable=SC2086
  check_axioms "$REPO_ROOT/packages/$pkg" "$pkg" ${root_map[$pkg]}
done

if ! command -v cc >/dev/null 2>&1; then
  if [[ "$STRICT" -eq 1 ]]; then
    echo "ERROR: --strict set and 'cc' not found on PATH." >&2
    exit 1
  fi
  echo "WARNING: 'cc' not found on PATH; native builds may fail." >&2
fi

run_native_pkg() {
  local pkg_dir="$1"
  local label="$2"
  local pc_libs="$3"
  # shellcheck disable=SC2086
  if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists $pc_libs; then
    run_pkg "$pkg_dir" "$label"
  elif [[ -n "${IN_NIX_SHELL:-}" ]]; then
    echo "ERROR: $label requires $pc_libs inside nix shell." >&2
    exit 1
  elif command -v nix >/dev/null 2>&1; then
    echo "==> Building, testing, and linting $label (via nix develop)"
    (
      if [[ -n "$ORIG_LIBRARY_PATH_SET" ]]; then
        export LIBRARY_PATH="$ORIG_LIBRARY_PATH"
      else
        unset LIBRARY_PATH
      fi
      nix --extra-experimental-features 'nix-command flakes' develop "$REPO_ROOT" --command \
        bash -c 'cd "$1" && lake build && lake test && lake lint' _ "$pkg_dir"
    )
  elif [[ "$STRICT" -eq 1 ]]; then
    echo "ERROR: --strict set and $label requires missing native libraries ($pc_libs)." >&2
    exit 1
  else
    echo "WARNING: skipping $label (neither $pc_libs nor nix found)." >&2
  fi
}

run_native_pkg "$REPO_ROOT/packages/polyfun-server-crypto" \
  "polyfun-server-crypto" "libsodium"
run_native_pkg "$REPO_ROOT/packages/polyfun-server-tls" \
  "polyfun-server-tls" "libssl libcrypto"
run_native_pkg "$REPO_ROOT/packages/polyfun-server-biscuit" \
  "polyfun-server-biscuit" "libsodium libcrypto"

run_pkg "$REPO_ROOT/packages/polyfun-server-sqlite" "polyfun-server-sqlite"
run_native_pkg "$REPO_ROOT/examples/password-manager" \
  "examples/password-manager" "libsodium"
run_native_pkg "$REPO_ROOT/examples/biscuit-docs" "examples/biscuit-docs" "libsodium libcrypto"

echo "==> All checks passed."
