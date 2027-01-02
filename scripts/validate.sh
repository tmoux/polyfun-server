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
if [[ -z "${IN_NIX_SHELL:-}" ]] && command -v nix >/dev/null 2>&1; then
  if ! (command -v pkg-config >/dev/null 2>&1 && pkg-config --exists libsodium libssl libcrypto); then
    echo "==> Entering nix develop shell for native dependencies"
    if [[ -n "$ORIG_LIBRARY_PATH_SET" ]]; then
      export LIBRARY_PATH="$ORIG_LIBRARY_PATH"
    else
      unset LIBRARY_PATH
    fi
    if [[ "$STRICT" -eq 1 ]]; then
      exec nix --extra-experimental-features 'nix-command flakes' develop "$REPO_ROOT" \
        --command bash "$0" --strict
    else
      exec nix --extra-experimental-features 'nix-command flakes' develop "$REPO_ROOT" \
        --command bash "$0"
    fi
  fi
fi
# When using Lean's bundled clang outside Nix, stage static native archives on LIBRARY_PATH
# so linker flags avoid system shared-library glibc skew.
if [[ -z "${IN_NIX_SHELL:-}" ]] && command -v pkg-config >/dev/null 2>&1; then
  LEAN_PREFIX="$(cd "$REPO_ROOT/examples/password-manager" && lean --print-prefix 2>/dev/null || true)"
  if [[ -z "${LEAN_CC:-}" || ( -n "$LEAN_PREFIX" && "$LEAN_CC" == "$LEAN_PREFIX/"* ) ]]; then
    NATIVE_LINK_DIR="$(mktemp -d)"
    trap 'rm -rf "$NATIVE_LINK_DIR"' EXIT
    staged_any=0
    for spec in "libsodium:libsodium.a" "libcrypto:libcrypto.a" "libssl:libssl.a"; do
      pc_name="${spec%%:*}"
      archive="${spec#*:}"
      if pkg-config --exists "$pc_name"; then
        libdir="$(pkg-config --variable=libdir "$pc_name" 2>/dev/null || true)"
        if [[ "$libdir" == /* && -f "$libdir/$archive" ]]; then
          ln -s "$libdir/$archive" "$NATIVE_LINK_DIR/$archive"
          staged_any=1
        fi
      fi
    done
    if [[ "$staged_any" -eq 1 ]]; then
      export LIBRARY_PATH="${NATIVE_LINK_DIR}${LIBRARY_PATH:+:$LIBRARY_PATH}"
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

echo "==> Checking lake-manifest.json lockstep, hygiene, limits, and legacy symbols"
python3 - "$REPO_ROOT" <<'PY'
import json, pathlib, re, sys

root = pathlib.Path(sys.argv[1])
errors = []

manifests = sorted(
    list((root / "packages").glob("*/lake-manifest.json"))
    + list((root / "examples").glob("*/lake-manifest.json"))
)
if len(manifests) != 13:
    errors.append(f"expected 13 lake-manifest.json files, found {len(manifests)}")
revs = {}
for mf in manifests:
    data = json.loads(mf.read_text())
    for pkg in data.get("packages", []):
        if pkg.get("type") == "git" and "rev" in pkg:
            name = pkg["name"]
            revs.setdefault(name, set()).add(pkg["rev"])
for name, rset in sorted(revs.items()):
    if len(rset) > 1:
        errors.append(f"manifest rev mismatch for {name}: {sorted(rset)}")

for rel in [
    "examples/password-manager/PasswordManager/Client.lean",
    "examples/biscuit-docs/BiscuitDocs/Client.lean",
    "packages/polyfun-server-core/PolyFunServer/Core/TokenUsage.lean",
    "packages/polyfun-server-schema/PolyFunServer/Schema/UrlCodec.lean",
    "packages/polyfun-server-api/PolyFunServer/Api/Syntax.lean",
    "packages/polyfun-server-api/PolyFunServer/Api/Middleware.lean",
    "packages/polyfun-server-http/PolyFunServer/Http/Codec.lean",
    "packages/polyfun-server-biscuit/PolyFunServer/Biscuit/Sealer.lean",
]:
    if (root / rel).exists():
        errors.append(f"deleted legacy file still exists: {rel}")

def strip_lean_comments_and_strings(text):
    out = []
    i, n = 0, len(text)
    block_depth = 0
    in_str = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1; out.append("  "); i += 2
            elif c == "-" and nxt == "/":
                block_depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  "); i += 2
            elif c == '"':
                in_str = False; out.append(" "); i += 1
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        else:
            if c == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" "); i += 1
            elif c == "/" and nxt == "-":
                block_depth = 1; out.append("  "); i += 2
            elif c == "'" and i + 2 < n:
                if text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                    out.append("    "); i += 4
                elif text[i + 1] != "\\" and text[i + 1] != "\n" and text[i + 2] == "'":
                    out.append("   "); i += 3
                else:
                    out.append(c); i += 1
            elif c == '"':
                in_str = True; out.append(" "); i += 1
            else:
                out.append(c); i += 1
    return "".join(out)

banned_re = re.compile(
    r"(?<![A-Za-z0-9_])(sorry|admit|omit|native_decide|panic!|IO\.sleep)(?![A-Za-z0-9_])"
    r"|#guard\b|linter\.hashCommand|\.get!|\.set!"
)
change_re = re.compile(
    r"(?:^|[;|·]|:=|=>|<;>|\b(?:by|then|else))\s*change\s+(?!=>)"
)
legacy_re = re.compile(
    r"\b(StatusSpec|PartDoc|PathTrie|TreeIn|freezeAux|StateGuards|toJsonManifest"
    r"|toHashMap|ofHashMap|decodeKid|callFlatCore|vaultSealer(?:_lawful)?"
    r"|ofTextBounded|keyedTokenBounded|activeUserPreview"
    r"|VaultLifecycleRoutes|DocsVerifierRoutes|VerifierPublicRoutes"
    r"|WithSetCookie|withSetCookie|FromCookie|LawfulFromCookie"
    r"|Api\.Cookie|CookieName|ValidCookieName|lookupCookie|parseCookieHeader"
    r"|putCookie|getCookie\?|ReqSlot\.cookie|ParamLoc\.cookie"
    r"|TransitionSpec|TokenUsage|ClientFamily|ClientIndexed|runSessionVal|runSessionIndexed"
    r"|WithCtx|HasAtom|LawfulHasAtom|HasSchema|LawfulHasSchema|JsonMap|JsonValRaw|RecSchema"
    r"|JsonEncodingOptions|VerifiedServiceGroup|VerifiedApiGroup|VerifiedRoutes"
    r"|HasStatelessRoutes|ServerT|HandlerT|ClientT|HandlerAlt|invokeGuard|CtxPass"
    r"|RoutePart|ReqSlot|SlotKind|FromSlot|FromBody|HttpResponseCodec|StatusTag|RefineTarget"
    r"|StatelessClientError|StatelessClient|FromWireError|LogEff|MetricsEff|AdmissionEff"
    r"|StatelessF|BiscuitStatelessF|TokenStore|SessionStore|VerifierAuthInfra|ServerInner"
    r"|VerifierServerInner|RevocationCheckE|GenericKeyRing|TokenWireCodec"
    r"|ServiceRuntimeConfig|SessionClientError|HasRateMatcher|verifyBiscuitToVerified"
    r"|biscuitVerifyEffectHandler|sodiumMacBackend|sodiumHmacSealer|sodiumKeyRingSealer"
    r"|consumeOnOkWith|spawnOnOkWith"
    r"|WFFor|RecursiveSchema\.WF|ofRecPrism|JsonVal|encodeTaggedWith|decodeTaggedWith"
    r"|encodeRecordMapWith|decodeRecordMapWith|WithStatus|EmptyRoutes|pubServer|sessServer"
    r"|toVerifiedService|bearerClient_apply_bearerServer_apply|cookieClient_apply_cookieServer_ok"
    r"|runTrace_admittedCost_le|runTrace_keyMonotone_admittedCost_le"
    r"|runTrace_monotone_admittedCost_le"
    r"|Api\.Syntax|Api\.Middleware|Core\.TokenUsage|Schema\.UrlCodec"
    r"|Biscuit\.Sealer)\b"
    r"|(?<!Auth\.)\bHttp\.Codec\b|consumeOnOk\?|spawnOnOk\?|deriving[^\n]*\bHttpError\b"
)
decl_start_re = re.compile(
    r"^(?:  )?(?:/--[^\n]*-/\s*)?(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|meta|unsafe|public)\s+)*"
    r"(?:def|abbrev|theorem|lemma|instance|structure|inductive|class|macro_rules|elab)\b"
)
boundary_re = re.compile(
    r"^(?:  )?(?:/--[^\n]*-/\s*)?(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|meta|unsafe|public)\s+)*"
    r"(?:def|abbrev|theorem|lemma|instance|structure|inductive|class|macro_rules|elab"
    r"|example|mutual|end|section|namespace|variable|open|import|attribute|syntax|scoped|notation|infix|prefix)\b"
    r"|^  /--|^/-!|^/--|^#eval|^#check"
)

def check_decl_lengths(rel, lines):
    starts = [i for i, l in enumerate(lines) if decl_start_re.match(l)]
    for idx, s in enumerate(starts):
        end = len(lines)
        for j in range(s + 1, len(lines)):
            if boundary_re.match(lines[j]):
                end = j
                break
        while end > s + 1 and (not lines[end - 1].strip() or lines[end - 1].lstrip().startswith("--")):
            end -= 1
        span = end - s
        if span > 50:
            errors.append(f"decl > 50 lines ({span}L): {rel}:{s + 1}: {lines[s].strip()[:70]}")

leak_re = re.compile(
    r"\b(servant|wai|warp|axum|actix|rocket|fastapi|express|wave[-_ ]?[0-9]|phase[-_ ]?[0-9])\b",
    re.IGNORECASE,
)
lean_files = sorted(
    p for base in (root / "packages", root / "examples")
    for p in base.rglob("*.lean")
    if ".lake" not in p.parts
)
for p in lean_files:
    rel = p.relative_to(root).as_posix()
    raw = p.read_text()
    stripped = strip_lean_comments_and_strings(raw)
    for ln, (raw_l, st_l) in enumerate(zip(raw.splitlines(), stripped.splitlines()), 1):
        if m := banned_re.search(st_l):
            errors.append(f"banned token '{m.group(0)}': {rel}:{ln}: {raw_l.strip()}")
        if change_re.search(st_l):
            errors.append(f"banned tactic 'change': {rel}:{ln}: {raw_l.strip()}")
        if m := legacy_re.search(raw_l):
            errors.append(f"legacy symbol '{m.group(0)}': {rel}:{ln}: {raw_l.strip()}")
        if m := leak_re.search(raw_l):
            errors.append(f"leaked term '{m.group(0)}': {rel}:{ln}: {raw_l.strip()}")
    if p.name != "lakefile.lean":
        raw_lines = raw.splitlines()
        for ln, l in enumerate(raw_lines, 1):
            if len(l) > 100:
                errors.append(f"line > 100 chars ({len(l)}): {rel}:{ln}: {l}")
        check_decl_lengths(rel, raw_lines)

md_legacy_re = re.compile(legacy_re.pattern + r"|\bClient\.lean\b")
md_files = sorted(
    ([root / "README.md"] if (root / "README.md").exists() else [])
    + list((root / "packages").glob("*/README.md"))
    + list((root / "examples").glob("*/README.md"))
)
for p in md_files:
    rel = p.relative_to(root).as_posix()
    for ln, raw_l in enumerate(p.read_text().splitlines(), 1):
        if m := md_legacy_re.search(raw_l):
            errors.append(f"legacy symbol '{m.group(0)}': {rel}:{ln}: {raw_l.strip()}")
        if m := leak_re.search(raw_l):
            errors.append(f"leaked term '{m.group(0)}': {rel}:{ln}: {raw_l.strip()}")

if errors:
    for e in errors[:50]:
        print(f"ERROR: {e}", file=sys.stderr)
    if len(errors) > 50:
        print(f"... and {len(errors) - 50} more error(s).", file=sys.stderr)
    sys.exit(1)
print(
    f"Hygiene OK ({len(manifests)} manifests, {len(lean_files)} Lean files, "
    f"{len(md_files)} README files)."
)
PY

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
check_axioms "$REPO_ROOT/packages/polyfun-server-sqlite" "polyfun-server-sqlite" \
  PolyFunServer.Sqlite PolyFunServer.Sqlite.Auth
run_native_pkg "$REPO_ROOT/examples/password-manager" \
  "examples/password-manager" "libsodium"
run_native_pkg "$REPO_ROOT/examples/biscuit-docs" "examples/biscuit-docs" "libsodium libcrypto"

echo "==> All checks passed."
