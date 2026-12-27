#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

# Ensure a C compiler (`cc`) is on PATH for native builds (e.g., bundled SQLite in `examples/`).
if ! command -v cc >/dev/null 2>&1; then
  if [[ -n "${LEAN_CC:-}" && -x "${LEAN_CC}" ]]; then
    export PATH="$PATH:$(dirname "$LEAN_CC")"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_PREFIX="$(cd "$REPO_ROOT/examples" && lean --print-prefix 2>/dev/null || true)"
    if [[ -n "$LEAN_PREFIX" && -x "$LEAN_PREFIX/bin/cc" ]]; then
      export PATH="$PATH:$LEAN_PREFIX/bin"
    fi
  fi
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

for pkg in \
  polyfun-server-core \
  polyfun-server-seal \
  polyfun-server-api \
  polyfun-server-http \
  polyfun-server-auth \
  polyfun-server-throttle; do
  echo "==> Building, testing, and linting $pkg"
  (
    cd "$REPO_ROOT/packages/$pkg"
    lake build
    lake test
    lake lint
  )
done

if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists libsodium libcrypto; then
  echo "==> Building, testing, and linting polyfun-server-biscuit"
  (
    cd "$REPO_ROOT/packages/polyfun-server-biscuit"
    lake build
    lake test
    lake lint
  )
elif command -v nix >/dev/null 2>&1; then
  echo "==> Building, testing, and linting polyfun-server-biscuit (via nix develop)"
  nix develop "$REPO_ROOT" --command bash -c \
    'cd "$1/packages/polyfun-server-biscuit" && lake build && lake test && lake lint' _ "$REPO_ROOT"
else
  echo "WARNING: skipping polyfun-server-biscuit (neither libsodium/libcrypto nor nix found)." >&2
fi

if ! command -v cc >/dev/null 2>&1; then
  echo "WARNING: 'cc' not found on PATH; native SQLite build in examples/ may fail." >&2
fi

echo "==> Building, testing, and linting examples (polyfun-server-examples)"
(
  cd "$REPO_ROOT/examples"
  lake build
  lake test
  lake lint
)

echo "==> All checks passed."
