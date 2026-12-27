#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

for pkg in \
  polyfun-server-core \
  polyfun-server-seal \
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

echo "==> All checks passed."
