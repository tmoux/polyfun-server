#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

echo "==> Building, testing, and linting polyfun-server-core"
(
  cd "$REPO_ROOT/packages/polyfun-server-core"
  lake build
  lake test
  lake lint
)
echo "==> All checks passed."
