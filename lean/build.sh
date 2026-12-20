#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if command -v lake >/dev/null 2>&1; then
  lake build
else
  nix shell nixpkgs#lean4 -c lake build
fi
