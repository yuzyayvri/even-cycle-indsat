#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
OUT=".lake/build"
mkdir -p "$OUT"

LEAN_CMD="lean"
if ! command -v lean >/dev/null 2>&1; then
  LEAN_CMD="nix shell nixpkgs#lean4 -c lean"
fi

# Compile modules in dependency order
MODULES=(
  "Basic"
  "Gm"
  "GmLemmas"
  "GmCounting"
  "GmFree"
  "GmCerts"
  "PathKit"
  "GmAddSat"
  "GmSmallRing"
  "MainTheorem"
)

for mod in "${MODULES[@]}"; do
  echo "[lean] Compiling ${mod}.lean ..."
  if [[ "$LEAN_CMD" == "lean" ]]; then
    LEAN_PATH="$OUT" lean -o "${OUT}/${mod}.olean" "${mod}.lean"
  else
    LEAN_PATH="$OUT" nix shell nixpkgs#lean4 -c lean -o "${OUT}/${mod}.olean" "${mod}.lean"
  fi
done

echo "[lean] All modules compiled cleanly."
