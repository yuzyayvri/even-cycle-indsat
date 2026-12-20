#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
CXX="${CXX:-g++}"
CXXFLAGS="${CXXFLAGS:--O3 -std=c++20 -Wall -Wextra -Wpedantic}"
# shellcheck disable=SC2086
"$CXX" $CXXFLAGS verify_indsat.cpp -o verify_indsat
echo "Built $(pwd)/verify_indsat"
