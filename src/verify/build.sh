#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
env -u NIX_LDFLAGS -u NIX_CFLAGS_LINK -u NIX_CFLAGS_COMPILE \
    g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic verify_indsat.cpp -o verify_indsat
echo "Built $(pwd)/verify_indsat"
