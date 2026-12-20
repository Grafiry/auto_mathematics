#!/bin/sh
set -eu
cd "$(dirname "$0")"
CXX="${CXX:-clang++}"
target="${1:-bridge}"
scale="${P2_SCALE:-128}"
"$CXX" -std=c++17 -O3 -fno-fast-math -ffp-contract=off -frounding-math -DP2_SCALE="$scale" "$target.cpp" -o "$target" $(pkg-config --cflags --libs mpfr gmp)
