#!/bin/sh
set -eu
cd "$(dirname "$0")"
for unit in "$@"; do
  "${CXX:-clang++}" -std=c++17 -O3 -ffp-contract=off -fno-fast-math -frounding-math "$unit.cpp" -o "$unit" $(pkg-config --libs --cflags mpfr gmp)
done
