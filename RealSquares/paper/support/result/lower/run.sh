#!/bin/sh
set -eu
cd "$(dirname "$0")"
"${CXX:-clang++}" -O3 -std=c++17 direct.cpp -o direct
./direct > direct.log
cat direct.log
P2_SCALE=128 sh ../certificate/build.sh ../lower/check
./check > log-range.log
tail -1 log-range.log
python3 verify.py
