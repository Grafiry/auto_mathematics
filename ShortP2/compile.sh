#!/bin/sh
set -eu
"${CXX:-c++}" -std=c++17 -O2 -frounding-math -ffp-contract=off -fno-fast-math cert.cpp -o cert
./cert
