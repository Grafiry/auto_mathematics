#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 inputs.py
${CXX:-c++} -std=c++17 -O3 -Wall -Wextra ray_fixed.cpp -o ray_fixed
${CXX:-c++} -std=c++17 -O3 -Wall -Wextra finite_fixed.cpp -o finite_fixed
./ray_fixed > logs/ray-fixed.txt
tail -2 logs/ray-fixed.txt
for row in '14 35 128 16 24' '35 180 128 32 48' '180 200 128 16 48' '200 300 64 16 48' '300 450 64 24 96' '450 600 64 24 160'; do
  set -- $row
  echo "Checking $1 to $2"
  ./finite_fixed "$@" > logs/slabs-$1-$2.txt
  tail -1 logs/slabs-$1-$2.txt
done
