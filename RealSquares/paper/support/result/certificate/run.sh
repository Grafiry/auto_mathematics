#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
sh build.sh rows
./rows > logs/rows.log
cat logs/rows.log
python3 exact_rows.py > logs/exact-rows.log
cat logs/exact-rows.log
P2_SCALE=128 sh build.sh bridge
./bridge 35 180 32 0 48 > logs/local-035-180.log
tail -1 logs/local-035-180.log
./bridge 180 200 16 0 48 > logs/local-180-200.log
tail -1 logs/local-180-200.log
P2_SCALE=64 sh build.sh bridge
./bridge 200 300 16 1 48 > logs/bulk-200-300.log
tail -1 logs/bulk-200-300.log
./bridge 300 450 24 1 96 > logs/bulk-300-450.log
tail -1 logs/bulk-300-450.log
./bridge 450 600 24 1 160 > logs/bulk-450-600.log
tail -1 logs/bulk-450-600.log
python3 verify.py
