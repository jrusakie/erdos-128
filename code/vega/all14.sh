#!/bin/bash
# Searches the certificates of the nine ranges of h (units 1/256) and writes the Lean files.   ./all14.sh [processes]
# About 45 minutes with 11 processes on a 15-core machine.  Needs requirements.txt and a C++ compiler.
cd "$(dirname "$0")"; export ROT=1; N=${1:-8}; mkdir -p logs cert
[ -f libhalves.dylib ] || c++ -O3 -std=c++17 -shared -fPIC halves.cpp -o libhalves.dylib || exit 1
for r in "0 64" "64 102" "102 128" "128 154" "154 179" "179 192" "192 205" "205 218" "218 256"; do set -- $r
 python3 run14.py $1 $2 7200 $N cert/r$1 > logs/$1.txt 2>&1; grep -h -E "DONE|STOP" logs/$1.txt
 python3 gen14.py lean 60 $1-$2 || exit 1; done
