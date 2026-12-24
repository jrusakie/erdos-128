#!/bin/bash
# Searches and compresses the certificates of the ranges of h (units 1/256) and writes the Lean files to lean/.
#   ./all.sh [processes] [range ...]       default: 8 processes, all nine ranges
# Needs requirements.txt and a C++ compiler.
cd "$(dirname "$0")" || exit 1
N=${1:-8}; shift; [ $# -gt 0 ] || set -- 0-64 64-102 102-128 128-154 154-179 179-192 192-205 205-218 218-256
mkdir -p logs cert codes
[ -f libhalves.dylib ] || c++ -O3 -std=c++17 -shared -fPIC halves.cpp -o libhalves.dylib || exit 1
for r in "$@"; do a=${r%-*}; b=${r#*-}
  rm -rf "cert/$a" "cert/${a}_fix" "codes/c$(printf %03d "$a").pkl"   # results of an earlier run
  python3 run.py "$a" "$b" 7200 "$N" "cert/$a" > "logs/run_$a.txt" 2>&1; grep -h -E "DONE|STOP" "logs/run_$a.txt"
  for i in 1 2 3 4 5 6; do                                # leaves that cannot be rounded are solved again with more slack
    python3 encode.py "cert/$a" "$r" 120 codes "$N" > "logs/encode_$a.txt" 2>&1; tail -n 1 "logs/encode_$a.txt"
    ids=(); while IFS= read -r l; do ids+=("$l"); done < <(sed -n 's/^LEAF FAILS \(.*)\) [0-9]*$/\1/p' "logs/encode_$a.txt")
    [ ${#ids[@]} -eq 0 ] && break
    [ "$i" -eq 6 ] && { echo "$r: some leaves cannot be rounded"; exit 1; }
    MUB=$((13-i)) python3 repair.py "cert/$a" "$r" "cert/${a}_fix" "$N" "${ids[@]}" > "logs/repair_$a.txt" 2>&1
  done
  python3 write_lean.py codes lean 120 cert/ "$r" || exit 1
done
