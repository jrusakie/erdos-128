# Search for the certificates

These programs found the certificates in [`lean/Erdos128/Vega/Data`](../../lean/Erdos128/Vega/Data). The proof does not depend on them, because Lean checks the certificates.

```sh
pip install -r requirements.txt
./all14.sh 11        # number of processes; about 45 minutes on a 15-core machine
```

The Lean files are written to `lean/`. The search uses floating point and runs in parallel, so another run can give other certificates.

| File | Purpose |
|---|---|
| `cx13.py` | Exact integer model of the finite system (`P2` in [`Defs.lean`](../../lean/Erdos128/Vega/Defs.lean)) |
| `bb14.py`, `run14.py` | Branch and bound, and its parallel driver |
| `pm.py`, `halves.cpp` | Search for good halves |
| `export14.py`, `gen14.py` | Exact check of the certificates in Python integers, and output of the Lean files |
| `stat14.py`, `mktable.py` | Statistics and the table of the paper |
| `nr.py`, `slp14.py` | Numerical experiments without (`python3 nr.py 0 SEED`) and with (`python3 nr.py 1 SEED`) the rotation inequality, after `all14.sh` has compiled `halves.cpp`; `nr.py` uses `slp14.py` |
