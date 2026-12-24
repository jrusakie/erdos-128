# Search for the certificates

These programs found the certificates in [`lean/Erdos128/Vega/Data`](../../lean/Erdos128/Vega/Data). The proof does not depend on them, because Lean checks the certificates.

```sh
pip install -r requirements.txt      # Python 3.12
./all.sh 10                          # number of processes; needs a C++ compiler; about 50 minutes on a 15-core laptop
./all.sh 10 0-64 218-256             # only some ranges of the mass h of the border, in units of 1/256
```

The Lean files are written to `code/vega/lean/`. To check them, replace the files `R*.lean` of these ranges in `lean/Erdos128/Vega/Data` and run `lake build`.
The search uses floating point and runs in parallel, so another run can give another certificate. In our repetitions on the same machine the trees and the sizes of the files were the same, and
only the order of the halves in some subtrees, and with it their numbers in the leaves, was different.

| File | Purpose |
|---|---|
| `model.py` | Exact integer model of the finite system (`P2` in [`Defs.lean`](../../lean/Erdos128/Vega/Defs.lean)) |
| `search.py`, `run.py` | First step: branch and bound, and its parallel driver |
| `halves.py`, `halves.cpp` | Search for good halves |
| `trees.py` | Reads the trees written by `run.py` |
| `compress.py` | Second step: rounds the halves to few bits, solves the leaves again as semidefinite programs, and repeats the calculation of the Lean checker in Python integers |
| `encode.py` | Runs `compress.py` on all subtrees and writes the codes for the checker [`Check.lean`](../../lean/Erdos128/Vega/Check.lean) |
| `repair.py` | Searches again, with more slack, at the leaves which could not be rounded |
| `write_lean.py` | Output of the Lean files |
| `table.py` | The table of the paper |
| `numerics.py` | The numerical observations at the end of Section 5 of the paper, with (`python3 numerics.py 1 SEED`) and without (`python3 numerics.py 0 SEED`) the rotation inequality, after `all.sh` has compiled `halves.cpp` |
