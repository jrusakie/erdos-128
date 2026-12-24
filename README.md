# Sparse halves in triangle-free graphs (Erdős Problem 128)

[Verification runs](https://github.com/jrusakie/erdos-128/actions/workflows/lean.yml) · [Paper-to-Lean tables](lean/CORRESPONDENCE.md) · [Original question](https://www.erdosproblems.com/128)

**Two partial results. The conjecture itself remains open.**

Erdős asked whether every triangle-free graph on $n$ vertices has a *sparse half*, that is, a set of $\lfloor n/2\rfloor$ vertices spanning at most $n^2/50$ edges. This repository contains two papers with complete Lean proofs.

| | Statement | Paper | Main theorem |
|---|---|---|---|
| **A** | Every graph with a homomorphism to a Vega graph has a sparse half. | [vega.pdf](vega.pdf), [source](paper/vega/main.tex) | [`vega_sparse_half`](lean/Erdos128/Vega/Main.lean) |
| **B** | Every triangle-free graph with an independent set of size at least $(2/5-10^{-23})n$ has a sparse half. | [window.pdf](window.pdf), [source](paper/main.tex) | [`sparse_half_of_indep`](lean/Erdos128/Window/Main.lean) |

## A. Graphs homomorphic to Vega graphs

The Vega graphs are an infinite family that appears in the structure theory of dense triangle-free graphs (Brandt and Pisanski, Brandt and Thomassé). Bispo, Mendonça and Mota proved in [December 2026](https://arxiv.org/abs/2612.17292) that triangle-free graphs of minimum degree greater than $n/3$ have a sparse half. Earlier computer-assisted proofs of this are due to [Y.-M. Lin](https://doi.org/10.5281/zenodo.23664492) (October 2026) and to contributors of [open-math-agents](https://github.com/lefttosolve2/open-math-agents) (November 2026). Bispo, Mendonça and Mota asked whether every graph homomorphic to a Vega graph has one, without an assumption on the degrees. The answer is yes, for all four variants and every index.

* **Known before.** Index two, in Lean, by contributors of open-math-agents (12 December 2026).
* **Related earlier work.** The [Master's thesis of C. Bispo](https://doi.org/10.11606/D.45.2024.tde-21082025-115625) (2024) has a proposition on Vega graphs without the two centres and a theorem on index at least 29. The introduction of the paper explains which graphs, as we read it, the proof of that theorem covers. A [2024 abstract](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf) (p. 42) by Bispo, Mendonça, Mota and Parente announces the result for graphs homomorphic to a Vega graph minus "some vertex", without a proof. If any vertex is meant, this contains the general statement. The 2026 paper by three of these authors states the general question as open.
* **New, to our knowledge.** A complete public proof for all graphs homomorphic to a Vega graph of index three or larger.
* **Consequence.** With a published [structure theorem](https://arxiv.org/abs/2406.10745) of Łuczak, Polcyn and Reiher it follows that every counterexample to the conjecture has vertices $x_1,\dots,x_{3m}$ with $2\le m\le4$, repetitions allowed, such that every vertex is adjacent to $x_i$ for at most $m$ of the indices $i$ (Corollary 1.4). This corollary and Corollary 1.3 are not formalised in Lean.
* **Scope.** This is a special class of triangle-free graphs. The general bound for the conjecture is not improved.

The proof is computer-assisted. All Vega graphs are embedded in one infinite graph, and a counterexample would give a solution of a system of inequalities in 20 real unknowns. A branch-and-bound certificate with 15,944 leaves shows that there is no solution. The certificate is in the Lean files and is checked by the kernel of Lean. The [programs](code/vega) that found it do not have to be trusted.

The Lean statement is the one posted by [Lean4Human](https://github.com/lean4human/L4H-20261212-210252-2F70-VegaHomomorphicSparseHalves), copied into [Vega/Reduction.lean](lean/Erdos128/Vega/Reduction.lean). Its automatic check [accepted this proof](https://github.com/lean4human/L4H-20261212-210252-2F70-VegaHomomorphicSparseHalves/pull/2) on 24 December 2026, in a version in which the certificate is cut into smaller pieces.

## B. Just below independence density 2/5

Razborov proved the conjecture for independent sets of size at least $2n/5$, and asked in [Section 5 of his paper](https://arxiv.org/abs/2104.09406) for an extension below $2/5$ by a fixed amount.

* **Not new.** That *some* positive amount works was established before, without a value, by D. Blair, J. Ferguson, L. Rodriguez, J. Núñez Gallego-Albertos and M. L. van Diest (November and December 2026). The classification of the extremal cases is in the work of Ferguson and Núñez.
* **New, to our knowledge.** A complete proof with an explicit constant. Two much smaller values had been mentioned. We found no complete proof of either. The introduction of the paper gives the references.
* **Scope.** The constant is tiny and not optimised. For $n<2\cdot10^{22}$ the statement for graphs says no more than Razborov's theorem. The weighted version, Theorem 1.2, has no such restriction. The general bound for the conjecture is not improved.

The proof is finite. It uses neither graph limits nor regularity. A counterexample would have almost the edge density of a balanced blow-up of the pentagon, or be close to a balanced blow-up of the Petersen graph. Both cases are excluded with explicit tolerances.

## Verification

Both main theorems, and all numbered theorems, propositions, lemmas and corollaries of the two papers except Corollaries 1.3 and 1.4 of paper A, are formalised in Lean 4.34.1 with Mathlib, without `sorry` or `native_decide`. They depend only on `propext`, `Classical.choice` and `Quot.sound`. Remarks are not formalised.

```sh
(cd lean && lake exe cache get)
bash verify.sh
```

The certificate of paper A has 5.6 MB. The first public version, in revision [`c36bdea`](https://github.com/jrusakie/erdos-128/tree/c36bdea), has 14,015 leaves and 75 MB. The definition of a certificate in Section 5 of the paper was incomplete in that revision and is corrected here. The Lean proof was not affected.

| Material | Scope |
|---|---|
| [CORRESPONDENCE.md](lean/CORRESPONDENCE.md) | Lean name of every numbered statement |
| [CheckAxioms.lean](lean/CheckAxioms.lean), [CheckStatements.lean](lean/CheckStatements.lean) | Main statements, and the axioms that they use |
| [lean/Erdos128/Vega](lean/Erdos128/Vega) | Paper A; the certificates are in `Vega/Data` |
| [lean/Erdos128/Window](lean/Erdos128/Window) | Paper B |
| [Final.lean](lean/Erdos128/Final.lean) | The dense case, an ingredient of both papers that is not claimed as new |
| [code/vega](code/vega) | Search programs for the certificates of paper A |
| [checks](checks) | Exact arithmetic checks of the constants of paper B (Python standard library) |
| [verify.sh](verify.sh) | Python checks, Lean build, axiom checks and kernel replay |

## Attribution

Juan Rusakiewicz Serna, December 2026. Claude Opus 5.6 (Anthropic) developed the arguments and prepared the papers, the formal proofs and the programs under the author's direction. No independent human verification is claimed. Please cite the revision you used. See [CITATION.cff](CITATION.cff).
