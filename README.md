# Sparse halves just below independence density 2/5 (Erdős Problem 128)

[Paper (PDF)](window.pdf) · [LaTeX source](paper/main.tex) · [Paper-to-Lean table](lean/CORRESPONDENCE.md) · [Verification runs](https://github.com/jrusakie/erdos-128/actions/workflows/lean.yml)

**Partial result. The conjecture itself remains open.**

Every triangle-free graph on $n$ vertices with an independent set of size at least $(2/5-10^{-23})n$ has a set of $\lfloor n/2\rfloor$ vertices spanning at most $n^2/50$ edges.

Razborov proved this for independent sets of size at least $2n/5$, and asked in [Section 5 of his paper](https://arxiv.org/abs/2104.09406) for an extension below $2/5$ by a fixed amount.

## What is new and what is not

* **Not new.** That *some* positive amount works was established before, without a value, by D. Blair, J. Ferguson, L. Rodriguez, J. Núñez Gallego-Albertos and M. L. van Diest (November and December 2026). The classification of the extremal cases is in the work of Ferguson and Núñez.
* **New, to our knowledge.** A complete proof with an explicit constant. Two much smaller values had been mentioned. We found no complete proof of either. The introduction of the paper gives the references.
* **Scope.** The constant is tiny and not optimised. For $n<2\cdot10^{22}$ the statement for graphs says no more than Razborov's theorem. The weighted version, Theorem 1.2, has no such restriction. The general bound for the conjecture is not improved.

The proof is finite. It uses neither graph limits nor regularity. A counterexample would have almost the edge density of a balanced blow-up of the pentagon, or be close to a balanced blow-up of the Petersen graph. Both cases are excluded with explicit tolerances.

## Verification

All numbered theorems, propositions, lemmas and corollaries of the paper are formalised in Lean 4.34.1 with Mathlib, without `sorry` or `native_decide`. They depend only on `propext`, `Classical.choice` and `Quot.sound`. Remark 9.2 is not formalised.

```sh
(cd lean && lake exe cache get)
bash verify.sh
```

| Material | Scope |
|---|---|
| [Window/Main.lean](lean/Erdos128/Window/Main.lean) | `Erdos128.sparse_half_of_indep`, the main theorem |
| [Window/Local.lean](lean/Erdos128/Window/Local.lean) | The local theorem at the Petersen graph |
| [Final.lean](lean/Erdos128/Final.lean) | The dense case, an ingredient that is not claimed as new |
| [CheckStatements.lean](lean/CheckStatements.lean) | Axioms of every numbered statement |
| [checks](checks) | Exact arithmetic checks of the constants (Python standard library) |
| [verify.sh](verify.sh) | Python checks, Lean build, axiom checks and kernel replay |

## Attribution

Juan Rusakiewicz Serna, December 2026. Claude Opus 5.6 (Anthropic) developed the argument and prepared the paper, the formal proof and the checks under the author's direction. No independent human verification is claimed. Please cite the revision you used. See [CITATION.cff](CITATION.cff) and the [original question](https://www.erdosproblems.com/128).
