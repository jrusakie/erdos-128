# From the paper to Lean

Numbers refer to [the paper](../window.pdf) (*An explicit window below independence density 2/5 for the sparse halves conjecture*).
All names live in the namespace `Erdos128`; `WG` is a weighted triangle-free graph (Mathlib `SimpleGraph` on a finite
type, weights `μ ≥ 0` with sum 1). `CheckStatements.lean` prints the axioms of every line below.

Notation: `W.mass f = Σ μ(v) f(v)`; `W.Q f g` is the sum over **ordered** adjacent pairs, so `W.Q f f = 2 E(f)`;
`W.Dense` is the assumption (∗) of the paper, written `1/25 < W.Q f f`; `M.e` (or `S.e`) is `ν`; `ind A` is the
indicator of `A`; `W.IsIndep A` means that `A` is independent.

| Paper | Lean | File | Remark |
|---|---|---|---|
| Theorem 1.1 | `sparse_half_of_indep` | `Window/Main` | literal |
| Theorem 1.2 | `weighted_sparse_half_of_indep`; contrapositive `WG.window` | `Window/Statements`, `Window/Main` | literal |
| Lemma 2.1 | `WG.rounding` | `Rounding` | |
| Lemma 2.2 | `WG.mantel` | `Basic` | multiplied by 2 |
| Lemma 2.3 | `WG.indep_exists_h` | `Independent` | |
| Lemma 2.4 | `WG.indep_exists_g` | `Independent` | |
| Proposition 2.5 | `WG.indep_lt` | `Independent` | |
| Lemma 2.6 | `WG.Dense.mass_le_of_Q` | `Window/PartA1` | |
| Proposition 3.1 | `WG.MaxI.partA` | `Window/PartA2` | |
| Lemma 3.2 | `WG.MaxI.indep_pos` | `Window/PartA1` | |
| Lemma 3.3 | `WG.MaxI.large_delta`, `WG.MaxI.a1_large_int'` | `Window/PartA1` | first part as `\|L\|² ≤ ν` |
| Lemma 3.4 | `WG.MaxI.exists_bad` | `Window/PartA1` | |
| Set-up of Section 4 | `WG.Setup`, `WG.window_setup` | `Window/Defs`, `Window/Main` | `Setup` allows `ν ≤ 10⁻²⁰` |
| Lemma 4.1 | `WG.Setup.star` | `Window/Star` | |
| Lemma 4.2 | `WG.Setup.K_indep`, `Pi_indep` (a); `n_le`, `mass_Pi_le` (b); `K_subset_Pi` (c) | `Window/Star` | |
| Lemma 4.3 | `WG.Setup.iv_left` (a), `iv_right` (b) | `Window/IV` | |
| Lemma 5.1 | `WG.Setup.exists_split` (structure `WG.Setup.Split`) | `Window/Split` | the items are the fields |
| Lemma 5.2 | `WG.Setup.cut`, `WG.Setup.sel_C_nonempty` | `Window/Split`, `Window/Select` | |
| Proposition 5.3 | `WG.Setup.dichotomy` | `Window/Dichotomy` | |
| Proposition 6.1, (6.1) | `WG.Setup.no_pentagon`, `WG.Setup.n_le_tenth` | `Window/PentagonEnd` | (6.1) is a hypothesis of the next lines |
| Lemma 7.1 | `WG.Setup.mass_split`, `mass_Pi_le_tenth` (a); `deficit` (b) | `Window/Select` | |
| Lemma 7.2 | `WG.Setup.sel_mid` | `Window/Select` | |
| Lemma 7.3 | `WG.Setup.sel_edge` | `Window/Select` | for any `0.19 ≤ r ≤ \|R'\|` |
| Proposition 7.4 | `WG.Setup.select` | `Window/Select` | |
| Proposition 8.1 | `WG.Setup.exists_petersen` | `Window/Atoms` | ordered pairs: `7·10⁻⁶ = 2 · 3.5·10⁻⁶` |
| Lemma 8.2 | `WG.Setup.Tri.L_mass`, `L_disj`, `L_disj_ne`, `miss_classes` | `Window/Atoms` | `2·10⁻⁶` instead of `2.02·10⁻⁶` |
| Lemma 8.3 | `WG.Setup.Tri.dead` | `Window/Atoms` | |
| Theorem 9.1 | `WG.petersen_local` | `Window/Local` | the conclusion is `¬ Dense` |
| Remark 9.2 | not formalised | | as stated in the paper |
| Theorem A.1 | `weighted_sparse_half`; as used, `WG.not_dense`; unweighted, `sparse_half` | `Window/Statements`, `Final`, `Main` | |
| Lemma A.2 | `WG.bisection_mass`, `WG.bisection` | `Bisection` | multiplied by 2 |
| Corollary A.3 | `WG.edge_ineq` | `Bisection` | |
| Corollary A.4 | `WG.five_class` | `Bisection` | |
| Lemma A.5 | `WG.exists_edge` | `Pentagon` | |
| Lemma A.6 | `WG.exists_pentagon` | `Pentagon` | |
| Lemma A.7 | (a) `WG.adj_of_mem_succ`, `adj_of_mem_pred`, `C_adj`; (b) `S_eq`, `r_le_S`; (c) `C_bounds`; (d) `D_ge`; (e) `rect`; (f) `mass_D_ge`; (g) `S_lt` | `Structure` | |
| Lemma A.8 | `WG.exists_class` | `Final` | |
| (P1)–(P4) | `two_bet`, `ineq_P1`; `two_m`, `ineq_P2`; `four_bet`, `two_bet_theta`, `ineq_P3`; `b_gt`, `ineq_P4` | `Final` | (P3) without denominators |
