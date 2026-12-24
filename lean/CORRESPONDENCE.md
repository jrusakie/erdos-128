# From the papers to Lean

* [An explicit window below independence density 2/5](#an-explicit-window-below-independence-density-25) (`window.pdf`)
* [Sparse halves in graphs homomorphic to Vega graphs](#sparse-halves-in-graphs-homomorphic-to-vega-graphs) (`vega.pdf`)

## An explicit window below independence density 2/5

Numbers refer to [window.pdf](../window.pdf).
All names live in the namespace `Erdos128`; `WG` is a weighted triangle-free graph (Mathlib `SimpleGraph` on a finite
type, weights `μ ≥ 0` with sum 1). `CheckStatements.lean` prints the axioms of every numbered statement of this table.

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
| Lemma 5.1 | `WG.Setup.exists_split` (structure `WG.Setup.Split`) | `Window/Split`, `Window/Defs` | the items are the fields |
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

## Sparse halves in graphs homomorphic to Vega graphs

Numbers refer to [vega.pdf](../vega.pdf). All names live in the namespace `Erdos128`. A name marked with (p) is `private` in its file.
`Vega.LV` is the line model, and `Vega.Full W f` says that the weighted graph `W` is the pullback of the line model along `f`.
`CheckStatements.lean` prints the axioms of the statements that are not private. The main theorems depend on the private ones.

| Paper | Lean | File | Remark |
|---|---|---|---|
| Theorem 1.1 | `Vega.vega_sparse_half` | `Vega/Main` | the statement `Vega.Target.wishpool_target_prop` is in `Vega/Reduction` |
| Theorem 1.2 | `Vega.vega_weighted_sparse_half` | `Vega/Main` | `W.Q g g / 2` is `E(g)` |
| Corollaries 1.3, 1.4 | not formalised | | they use the structure theorems of Brandt–Thomassé and of Łuczak–Polcyn–Reiher, which are not formalised here |
| Lemma 2.1 | `WG.rounding` | `Rounding` | |
| Lemma 2.2 | `WG.mantel` | `Basic` | multiplied by 2 |
| Lemma 2.3 | `WG.indep_exists_g`, `WG.indep_exists_h` | `Independent` | |
| Proposition 2.4 | `WG.indep_lt` | `Independent` | |
| Corollary 2.5 | `WG.d_lt` | `Independent` | |
| Proposition 2.6 | `WG.not_dense` | `Final` | |
| Lemma 3.1 | `Vega.LV.no_triangle` | `Vega/Line` | |
| Lemma 3.2 | `Vega.lineMap_adj` (p) | `Vega/Reduction` | |
| Proposition 3.3 | `Vega.sparse_half_of_line`, `Vega.target_of_line` | `Vega/Reduction` | |
| Lemma 3.4 | `Vega.cut_exists_normal` (p) | `Vega/Cut` | |
| Lemma 3.5 | `Vega.exists_cut` (p) | `Vega/Cut` | |
| Lemma 3.6 | `Vega.adj_of_known`, `Vega.adjMax_of_adj` (p) | `Vega/Cut` | |
| Lemma 3.7 | `Vega.mass_comb`, `Vega.Q_comb`, `Vega.Q_cv`, `Vega.tbl_row` (p) | `Vega/Cut` | |
| System (S1)–(S9) | `Vega.P2` | `Vega/Defs` | |
| Proposition 3.8 | `Vega.exists_P2` | `Vega/Cut` | |
| Theorem 3.9 | (a) `Vega.not_dense`; (b) `Vega.sparse_half`, `Vega.vega_sparse_half` | `Vega/Main` | combined with Theorem 5.1 |
| Theorem 4.1 | `Vega.rotation_row` | `Vega/Rotation` | the statement is `Vega.RotationRow` |
| Remark 4.2 | not formalised | | not used |
| Lemma 4.3 | `Vega.rot_at_near`, `Vega.rot_at_far`, `Vega.rot_at_exists`, `Vega.rot_sum_E_le`, `Vega.rot_at_add`, `Vega.rot_sum_E` (p) | `Vega/Rotation` | |
| Lemma 4.4 | `Vega.rot_pair` (p) | `Vega/Rotation` | |
| Lemma 4.5 | `Vega.rot_window` (p) | `Vega/Rotation` | |
| Lemma 4.6 | `Vega.rot_extra`, `Vega.rot_cost` (p) | `Vega/Rotation` | |
| Lemma 4.7 | `Vega.rotation_seq` | `Vega/Sequence` | |
| Lemma 4.8 | `Vega.rot_coverage` (p) | `Vega/Rotation` | |
| Theorem 5.1 | `Vega.not_P2` | `Vega/Finite` | |
| Lemma 5.2 | `Vega.half_real` | `Vega/Half` | |
| Proposition 5.3 | `Vega.run_sound` | `Vega/Sound` | the checker is `Vega.Chk.run` in `Vega/Check` |
| Certificates | `Vega.Data.r0`, …, `Vega.Data.r218` | `Vega/Data` | |
| Remark 5.4 | not formalised | | numerical observations, not used |
