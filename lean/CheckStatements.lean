import Erdos128

/-!
# The numbered statements of the papers

One line per numbered statement (see `CORRESPONDENCE.md`).  Run `lake env lean CheckStatements.lean`:
each line must report only `propext`, `Classical.choice` and `Quot.sound`.
-/

open Erdos128 Erdos128.WG

-- Section 1
#print axioms Erdos128.sparse_half_of_indep            -- Theorem 1.1
#print axioms Erdos128.weighted_sparse_half_of_indep   -- Theorem 1.2
-- Section 2
#print axioms Erdos128.WG.rounding                     -- Lemma 2.1
#print axioms Erdos128.WG.mantel                       -- Lemma 2.2
#print axioms Erdos128.WG.indep_exists_h               -- Lemma 2.3
#print axioms Erdos128.WG.indep_exists_g               -- Lemma 2.4
#print axioms Erdos128.WG.indep_lt                     -- Proposition 2.5
#print axioms Erdos128.WG.Dense.mass_le_of_Q           -- Lemma 2.6
-- Section 3
#print axioms Erdos128.WG.MaxI.partA                   -- Proposition 3.1
#print axioms Erdos128.WG.MaxI.indep_pos               -- Lemma 3.2
#print axioms Erdos128.WG.MaxI.large_delta             -- Lemma 3.3, first half
#print axioms Erdos128.WG.MaxI.a1_large_int'           -- Lemma 3.3, second half
#print axioms Erdos128.WG.MaxI.exists_bad              -- Lemma 3.4
-- Section 4
#print axioms Erdos128.WG.window_setup                 -- the set-up of Section 4
#print axioms Erdos128.WG.Setup.star                   -- Lemma 4.1
#print axioms Erdos128.WG.Setup.K_indep                -- Lemma 4.2 (a)
#print axioms Erdos128.WG.Setup.Pi_indep               -- Lemma 4.2 (a)
#print axioms Erdos128.WG.Setup.n_le                   -- Lemma 4.2 (b)
#print axioms Erdos128.WG.Setup.mass_Pi_le             -- Lemma 4.2 (b)
#print axioms Erdos128.WG.Setup.K_subset_Pi            -- Lemma 4.2 (c)
#print axioms Erdos128.WG.Setup.iv_left                -- Lemma 4.3 (a)
#print axioms Erdos128.WG.Setup.iv_right               -- Lemma 4.3 (b)
-- Section 5
#print axioms Erdos128.WG.Setup.exists_split           -- Lemma 5.1
#print axioms Erdos128.WG.Setup.cut                    -- Lemma 5.2
#print axioms Erdos128.WG.Setup.sel_C_nonempty         -- Lemma 5.2, last assertion
#print axioms Erdos128.WG.Setup.dichotomy              -- Proposition 5.3
-- Section 6
#print axioms Erdos128.WG.Setup.no_pentagon            -- Proposition 6.1
#print axioms Erdos128.WG.Setup.n_le_tenth             -- inequality (6.1)
-- Section 7
#print axioms Erdos128.WG.Setup.mass_split             -- Lemma 7.1 (a)
#print axioms Erdos128.WG.Setup.mass_Pi_le_tenth       -- Lemma 7.1 (a)
#print axioms Erdos128.WG.Setup.deficit                -- Lemma 7.1 (b)
#print axioms Erdos128.WG.Setup.sel_mid                -- Lemma 7.2
#print axioms Erdos128.WG.Setup.sel_edge               -- Lemma 7.3
#print axioms Erdos128.WG.Setup.select                 -- Proposition 7.4
-- Section 8
#print axioms Erdos128.WG.Setup.exists_petersen        -- Proposition 8.1
#print axioms Erdos128.WG.Setup.Tri.L_mass             -- Lemma 8.2
#print axioms Erdos128.WG.Setup.Tri.L_disj             -- Lemma 8.2
#print axioms Erdos128.WG.Setup.Tri.L_disj_ne          -- Lemma 8.2
#print axioms Erdos128.WG.Setup.Tri.miss_classes       -- Lemma 8.2
#print axioms Erdos128.WG.Setup.Tri.dead               -- Lemma 8.3
-- Section 9
#print axioms Erdos128.WG.petersen_local               -- Theorem 9.1
-- Appendix A
#print axioms Erdos128.weighted_sparse_half            -- Theorem A.1
#print axioms Erdos128.WG.not_dense                    -- Theorem A.1, as it is used
#print axioms Erdos128.sparse_half                     -- Theorem A.1, unweighted
#print axioms Erdos128.WG.bisection_mass               -- Lemma A.2, first assertion
#print axioms Erdos128.WG.bisection                    -- Lemma A.2
#print axioms Erdos128.WG.edge_ineq                    -- Corollary A.3
#print axioms Erdos128.WG.five_class                   -- Corollary A.4
#print axioms Erdos128.WG.exists_edge                  -- Lemma A.5
#print axioms Erdos128.WG.exists_pentagon              -- Lemma A.6
#print axioms Erdos128.WG.adj_of_mem_succ              -- Lemma A.7 (a)
#print axioms Erdos128.WG.adj_of_mem_pred              -- Lemma A.7 (a)
#print axioms Erdos128.WG.C_adj                        -- Lemma A.7 (a)
#print axioms Erdos128.WG.S_eq                         -- Lemma A.7 (b)
#print axioms Erdos128.WG.r_le_S                       -- Lemma A.7 (b)
#print axioms Erdos128.WG.C_bounds                     -- Lemma A.7 (c)
#print axioms Erdos128.WG.D_ge                         -- Lemma A.7 (d)
#print axioms Erdos128.WG.rect                         -- Lemma A.7 (e)
#print axioms Erdos128.WG.mass_D_ge                    -- Lemma A.7 (f)
#print axioms Erdos128.WG.S_lt                         -- Lemma A.7 (g)
#print axioms Erdos128.WG.exists_class                 -- Lemma A.8
#print axioms Erdos128.ineq_P1                         -- inequality (P1)
#print axioms Erdos128.ineq_P2                         -- inequality (P2)
#print axioms Erdos128.ineq_P3                         -- inequality (P3)
#print axioms Erdos128.ineq_P4                         -- inequality (P4)

/-! The paper on Vega graphs (`vega.pdf`).  Corollaries 1.3 and 1.4 are not formalised.  The lemmas that are missing here are `private` in their files.  The
theorems below depend on them. -/

#print axioms Erdos128.Vega.vega_sparse_half                -- Theorem 1.1
#print axioms Erdos128.Vega.vega_weighted_sparse_half       -- Theorem 1.2
#print axioms Erdos128.WG.rounding                          -- Lemma 2.1
#print axioms Erdos128.WG.mantel                            -- Lemma 2.2
#print axioms Erdos128.WG.indep_exists_g                    -- Lemma 2.3
#print axioms Erdos128.WG.indep_exists_h                    -- Lemma 2.3
#print axioms Erdos128.WG.indep_lt                          -- Proposition 2.4
#print axioms Erdos128.WG.d_lt                              -- Corollary 2.5
#print axioms Erdos128.WG.not_dense                         -- Proposition 2.6
#print axioms Erdos128.Vega.LV.no_triangle                  -- Lemma 3.1
#print axioms Erdos128.Vega.sparse_half_of_line             -- Proposition 3.3
#print axioms Erdos128.Vega.target_of_line                  -- Proposition 3.3
#print axioms Erdos128.Vega.exists_P2                       -- Proposition 3.8
#print axioms Erdos128.Vega.not_dense                       -- Theorem 3.9
#print axioms Erdos128.Vega.sparse_half                     -- Theorem 3.9
#print axioms Erdos128.Vega.rotation_row                    -- Theorem 4.1
#print axioms Erdos128.Vega.rotation_seq                    -- Lemma 4.7
#print axioms Erdos128.Vega.not_P2                          -- Theorem 5.1
#print axioms Erdos128.Vega.half_real                       -- Lemma 5.2
#print axioms Erdos128.Vega.run_sound                       -- Proposition 5.3
