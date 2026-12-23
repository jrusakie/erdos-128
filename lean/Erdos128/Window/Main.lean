import Erdos128.Main
import Erdos128.Window.PartA2
import Erdos128.Window.PentagonEnd
import Erdos128.Window.Atoms
import Erdos128.Window.Local

/-!
# The explicit window: `α(G) ≥ (2/5 - 10⁻²³) n` implies a sparse half
-/

namespace Erdos128

open Finset
open scoped Classical

/-! ### From the weighted statement to graphs -/

/-- The number of ordered adjacent pairs is twice the number of edges. -/
private theorem window_sum_adj {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v, ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = 2 * G.edgeSet.ncard := by
  have h1 : G.edgeSet.ncard = #G.edgeFinset := Set.ncard_eq_toFinset_card' _
  have h2 : ∀ v, ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = G.degree v := fun v => by
    rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp only [h2, h1]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- For the uniform weight, `Q (ind S) (ind S)` is twice the number of edges of the graph induced
on `S`, divided by `n²`. -/
private theorem window_Q_ind {V : Type*} [Fintype V] (W : WG V)
    (hμ : ∀ v, W.μ v = 1 / Fintype.card V) (S : Finset V) :
    W.Q (ind S) (ind S) =
      2 * (W.G.induce (S : Set V)).edgeSet.ncard / (Fintype.card V : ℝ) ^ 2 := by
  have h : ∑ v ∈ S, ∑ u ∈ S, (if W.G.Adj v u then (1 : ℝ) else 0) =
      2 * (W.G.induce (S : Set V)).edgeSet.ncard := by
    rw [← window_sum_adj, ← sum_coe_sort S]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_coe_sort S]
    rfl
  rw [← h, W.Q_eq_sum, sum_div]
  refine (sum_subset_zero_on_sdiff (subset_univ S) (fun v hv => ?_) fun v hv => ?_).symm
  · rw [ind_of_notMem (mem_sdiff.1 hv).2]
    simp
  · rw [sum_div]
    refine sum_subset_zero_on_sdiff (subset_univ S) (fun u hu => ?_) fun u hu => ?_
    · rw [ind_of_notMem (mem_sdiff.1 hu).2]
      simp
    · rw [ind_of_mem hv, ind_of_mem hu, hμ, hμ]
      split_ifs <;> ring

/-- For the uniform weight, the mass of a set is its cardinality divided by `n`. -/
private theorem window_mass_ind {V : Type*} [Fintype V] (W : WG V)
    (hμ : ∀ v, W.μ v = 1 / Fintype.card V) (A : Finset V) :
    W.mass (ind A) = A.card / Fintype.card V := by
  rw [WG.mass_ind, sum_congr rfl fun v _ => hμ v, sum_const, nsmul_eq_mul]
  ring

/-- The triangle-free graph `G` with the uniform weight. -/
private noncomputable def windowUniform {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) : WG V where
  G := G
  μ := fun _ => 1 / Fintype.card V
  μ_nonneg := fun _ => by positivity
  μ_sum := by simp
  tri := fun a b c hab hbc hac =>
    hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

namespace WG

variable {V : Type*} [Fintype V] {W : WG V}

/-! ### The structure outside a maximum independent set -/

/-- An independent set of mass at least `2/5 - 10⁻²³` gives a maximum one, of mass `2/5 - e` with
`0 < e ≤ 10⁻²³`. -/
private theorem window_exists_maxI (h : W.Dense) {I : Finset V} (hI : W.IsIndep I)
    (hm : 2 / 5 - 1 / 10 ^ 23 ≤ W.mass (ind I)) : ∃ M : W.MaxI, M.e ≤ 1 / 10 ^ 23 := by
  obtain ⟨J, hJ, hmax⟩ := exists_max_image
    (univ.filter fun A : Finset V => W.IsIndep A) (fun A => W.mass (ind A))
    ⟨I, mem_filter.2 ⟨mem_univ _, hI⟩⟩
  have hJ' : W.IsIndep J := (mem_filter.1 hJ).2
  have h1 : W.mass (ind I) ≤ W.mass (ind J) := hmax I (mem_filter.2 ⟨mem_univ _, hI⟩)
  have h2 : W.mass (ind J) < 2 / 5 := W.indep_lt h J hJ'
  have h3 : 2 / 5 - W.mass (ind J) ≤ 1 / 10 ^ 23 := by linarith
  exact ⟨{ I := J
           e := 2 / 5 - W.mass (ind J)
           e_pos := by linarith
           e_le := h3.trans (by norm_num)
           indep := hJ'
           maximal := fun A hA => hmax A (mem_filter.2 ⟨mem_univ _, hA⟩)
           mass_I := by ring }, h3⟩

/-- The numerical bound for the exceptional set. -/
private theorem window_num {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1 / 10 ^ 23) :
    √e + 1000 * e / (1 / 10 ^ 13 - 2 * e) ≤ 2 / 10 ^ 7 := by
  have h2 : √e ≤ 1 / 10 ^ 11 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact h1.trans (by norm_num)
  have h3 : 0 < 1 / 10 ^ 13 - 2 * e := by
    have : (1 : ℝ) / 10 ^ 23 * 2 < 1 / 10 ^ 13 := by norm_num
    linarith
  have h4 : 1000 * e / (1 / 10 ^ 13 - 2 * e) ≤ 101 / 10 ^ 9 := by
    rw [div_le_iff₀ h3]
    have : (1 : ℝ) / 10 ^ 23 * (1000 + 202 / 10 ^ 9) ≤ 101 / 10 ^ 9 * (1 / 10 ^ 13) := by norm_num
    nlinarith
  have h5 : (1 : ℝ) / 10 ^ 11 + 101 / 10 ^ 9 ≤ 2 / 10 ^ 7 := by norm_num
  linarith

/-- Two vertices with `δ u + δ v < 0` are not adjacent. -/
private theorem window_not_adj (M : W.MaxI) {u v : V} (h : M.δ u + M.δ v < 0) :
    ¬ W.G.Adj u v := by
  refine W.not_adj_of_nb (A := M.I) ?_
  unfold MaxI.δ at h
  linarith

/-- Proposition 3.1 in the form needed in Section 4: `C`, `B` and `X` are the vertices outside `I`
with `|δ| ≤ x`, `δ < -x` and `x < δ`, where `x = 10⁻¹³ - 2e`. -/
theorem window_setup (h : W.Dense) (M : W.MaxI) (he : M.e ≤ 1 / 10 ^ 23) :
    Nonempty W.Setup := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / 10 ^ 13 - 2 * M.e := ⟨_, rfl⟩
  have he0 := M.e_pos
  have hx0 : 0 < x := by
    have : (1 : ℝ) / 10 ^ 23 * 2 < 1 / 10 ^ 13 := by norm_num
    linarith
  have hnb : ∀ v, W.nb (ind M.I) v = 1 / 5 - M.e / 2 - M.δ v := fun v => by
    unfold MaxI.δ; rw [M.mass_I]; ring
  refine ⟨{ I := M.I
            C := univ.filter fun v => v ∉ M.I ∧ -x ≤ M.δ v ∧ M.δ v ≤ x
            B := univ.filter fun v => v ∉ M.I ∧ M.δ v < -x
            X := univ.filter fun v => v ∉ M.I ∧ x < M.δ v
            e := M.e
            e_pos := he0
            e_le := he.trans (by norm_num)
            cover := fun v => ?_
            disj_IC := ?_
            disj_IB := ?_
            disj_IX := ?_
            disj_CB := ?_
            disj_CX := ?_
            disj_BX := ?_
            indep_I := M.indep
            indep_B := fun u hu v hv => ?_
            no_BC := fun u hu v hv => ?_
            mass_I := M.mass_I
            b_ge := fun w hw => ?_
            b_le := fun w hw => ?_
            mass_X := ?_ }⟩
  · by_cases h1 : v ∈ M.I
    · exact Or.inl h1
    · rcases lt_or_ge (M.δ v) (-x) with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, h1, h2⟩)))
      · rcases lt_or_ge x (M.δ v) with h3 | h3
        · exact Or.inr (Or.inr (Or.inr (mem_filter.2 ⟨mem_univ _, h1, h3⟩)))
        · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩))
  · exact Finset.disjoint_left.2 fun v h1 h2 => (mem_filter.1 h2).2.1 h1
  · exact Finset.disjoint_left.2 fun v h1 h2 => (mem_filter.1 h2).2.1 h1
  · exact Finset.disjoint_left.2 fun v h1 h2 => (mem_filter.1 h2).2.1 h1
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    linarith [(mem_filter.1 h1).2.2.1, (mem_filter.1 h2).2.2]
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    linarith [(mem_filter.1 h1).2.2.2, (mem_filter.1 h2).2.2]
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    linarith [(mem_filter.1 h1).2.2, (mem_filter.1 h2).2.2]
  · exact window_not_adj M (by linarith [(mem_filter.1 hu).2.2, (mem_filter.1 hv).2.2])
  · exact window_not_adj M (by linarith [(mem_filter.1 hu).2.2, (mem_filter.1 hv).2.2.2])
  · rw [hnb]; linarith [(mem_filter.1 hw).2.2.2]
  · rw [hnb]; linarith [(mem_filter.1 hw).2.2.1]
  · refine (M.partA h hx0).trans ?_
    rw [hx]; exact window_num he0 he

/-- Under `Dense`, every independent set has mass less than `2/5 - 10⁻²³`. -/
theorem window (h : W.Dense) {I : Finset V} (hI : W.IsIndep I) :
    W.mass (ind I) < 2 / 5 - 1 / 10 ^ 23 := by
  by_contra hc
  obtain ⟨M, he⟩ := window_exists_maxI h hI (not_lt.1 hc)
  obtain ⟨S⟩ := window_setup h M he
  obtain ⟨K, hd, hle, hA, hM⟩ := S.exists_petersen h (S.n_le_tenth h)
  exact petersen_local hd hle hA hM h

end WG

/-- **Main theorem.** A triangle-free graph on `n` vertices with an independent set of at least
`(2/5 - 10⁻²³) n` vertices has a set of `⌊n/2⌋` vertices spanning at most `n²/50` edges. -/
theorem sparse_half_of_indep {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hc : (2 / 5 - 1 / 10 ^ 23 : ℝ) * Fintype.card V ≤ I.card) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, by simp, ?_⟩
    have h : (G.induce ((∅ : Finset V) : Set V)).edgeSet = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e => ?_
      induction e with
      | _ a b => exact hV.elim a.1
    rw [h, Set.ncard_empty]
    exact Nat.zero_le _
  · have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hd : ¬ (windowUniform G hG).Dense := fun h => by
      have h1 := WG.window h (I := I) hI
      rw [window_mass_ind (windowUniform G hG) (fun _ => rfl) I, div_lt_iff₀ hn] at h1
      exact absurd hc (not_le.2 h1)
    obtain ⟨f, h0, h1, hf, hQ⟩ : ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ 1) ∧
        (windowUniform G hG).mass f = 1 / 2 ∧ (windowUniform G hG).Q f f ≤ 1 / 25 := by
      unfold WG.Dense at hd
      push Not at hd
      exact hd
    obtain ⟨S, hS, hSQ⟩ := (windowUniform G hG).rounding (fun _ => rfl) h0 h1 hf
    refine ⟨S, hS, ?_⟩
    have h2 : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤ 1 / 25 :=
      (window_Q_ind (windowUniform G hG) (fun _ => rfl) S).symm.le.trans (hSQ.trans hQ)
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      linarith
    exact_mod_cast h3

end Erdos128
