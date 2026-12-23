import Erdos128.Final
import Erdos128.Rounding
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card

/-!
# Sparse halves in triangle-free graphs with at least `(1/5 - 1/500) n²` edges
-/

namespace Erdos128

open Finset
open scoped Classical

/-- The number of ordered adjacent pairs is twice the number of edges. -/
private theorem main_sum_adj {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v, ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = 2 * G.edgeSet.ncard := by
  have h1 : G.edgeSet.ncard = #G.edgeFinset := Set.ncard_eq_toFinset_card' _
  have h2 : ∀ v, ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = G.degree v := fun v => by
    rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp only [h2, h1]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- For the uniform weight, `Q (ind S) (ind S)` is twice the number of edges of the graph induced
on `S`, divided by `n²`. -/
private theorem main_Q_ind {V : Type*} [Fintype V] (W : WG V)
    (hμ : ∀ v, W.μ v = 1 / Fintype.card V) (S : Finset V) :
    W.Q (ind S) (ind S) =
      2 * (W.G.induce (S : Set V)).edgeSet.ncard / (Fintype.card V : ℝ) ^ 2 := by
  have h : ∑ v ∈ S, ∑ u ∈ S, (if W.G.Adj v u then (1 : ℝ) else 0) =
      2 * (W.G.induce (S : Set V)).edgeSet.ncard := by
    rw [← main_sum_adj, ← sum_coe_sort S]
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

/-- The triangle-free graph `G` with the uniform weight. -/
private noncomputable def mainUniform {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) : WG V where
  G := G
  μ := fun _ => 1 / Fintype.card V
  μ_nonneg := fun _ => by positivity
  μ_sum := by simp
  tri := fun a b c hab hbc hac =>
    hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

/-- The hypothesis on the number of edges says that the total deficit is at most `1/250`. -/
private theorem main_mass_D {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (he : 99 * Fintype.card V ^ 2 ≤ 500 * G.edgeSet.ncard) :
    (mainUniform G hG).mass (mainUniform G hG).D ≤ 1 / 250 := by
  have h1 : (fun _ : V => (1 : ℝ)) = ind univ :=
    funext fun v => (ind_of_mem (mem_univ v)).symm
  have h2 : (G.induce ((univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    rw [coe_univ]
    exact Set.ncard_congr' (SimpleGraph.induceUnivIso G).mapEdgeSet
  have h3 : (mainUniform G hG).Q (ind univ) (ind univ) =
      2 * G.edgeSet.ncard / (Fintype.card V : ℝ) ^ 2 := by
    rw [← h2]
    exact main_Q_ind (mainUniform G hG) (fun _ => rfl) univ
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h4 : (99 : ℝ) * Fintype.card V ^ 2 ≤ 500 * G.edgeSet.ncard := by exact_mod_cast he
  have h5 : (99 : ℝ) / 250 ≤ 2 * G.edgeSet.ncard / (Fintype.card V : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [WG.mass_D, h1, h3]
  linarith

/-- **Main theorem.** A triangle-free graph on `n` vertices with at least `(1/5 - 1/500) n²` edges
has a set of `⌊n/2⌋` vertices spanning at most `n²/50` edges. -/
theorem sparse_half {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (he : 99 * Fintype.card V ^ 2 ≤ 500 * G.edgeSet.ncard) :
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
  · obtain ⟨f, h0, h1, hf, hQ⟩ : ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ 1) ∧
        (mainUniform G hG).mass f = 1 / 2 ∧ (mainUniform G hG).Q f f ≤ 1 / 25 := by
      have h := WG.not_dense (main_mass_D G hG he)
      unfold WG.Dense at h
      push Not at h
      exact h
    obtain ⟨S, hS, hSQ⟩ := (mainUniform G hG).rounding (fun _ => rfl) h0 h1 hf
    refine ⟨S, hS, ?_⟩
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h2 : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤ 1 / 25 :=
      (main_Q_ind (mainUniform G hG) (fun _ => rfl) S).symm.le.trans (hSQ.trans hQ)
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      linarith
    exact_mod_cast h3

/-- The statement of `Erdos128.erdos_128` in Formal Conjectures, for graphs with at least
`(1/5 - 1/500) n²` edges. -/
theorem erdos_128_of_dense :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      99 * Fintype.card V ^ 2 ≤ 500 * G.edgeSet.ncard →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G he h hG
  obtain ⟨S, hS, hle⟩ := sparse_half G hG he
  have := h (S : Set V) (by rw [Set.ncard_coe_finset, hS]; omega)
  omega

end Erdos128
