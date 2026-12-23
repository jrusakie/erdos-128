import Erdos128.Window.Main
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Final statements in several equivalent forms
-/

namespace Erdos128

open Finset
open scoped Classical

/-- `Dense` fails exactly when some fractional half spans at most `1/50`. -/
private theorem exists_of_not_dense {V : Type*} [Fintype V] {W : WG V} (h : ¬ W.Dense) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ 1) ∧ W.mass f = 1 / 2 ∧ W.Q f f / 2 ≤ 1 / 50 := by
  unfold WG.Dense at h
  push Not at h
  obtain ⟨f, h0, h1, h2, h3⟩ := h
  exact ⟨f, h0, h1, h2, by linarith⟩

/-- **Weighted form of the main theorem.** `W.Q f f / 2` is the weight of the edges inside `f`,
each edge counted once. -/
theorem weighted_sparse_half_of_indep {V : Type*} [Fintype V] (W : WG V) {I : Finset V}
    (hI : W.IsIndep I) (hc : 2 / 5 - 1 / 10 ^ 23 ≤ W.mass (ind I)) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ 1) ∧ W.mass f = 1 / 2 ∧ W.Q f f / 2 ≤ 1 / 50 :=
  exists_of_not_dense fun h => absurd (WG.window h hI) (not_lt.2 hc)

/-- Weighted form of the theorem for dense graphs. -/
theorem weighted_sparse_half {V : Type*} [Fintype V] (W : WG V)
    (he : 2 / 5 - 1 / 250 ≤ W.Q (fun _ => 1) (fun _ => 1)) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ 1) ∧ W.mass f = 1 / 2 ∧ W.Q f f / 2 ≤ 1 / 50 :=
  exists_of_not_dense (WG.not_dense (by rw [WG.mass_D]; linarith))

/-- The main theorem in terms of the independence number. -/
theorem sparse_half_of_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hc : (2 / 5 - 1 / 10 ^ 23 : ℝ) * Fintype.card V ≤ G.indepNum) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  refine sparse_half_of_indep G hG I (fun u hu v hv huv => ?_) (by rw [hI.card_eq]; exact hc)
  exact hI.isIndepSet hu hv huv.ne huv

/-- The main theorem for graphs with a vertex of large degree. -/
theorem sparse_half_of_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (v : V) (hc : (2 / 5 - 1 / 10 ^ 23 : ℝ) * Fintype.card V ≤ G.degree v) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine sparse_half_of_indep G hG (G.neighborFinset v) (fun u hu w hw huw => ?_)
    (by rw [G.card_neighborFinset_eq_degree]; exact hc)
  rw [SimpleGraph.mem_neighborFinset] at hu hw
  exact hG {v, u, w} (SimpleGraph.is3Clique_triple_iff.2 ⟨hu, hw, huw⟩)

/-- The statement `erdos_128` of the repository *Formal Conjectures*, under the additional
hypothesis that `G` has independence number at least `(2/5 - 10⁻²³) n`. -/
theorem erdos_128_of_indepNum :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (2 / 5 - 1 / 10 ^ 23 : ℝ) * Fintype.card V ≤ G.indepNum →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G hc h hG
  obtain ⟨S, hS, hE⟩ := sparse_half_of_indepNum G hG hc
  have h1 := h (S : Set V) (by rw [Set.ncard_coe_finset, hS]; omega)
  omega

end Erdos128
