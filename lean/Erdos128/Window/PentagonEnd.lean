import Erdos128.Window.Dichotomy
import Erdos128.Final

/-!
# The pentagon alternative is impossible (Proposition 6.1 and inequality (6.1))
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

/-- A bound for the edges between two sets by the maximal degree. -/
private theorem pent_Q_le_nb {A B : Finset V} {c : ℝ} (hc : ∀ w ∈ A, W.nb (ind B) w ≤ c) :
    W.Q (ind A) (ind B) ≤ c * W.mass (ind A) := by
  rw [Q_ind_ind, ← mass_smul]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ A
  · rw [ind_of_mem hv]; linarith [hc v hv]
  · rw [ind_of_notMem hv]; simp

/-- A lower bound for the edges between two sets by the minimal degree. -/
private theorem pent_nb_le_Q {A B : Finset V} {c : ℝ} (hc : ∀ w ∈ A, c ≤ W.nb (ind B) w) :
    c * W.mass (ind A) ≤ W.Q (ind A) (ind B) := by
  rw [Q_ind_ind, ← mass_smul]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ A
  · rw [ind_of_mem hv]; linarith [hc v hv]
  · rw [ind_of_notMem hv]; simp

/-- The half `B + P + c J`, where `P ⊆ C` is independent and `J ⊆ I` has few edges to `P`:
there are many edges between `B` and `J`. -/
private theorem pent_edges_B (h : W.Dense) {P J : Finset V} (hP : P ⊆ S.C) (hPi : W.IsIndep P)
    (hJ : J ⊆ S.I) (hm1 : W.mass (ind S.B) + W.mass (ind P) ≤ 1 / 2)
    (hm2 : 2 / 5 - 9 / 10 ^ 6 ≤ W.mass (ind S.B) + W.mass (ind P))
    (hJ1 : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind J))
    (hPJ : W.Q (ind P) (ind J) ≤ 1 / 10 ^ 12) :
    399 / 10 ^ 4 ≤ W.Q (ind S.B) (ind J) := by
  have hj0 : 0 < W.mass (ind J) := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (1 / 2 - W.mass (ind S.B) - W.mass (ind P)) / W.mass (ind J) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hj0.le
  have hc1 : c ≤ 5001 / 10 ^ 4 := by rw [hc, div_le_iff₀ hj0]; linarith
  have hcJ : c * W.mass (ind J) = 1 / 2 - W.mass (ind S.B) - W.mass (ind P) := by
    rw [hc]; exact div_mul_cancel₀ _ hj0.ne'
  have hle : ∀ v, ind S.B v + ind P v + c * ind J v ≤ 1 := fun v => by
    by_cases hvJ : v ∈ J
    · have h1 : v ∉ S.B := Finset.disjoint_left.1 S.disj_IB (hJ hvJ)
      have h2 : v ∉ P := fun hv => Finset.disjoint_left.1 S.disj_IC (hJ hvJ) (hP hv)
      rw [ind_of_mem hvJ, ind_of_notMem h1, ind_of_notMem h2]; linarith
    · rw [ind_of_notMem hvJ]
      by_cases hvP : v ∈ P
      · have h1 : v ∉ S.B := Finset.disjoint_left.1 S.disj_CB (hP hvP)
        rw [ind_of_notMem h1, ind_of_mem hvP]; linarith
      · rw [ind_of_notMem hvP]; linarith [ind_le_one S.B v]
  have hf := h (fun v => ind S.B v + ind P v + c * ind J v)
    (fun v => add_nonneg (add_nonneg (ind_nonneg _ v) (ind_nonneg _ v))
      (mul_nonneg hc0 (ind_nonneg _ v))) hle
    (by rw [mass_add, mass_add, mass_smul, hcJ]; ring)
  have hBB : W.Q (ind S.B) (ind S.B) = 0 := W.Q_ind_eq_zero S.indep_B
  have hPP : W.Q (ind P) (ind P) = 0 := W.Q_ind_eq_zero hPi
  have hJJ : W.Q (ind J) (ind J) = 0 := W.Q_ind_eq_zero (S.indep_I.mono hJ)
  have hBP : W.Q (ind S.B) (ind P) = 0 := W.Q_ind_eq_zero fun u hu v hv => S.no_BC u hu v (hP hv)
  simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right] at hf
  rw [W.Q_comm (ind P) (ind S.B), W.Q_comm (ind J) (ind S.B), W.Q_comm (ind J) (ind P), hBB, hPP,
    hJJ, hBP] at hf
  have h0 : 0 ≤ W.Q (ind S.B) (ind J) := W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have h0' : 0 ≤ W.Q (ind P) (ind J) := W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right hc1 h0
  have h2 := mul_le_mul_of_nonneg_right hc1 h0'
  linarith

/-- The masses of the two halves of the splitting. -/
private theorem pent_mass_S {z : V} (T : S.Split z) (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z)
    (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) :
    W.mass (ind T.S₁) ≤ 1 / 5 + 3 / 10 ^ 6 ∧ W.mass (ind T.S₂) ≤ 1 / 5 + 3 / 10 ^ 6 := by
  have h3 := T.three₁
  have h4 := T.three₂
  constructor
  · rcases min_choice (W.mass (ind T.S₁)) (3 / 10 - 1 / 10 ^ 13) with hm | hm <;>
      rw [hm] at h3 <;> linarith
  · rcases min_choice (W.mass (ind T.S₂)) (3 / 10 - 1 / 10 ^ 13) with hm | hm <;>
      rw [hm] at h4 <;> linarith

/-- The mass of `B` is almost `1/5`. -/
private theorem pent_mass_B (h : W.Dense) {z : V} (hz : z ∈ S.C) (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z)
    (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) :
    1 / 5 - 7 / 10 ^ 6 ≤ W.mass (ind S.B) ∧
      W.mass (ind S.B) + W.mass (ind (S.Pi z)) < 2 / 5 := by
  obtain ⟨T⟩ := S.exists_split h hz
  obtain ⟨h3, h4⟩ := S.pent_mass_S T h1 h2
  have hC : W.mass (ind S.C) = W.mass (ind T.S₁) + W.mass (ind T.S₂) := by
    rw [← T.union, W.mass_ind_union T.disj]
  have htot := S.mass_total
  have hX := S.mass_X
  have hI := S.mass_I
  have he := S.e_pos
  refine ⟨by linarith, ?_⟩
  have hd : Disjoint S.B (S.Pi z) := S.disj_CB.symm.mono_right (S.Pi_subset z)
  rw [← W.mass_ind_union hd]
  refine W.indep_lt h _ fun u hu v hv huv => ?_
  rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
  · exact S.indep_B u hu v hv huv
  · exact S.no_BC u hu v (S.Pi_subset z hv) huv
  · exact S.no_BC v hv u (S.Pi_subset z hu) huv.symm
  · exact S.Pi_indep hz u hu v hv huv

/-- The edges between `S₁` and `S₂ \ Pi z`: the vertices of `K z` have none. -/
private theorem pent_Q_S₁_R₂ (h : W.Dense) {z : V} (hz : z ∈ S.C) (T : S.Split z)
    (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z) (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) :
    W.Q (ind T.S₁) (ind (T.S₂ \ S.Pi z)) ≤ 11 / 10 ^ 7 := by
  have hsub : T.S₂ \ S.Pi z ⊆ S.C := by
    rw [← T.union]; exact sdiff_subset.trans subset_union_right
  have hsub₁ : T.S₁ ⊆ S.C := by rw [← T.union]; exact subset_union_left
  have hK : W.Q (ind (S.K z)) (ind (T.S₂ \ S.Pi z)) = 0 := W.Q_ind_eq_zero fun u hu v hv huv =>
    (mem_sdiff.1 hv).2 (S.K_subset_Pi hz hu (S.mem_K.2 ⟨huv, hsub hv⟩))
  have hR : W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z)) ≤
      (1 / 5 + 7 / 10 ^ 13) * W.mass (ind (T.S₁ \ S.K z)) := pent_Q_le_nb fun w hw =>
    (W.nb_ind_mono hsub w).trans (S.n_le h (hsub₁ (mem_sdiff.1 hw).1))
  have hm : W.mass (ind (T.S₁ \ S.K z)) = W.mass (ind T.S₁) - S.n z := by
    rw [W.mass_ind_sdiff T.K_sub, S.mass_K]
  have he : ind T.S₁ = fun v => ind (S.K z) v + ind (T.S₁ \ S.K z) v := by
    funext v; rw [ind_sdiff T.K_sub]; ring
  rw [he, Q_add_left, hK]
  have := (S.pent_mass_S T h1 h2).1
  rw [hm] at hR
  linarith

/-- `C` spans many edges. -/
private theorem pent_edges_C (h : W.Dense) {z : V} (hz : z ∈ S.C) (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z)
    (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) :
    798 / 10 ^ 4 ≤ W.Q (ind S.C) (ind S.C) := by
  obtain ⟨T⟩ := S.exists_split h hz
  have hp' := S.mass_Pi_le h hz
  have hp0 : 0 < W.mass (ind (S.Pi z)) := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 / 10 - 2 / 10 ^ 7) / W.mass (ind (S.Pi z)) := ⟨_, rfl⟩
  have hθ0 : 4999 / 10 ^ 4 ≤ θ := by rw [hθ, le_div_iff₀ hp0]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hp0]; linarith
  have hθp : θ * W.mass (ind (S.Pi z)) = 1 / 10 - 2 / 10 ^ 7 := by
    rw [hθ]; exact div_mul_cancel₀ _ hp0.ne'
  have hcut := S.cut h (x := fun v => θ * ind (S.Pi z) v)
    (fun v => mul_nonneg (by linarith) (ind_nonneg _ v))
    (fun v => (mul_le_of_le_one_right (by linarith) (ind_le_one _ v)).trans hθ1)
    (fun v hv => by rw [ind_of_notMem fun hv' => hv (S.Pi_subset z hv'), mul_zero])
    (by rw [mass_smul, hθp])
  have hC : ind S.C = fun v => ind (S.Pi z) v + ind T.S₁ v + ind (T.S₂ \ S.Pi z) v := by
    funext v; rw [ind_sdiff T.Pi_sub, ← T.union, ind_union T.disj]; ring
  have hf : (fun v => ind S.C v - θ * ind (S.Pi z) v) =
      fun v => (1 - θ) * ind (S.Pi z) v + ind T.S₁ v + ind (T.S₂ \ S.Pi z) v := by
    funext v; rw [hC]; ring
  have hPP : W.Q (ind (S.Pi z)) (ind (S.Pi z)) = 0 := W.Q_ind_eq_zero (S.Pi_indep hz)
  have hP2 : W.Q (ind (S.Pi z)) (ind (T.S₂ \ S.Pi z)) = 0 := W.Q_ind_eq_zero fun u hu v hv =>
    T.indep₂ u (T.Pi_sub hu) v (mem_sdiff.1 hv).1
  have h22 : W.Q (ind (T.S₂ \ S.Pi z)) (ind (T.S₂ \ S.Pi z)) = 0 :=
    W.Q_ind_eq_zero (T.indep₂.mono sdiff_subset)
  have h12 := S.pent_Q_S₁_R₂ h hz T h1 h2
  have h11 := T.Q₁
  have h110 : 0 ≤ W.Q (ind T.S₁) (ind T.S₁) := W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have h120 : 0 ≤ W.Q (ind T.S₁) (ind (T.S₂ \ S.Pi z)) :=
    W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have hP1 : 0 ≤ W.Q (ind (S.Pi z)) (ind T.S₁) := W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [hf] at hcut
  rw [hC]
  simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right] at hcut ⊢
  rw [W.Q_comm (ind T.S₁) (ind (S.Pi z)), W.Q_comm (ind (T.S₂ \ S.Pi z)) (ind (S.Pi z)),
    W.Q_comm (ind (T.S₂ \ S.Pi z)) (ind T.S₁), hPP, hP2, h22] at hcut ⊢
  have e := mul_le_mul_of_nonneg_right (show 1 - θ ≤ 5001 / 10 ^ 4 by linarith) hP1
  linarith

/-- There are almost `1/25` edges between `B` and `I`. -/
private theorem pent_edges_BI (h : W.Dense) {z : V} (hz : z ∈ S.C) (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z)
    (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) :
    798 / 10 ^ 4 ≤ W.Q (ind S.B) (ind S.I) := by
  obtain ⟨hB1, hB2⟩ := S.pent_mass_B h hz h1 h2
  have ht' := S.n_le h hz
  have hp' := S.mass_Pi_le h hz
  have hb1 := S.b_ge z hz
  have hb2 := S.b_le z hz
  have he := S.e_pos
  have hI := S.mass_I
  have hK := S.mass_K z
  have htr := S.mass_tr z
  have hleft : 399 / 10 ^ 4 ≤ W.Q (ind S.B) (ind (S.tr z)) := by
    refine S.pent_edges_B h (S.K_subset z) (S.K_indep z) (S.tr_subset z) (by linarith) (by linarith)
      (by linarith) ?_
    rw [W.Q_ind_eq_zero fun u hu v hv huv =>
      W.tri z u v (S.mem_K.1 hu).1 huv (S.mem_tr.1 hv).1]
    norm_num
  have hright : 399 / 10 ^ 4 ≤ W.Q (ind S.B) (ind (S.I \ S.tr z)) := by
    refine S.pent_edges_B h (S.Pi_subset z) (S.Pi_indep hz) sdiff_subset (by linarith) (by linarith)
      (by rw [W.mass_ind_sdiff (S.tr_subset z)]; linarith) ?_
    have hle : W.Q (ind (S.Pi z)) (ind (S.I \ S.tr z)) ≤
        2 / 10 ^ 13 * W.mass (ind (S.Pi z)) := pent_Q_le_nb fun w hw => (mem_filter.1 hw).2
    linarith
  have hsum : ind S.I = fun v => ind (S.tr z) v + ind (S.I \ S.tr z) v := by
    funext v; rw [ind_sdiff (S.tr_subset z)]; ring
  rw [hsum, Q_add_right]
  linarith

/-- There are almost `2/25` edges between `C` and `I`. -/
private theorem pent_edges_CI (h : W.Dense) {z : V} (hz : z ∈ S.C) (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z)
    (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) :
    799 / 10 ^ 4 ≤ W.Q (ind S.C) (ind S.I) := by
  obtain ⟨T⟩ := S.exists_split h hz
  have hC : W.mass (ind S.C) = W.mass (ind T.S₁) + W.mass (ind T.S₂) := by
    rw [← T.union, W.mass_ind_union T.disj]
  have hK := W.mass_ind_mono T.K_sub
  have hP := W.mass_ind_mono T.Pi_sub
  rw [S.mass_K] at hK
  have he := S.e_pos
  have hQ : (1 / 5 - 1 / 10 ^ 13) * W.mass (ind S.C) ≤ W.Q (ind S.C) (ind S.I) :=
    pent_nb_le_Q fun w hw => by linarith [S.b_ge w hw]
  linarith

/-- The three parts `I`, `C`, `B` span at most as many edges as the whole graph. -/
private theorem pent_Q_total : 2 * W.Q (ind S.C) (ind S.I) + 2 * W.Q (ind S.B) (ind S.I) +
    W.Q (ind S.C) (ind S.C) ≤ W.Q (fun _ => 1) (fun _ => 1) := by
  have h0 : ∀ v, 0 ≤ ind S.I v + ind S.C v + ind S.B v := fun v =>
    add_nonneg (add_nonneg (ind_nonneg _ v) (ind_nonneg _ v)) (ind_nonneg _ v)
  have h1 : ∀ v, ind S.I v + ind S.C v + ind S.B v ≤ 1 := fun v => by
    rw [← ind_union S.disj_IC, ← ind_union (disjoint_union_left.2 ⟨S.disj_IB, S.disj_CB⟩)]
    exact ind_le_one _ v
  have hQ := W.Q_mono h0 h0 h1 h1
  simp only [Q_add_left, Q_add_right] at hQ
  rw [W.Q_comm (ind S.I) (ind S.C), W.Q_comm (ind S.I) (ind S.B)] at hQ
  have hII := W.Q_nonneg (ind_nonneg S.I) (ind_nonneg S.I)
  have hBB := W.Q_nonneg (ind_nonneg S.B) (ind_nonneg S.B)
  have hBC := W.Q_nonneg (ind_nonneg S.B) (ind_nonneg S.C)
  have hCB := W.Q_nonneg (ind_nonneg S.C) (ind_nonneg S.B)
  linarith

theorem no_pentagon (h : W.Dense) {z : V} (hz : z ∈ S.C) (h1 : 1 / 5 - 2 / 10 ^ 6 ≤ S.n z)
    (h2 : 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z))) : False := by
  refine W.not_dense ?_ h
  rw [W.mass_D]
  linarith [S.pent_Q_total, S.pent_edges_CI h hz h1 h2, S.pent_edges_BI h hz h1 h2,
    S.pent_edges_C h hz h1 h2]

theorem n_le_tenth (h : W.Dense) : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6 := by
  rcases S.dichotomy h with h1 | ⟨z, hz, h1, h2⟩
  · exact h1
  · exact (S.no_pentagon h hz h1 h2).elim

end Setup

end WG

end Erdos128
