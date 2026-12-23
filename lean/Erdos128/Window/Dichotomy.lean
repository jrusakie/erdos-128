import Erdos128.Window.IV
import Erdos128.Window.Split

/-!
# Petersen or pentagon (Proposition 5.3)
-/

namespace Erdos128

open Finset
open scoped Classical

/-- Numerical part of the case `p ≥ 1/10 - χ`: `t` and `p` are both close to `1/5`. -/
private theorem dich_num_close {t p : ℝ} (ht : 1 / 10 + 2 / 10 ^ 6 < t)
    (ht' : t ≤ 1 / 5 + 7 / 10 ^ 13) (hp : 1 / 10 - 2 / 10 ^ 7 ≤ p) (hp' : p ≤ 1 / 5 + 9 / 10 ^ 13)
    (hg : (t - 1 / 10) / 5 * (1 - 10 * (p - 1 / 10)) +
      (p - 1 / 10) / 10 * (1 - 10 * (t - 1 / 10)) < 171 / 10 ^ 9) :
    1 / 5 - 2 / 10 ^ 6 ≤ t ∧ 1 / 5 - 1 / 10 ^ 6 ≤ p := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = t - 1 / 10 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = p - 1 / 10 := ⟨_, rfl⟩
  rw [← hτ, ← hσ] at hg
  have h1 : 2 / 10 ^ 6 < τ := by linarith
  have h2 : τ ≤ 1 / 10 + 7 / 10 ^ 13 := by linarith
  have h3 : -(2 / 10 ^ 7) ≤ σ := by linarith
  have h4 : σ ≤ 1 / 10 + 9 / 10 ^ 13 := by linarith
  have k1 : -(7 / 10 ^ 12) ≤ 1 - 10 * τ := by linarith
  have k2 : -(9 / 10 ^ 12) ≤ 1 - 10 * σ := by linarith
  rcases le_or_gt σ (1 / 20) with hs | hs
  · exfalso
    have e1 : τ / 10 ≤ τ / 5 * (1 - 10 * σ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ by linarith) (show 0 ≤ 1 / 20 - σ by linarith)]
    have e2 : -(2 / 10 ^ 8) - 1 / 10 ^ 13 ≤ σ / 10 * (1 - 10 * τ) := by
      rcases le_or_gt 0 σ with h0 | h0
      · nlinarith [mul_nonneg h0 (show 0 ≤ 1 - 10 * τ + 7 / 10 ^ 12 by linarith)]
      · nlinarith [mul_nonneg (show 0 ≤ -σ by linarith) (show 0 ≤ τ by linarith)]
    linarith
  · have e1 : -(2 / 10 ^ 13) ≤ τ / 5 * (1 - 10 * σ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ by linarith)
        (show 0 ≤ 1 - 10 * σ + 9 / 10 ^ 12 by linarith)]
    have e2 : -(1 / 10 ^ 13) ≤ σ / 10 * (1 - 10 * τ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ by linarith)
        (show 0 ≤ 1 - 10 * τ + 7 / 10 ^ 12 by linarith)]
    have e3 : 999 / 10 ^ 4 ≤ τ := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (show (0 : ℝ) < σ - 1 / 20 by linarith)
        (show 0 < 1 - 10 * τ by linarith)]
    have e4 : 1 / 10 - 9 / 10 ^ 7 ≤ σ := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ - 999 / 10 ^ 4 by linarith)
        (show 0 ≤ 1 - 10 * σ by linarith)]
    have e5 : 1 / 10 - 2 / 10 ^ 6 ≤ τ := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ - (1 / 10 - 9 / 10 ^ 7) by linarith)
        (show 0 ≤ 1 - 10 * τ by linarith)]
    constructor <;> linarith

/-- Case `p ≥ 1/10 - χ`, `p ≤ t`: the inequality of `dich_num_close`. -/
private theorem dich_num_big_left {t p : ℝ} (ht : 1 / 10 + 2 / 10 ^ 6 < t)
    (hp : 1 / 10 - 2 / 10 ^ 7 ≤ p)
    (hE : 1 / 50 < (p - (1 / 10 - 2 / 10 ^ 7)) * t + 26 / 10 ^ 11 +
      (1 / 5 + 64 / 10 ^ 8 - p) * (2 / 5 + 2 / 10 ^ 8 - 2 * t)) :
    (t - 1 / 10) / 5 * (1 - 10 * (p - 1 / 10)) +
      (p - 1 / 10) / 10 * (1 - 10 * (t - 1 / 10)) < 171 / 10 ^ 9 := by
  nlinarith

/-- Case `p ≥ 1/10 - χ`, `t < p`: the inequality of `dich_num_close`. -/
private theorem dich_num_big_right {t p : ℝ} (ht : 1 / 10 + 2 / 10 ^ 6 < t) (hp : t < p)
    (hE : 1 / 50 < (p - (1 / 10 - 2 / 10 ^ 7)) * t + 26 / 10 ^ 11 +
      (1 / 5 + 64 / 10 ^ 8 - t) * (2 / 5 + 2 / 10 ^ 8 - 2 * p)) :
    (t - 1 / 10) / 5 * (1 - 10 * (p - 1 / 10)) +
      (p - 1 / 10) / 10 * (1 - 10 * (t - 1 / 10)) < 171 / 10 ^ 9 := by
  nlinarith

/-- Case `p < 1/10 - χ`: contradiction. -/
private theorem dich_num_small {t p m : ℝ} (ht : 1 / 10 + 2 / 10 ^ 6 < t)
    (ht' : t ≤ 1 / 5 + 7 / 10 ^ 13) (hp0 : 0 ≤ p) (hp : p < 1 / 10 - 2 / 10 ^ 7)
    (hm : m ≤ 2 / 5 + 2 / 10 ^ 8 - 2 * t) (hm' : 1 / 10 - 2 / 10 ^ 7 - p ≤ m)
    (h1 : 1 / 50 < 26 / 10 ^ 11 + (m - (1 / 10 - 2 / 10 ^ 7 - p)) * t)
    (h2 : 1 / 50 < 26 / 10 ^ 11 + (m - (1 / 10 - 2 / 10 ^ 7 - p)) * (1 / 5 + 64 / 10 ^ 8 - p)) :
    False := by
  obtain ⟨τ, hτ⟩ : ∃ τ, t = 1 / 10 + τ := ⟨t - 1 / 10, by ring⟩
  obtain ⟨u, hu⟩ : ∃ u, p = 1 / 10 - u := ⟨1 / 10 - p, by ring⟩
  subst hτ hu
  have k1 : 2 / 10 ^ 6 < τ := by linarith
  have k2 : τ ≤ 1 / 10 + 7 / 10 ^ 13 := by linarith
  have k3 : 2 / 10 ^ 7 < u := by linarith
  have k4 : u ≤ 1 / 10 := by linarith
  -- the bound with the maximal degree
  have e1 : (m - (1 / 10 - 2 / 10 ^ 7 - (1 / 10 - u))) * (1 / 10 + τ) ≤
      (1 / 5 + 22 / 10 ^ 8 - 2 * τ - u) * (1 / 10 + τ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : u ≤ 45 / 10 ^ 8 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ by linarith) (show (0 : ℝ) ≤ u by linarith),
      mul_nonneg (show (0 : ℝ) ≤ τ by linarith) (show (0 : ℝ) ≤ τ by linarith)]
  -- the bound with Lemma 4.3
  have e3 : (m - (1 / 10 - 2 / 10 ^ 7 - (1 / 10 - u))) * (1 / 5 + 64 / 10 ^ 8 - (1 / 10 - u)) ≤
      (1 / 5 + 22 / 10 ^ 8 - 2 * τ - u) * (1 / 5 + 64 / 10 ^ 8 - (1 / 10 - u)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ by linarith) (show (0 : ℝ) ≤ u by linarith),
    mul_nonneg (show (0 : ℝ) ≤ u by linarith) (show (0 : ℝ) ≤ u by linarith)]

namespace WG

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

/-- `C` is the disjoint union of `K z`, `Pi z` and the two remainders of a splitting. -/
private theorem dich_split_ind {z : V} (T : S.Split z) (v : V) :
    ind S.C v = ind (S.K z) v + ind (S.Pi z) v + ind (T.S₁ \ S.K z) v +
      ind (T.S₂ \ S.Pi z) v := by
  rw [ind_sdiff T.K_sub, ind_sdiff T.Pi_sub, ← T.union, ind_union T.disj]
  ring

/-- A vertex of `K z` has no neighbour in `C` outside `Pi z`. -/
private theorem dich_K_no_edge {z : V} (hz : z ∈ S.C) {R : Finset V} (hR : R ⊆ S.C)
    (hd : Disjoint R (S.Pi z)) : ∀ u ∈ S.K z, ∀ v ∈ R, ¬ W.G.Adj u v := fun _ hu _ hv huv =>
  Finset.disjoint_left.1 hd hv (S.K_subset_Pi hz hu (S.mem_K.2 ⟨huv, hR hv⟩))

private theorem dich_S₁_sub {z : V} (T : S.Split z) : T.S₁ ⊆ S.C := by
  rw [← T.union]; exact subset_union_left

private theorem dich_S₂_sub {z : V} (T : S.Split z) : T.S₂ ⊆ S.C := by
  rw [← T.union]; exact subset_union_right

private theorem dich_R₁_disj_Pi {z : V} (T : S.Split z) : Disjoint (T.S₁ \ S.K z) (S.Pi z) :=
  (T.disj.mono_left sdiff_subset).mono_right T.Pi_sub

private theorem dich_R₂_disj_K {z : V} (T : S.Split z) : Disjoint (T.S₂ \ S.Pi z) (S.K z) :=
  (T.disj.symm.mono_left sdiff_subset).mono_right T.K_sub

/-- The edges of `C` that survive when a part of `Pi z` and of `S₁ \ K z` is removed. -/
private theorem dich_split_form {z : V} (hz : z ∈ S.C) (T : S.Split z) {θ θ' : ℝ} (h1 : θ ≤ 1)
    (h0' : 0 ≤ θ') (h1' : θ' ≤ 1) :
    W.Q (fun v => ind S.C v - (θ * ind (S.Pi z) v + θ' * ind (T.S₁ \ S.K z) v))
        (fun v => ind S.C v - (θ * ind (S.Pi z) v + θ' * ind (T.S₁ \ S.K z) v)) ≤
      2 * ((1 - θ) * W.Q (ind (S.Pi z)) (ind S.C)) + 2 * (26 / 10 ^ 11) +
        2 * ((1 - θ') * W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z))) := by
  have hf : (fun v => ind S.C v - (θ * ind (S.Pi z) v + θ' * ind (T.S₁ \ S.K z) v)) =
      fun v => (1 - θ) * ind (S.Pi z) v + ((1 - θ') * ind (T.S₁ \ S.K z) v +
        (ind (S.K z) v + ind (T.S₂ \ S.Pi z) v)) := by
    funext v; rw [S.dich_split_ind T v]; ring
  have hC : ind S.C = fun v => ind (S.K z) v + ind (S.Pi z) v + ind (T.S₁ \ S.K z) v +
      ind (T.S₂ \ S.Pi z) v := funext (S.dich_split_ind T)
  have hPP : W.Q (ind (S.Pi z)) (ind (S.Pi z)) = 0 := W.Q_ind_eq_zero (S.Pi_indep hz)
  have hKK : W.Q (ind (S.K z)) (ind (S.K z)) = 0 := W.Q_ind_eq_zero (S.K_indep z)
  have hP2 : W.Q (ind (S.Pi z)) (ind (T.S₂ \ S.Pi z)) = 0 := W.Q_ind_eq_zero fun u hu v hv =>
    T.indep₂ u (T.Pi_sub hu) v (mem_sdiff.1 hv).1
  have h22 : W.Q (ind (T.S₂ \ S.Pi z)) (ind (T.S₂ \ S.Pi z)) = 0 :=
    W.Q_ind_eq_zero (T.indep₂.mono sdiff_subset)
  have hK1 : W.Q (ind (S.K z)) (ind (T.S₁ \ S.K z)) = 0 := W.Q_ind_eq_zero
    (S.dich_K_no_edge hz (sdiff_subset.trans (S.dich_S₁_sub T)) (S.dich_R₁_disj_Pi T))
  have hK2 : W.Q (ind (S.K z)) (ind (T.S₂ \ S.Pi z)) = 0 := W.Q_ind_eq_zero
    (S.dich_K_no_edge hz (sdiff_subset.trans (S.dich_S₂_sub T)) sdiff_disjoint)
  have h11 : W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₁ \ S.K z)) ≤ 2 * (26 / 10 ^ 11) :=
    (W.Q_mono (ind_nonneg _) (ind_nonneg _) (ind_mono sdiff_subset)
      (ind_mono sdiff_subset)).trans T.Q₁
  have h110 : 0 ≤ W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₁ \ S.K z)) :=
    W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have hP1 : 0 ≤ W.Q (ind (S.Pi z)) (ind (T.S₁ \ S.K z)) :=
    W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [hf, hC]
  generalize T.S₁ \ S.K z = R₁ at *
  generalize T.S₂ \ S.Pi z = R₂ at *
  simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right]
  rw [W.Q_comm (ind (S.K z)) (ind (S.Pi z)), W.Q_comm (ind R₂) (ind (S.Pi z)),
    W.Q_comm (ind R₂) (ind (S.K z)), W.Q_comm (ind R₂) (ind R₁),
    W.Q_comm (ind R₁) (ind (S.K z)), W.Q_comm (ind R₁) (ind (S.Pi z)), hPP, hKK, hP2, h22, hK1,
    hK2]
  have e1 : (1 - θ') * ((1 - θ') * W.Q (ind R₁) (ind R₁)) ≤ W.Q (ind R₁) (ind R₁) := by
    have : (1 - θ') * W.Q (ind R₁) (ind R₁) ≤ W.Q (ind R₁) (ind R₁) :=
      mul_le_of_le_one_left h110 (by linarith)
    exact (mul_le_of_le_one_left (mul_nonneg (by linarith) h110) (by linarith)).trans this
  have e2 : (1 - θ) * ((1 - θ') * W.Q (ind (S.Pi z)) (ind R₁)) ≤
      (1 - θ) * W.Q (ind (S.Pi z)) (ind R₁) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hP1 (by linarith)) (by linarith)
  linarith

/-- The part of the neighbourhood of `w` outside `P`. -/
private theorem dich_mass_add_nb_le {P R : Finset V} (hR : R ⊆ S.C) (hd : Disjoint R P) (w : V) :
    W.mass (ind P) + W.nb (ind R) w ≤ W.mass (ind (P ∪ S.K w)) := by
  have hd' : Disjoint P (W.N w ∩ R) := hd.symm.mono_right inter_subset_right
  rw [nb_ind_eq, ← W.mass_ind_union hd']
  exact W.mass_ind_mono (union_subset_union_right (inter_subset_inter_left hR))

/-- Consequence of Lemma 4.3: outside `Pi z` and `K z` a vertex of `C` has few neighbours in `C`. -/
private theorem dich_nb_outside (h : W.Dense) {z w : V} (hz : z ∈ S.C) (hw : w ∈ S.C) {R : Finset V}
    (hR : R ⊆ S.C) (hP : Disjoint R (S.Pi z)) (hK : Disjoint R (S.K z)) {m : ℝ}
    (hmP : m ≤ W.mass (ind (S.Pi z))) (hmK : m ≤ S.n z) :
    W.nb (ind R) w ≤ 1 / 5 + 64 / 10 ^ 8 - m := by
  rcases le_total (W.nb (ind (S.tr z)) w) (W.mass (ind (S.tr z)) / 2) with hg | hg
  · linarith [S.iv_left h hz hw hg, S.dich_mass_add_nb_le hR hP w]
  · linarith [S.iv_right h hz hw hg, S.dich_mass_add_nb_le hR hK w, S.mass_K z]

/-- A bound for the edges between two sets by the maximal degree. -/
private theorem dich_Q_le_of_nb {A B : Finset V} {c : ℝ} (hc : ∀ w ∈ A, W.nb (ind B) w ≤ c) :
    W.Q (ind A) (ind B) ≤ c * W.mass (ind A) := by
  rw [Q_ind_ind, ← mass_smul]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ A
  · rw [ind_of_mem hv]; linarith [hc v hv]
  · rw [ind_of_notMem hv]; simp

/-- `cut` for the removal of a part of `Pi z` and of `S₁ \ K z`. -/
private theorem dich_split_cut (h : W.Dense) {z : V} (hz : z ∈ S.C) (T : S.Split z) {θ θ' : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1)
    (hm : θ * W.mass (ind (S.Pi z)) + θ' * W.mass (ind (T.S₁ \ S.K z)) ≤ 1 / 10 - 2 / 10 ^ 7) :
    1 / 50 < (1 - θ) * W.Q (ind (S.Pi z)) (ind S.C) + 26 / 10 ^ 11 +
      (1 - θ') * W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z)) := by
  have hcut := S.cut h (x := fun v => θ * ind (S.Pi z) v + θ' * ind (T.S₁ \ S.K z) v)
    (fun v => add_nonneg (mul_nonneg h0 (ind_nonneg _ v)) (mul_nonneg h0' (ind_nonneg _ v)))
    (fun v => by
      by_cases hv : v ∈ S.Pi z
      · rw [ind_of_notMem (Finset.disjoint_right.1 (S.dich_R₁_disj_Pi T) hv)]
        have := mul_le_of_le_one_right h0 (ind_le_one (S.Pi z) v)
        linarith
      · rw [ind_of_notMem hv]
        have := mul_le_of_le_one_right h0' (ind_le_one (T.S₁ \ S.K z) v)
        linarith)
    (fun v hv => by
      rw [ind_of_notMem fun hv' => hv (S.Pi_subset z hv'),
        ind_of_notMem fun hv' => hv (S.dich_S₁_sub T (mem_sdiff.1 hv').1)]
      ring)
    (by rw [mass_add, mass_smul, mass_smul]; exact hm)
  have := S.dich_split_form hz T h1 h0' h1'
  linarith

/-- The mass inequality of Lemma 5.1 for `S₁`. -/
private theorem dich_mass_R₁_le {z : V} (T : S.Split z) (ht : 1 / 10 + 2 / 10 ^ 6 < S.n z) :
    W.mass (ind (T.S₁ \ S.K z)) ≤ 2 / 5 + 2 / 10 ^ 8 - 2 * S.n z := by
  rw [W.mass_ind_sdiff T.K_sub, S.mass_K]
  have h3 := T.three₁
  rcases min_choice (W.mass (ind T.S₁)) (3 / 10 - 1 / 10 ^ 13) with hm | hm <;> rw [hm] at h3 <;>
    linarith

/-- The mass inequality of Lemma 5.1 for `S₂`. -/
private theorem dich_mass_R₂_le {z : V} (T : S.Split z)
    (hp : 1 / 10 + 2 / 10 ^ 6 < W.mass (ind (S.Pi z))) :
    W.mass (ind (T.S₂ \ S.Pi z)) ≤ 2 / 5 + 2 / 10 ^ 8 - 2 * W.mass (ind (S.Pi z)) := by
  rw [W.mass_ind_sdiff T.Pi_sub]
  have h3 := T.three₂
  rcases min_choice (W.mass (ind T.S₂)) (3 / 10 - 1 / 10 ^ 13) with hm | hm <;> rw [hm] at h3 <;>
    linarith

/-- The edges between the two remainders, counted from `S₁ \ K z`. -/
private theorem dich_Q_R_le_left (h : W.Dense) {z : V} (hz : z ∈ S.C) (T : S.Split z) {m : ℝ}
    (hmP : m ≤ W.mass (ind (S.Pi z))) (hmK : m ≤ S.n z) :
    W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z)) ≤
      (1 / 5 + 64 / 10 ^ 8 - m) * W.mass (ind (T.S₁ \ S.K z)) :=
  dich_Q_le_of_nb fun _ hw => S.dich_nb_outside h hz (S.dich_S₁_sub T (mem_sdiff.1 hw).1)
    (sdiff_subset.trans (S.dich_S₂_sub T)) sdiff_disjoint (S.dich_R₂_disj_K T) hmP hmK

/-- The edges between the two remainders, counted from `S₂ \ Pi z`. -/
private theorem dich_Q_R_le_right (h : W.Dense) {z : V} (hz : z ∈ S.C) (T : S.Split z) {m : ℝ}
    (hmP : m ≤ W.mass (ind (S.Pi z))) (hmK : m ≤ S.n z) :
    W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z)) ≤
      (1 / 5 + 64 / 10 ^ 8 - m) * W.mass (ind (T.S₂ \ S.Pi z)) := by
  rw [Q_comm]
  exact dich_Q_le_of_nb fun _ hw => S.dich_nb_outside h hz (S.dich_S₂_sub T (mem_sdiff.1 hw).1)
    (sdiff_subset.trans (S.dich_S₁_sub T)) (S.dich_R₁_disj_Pi T) sdiff_disjoint hmP hmK

/-- The case `p ≥ 1/10 - χ`. -/
private theorem dich_case_big (h : W.Dense) {z : V} (hz : z ∈ S.C) (hmax : ∀ w ∈ S.C, S.n w ≤ S.n z)
    (ht : 1 / 10 + 2 / 10 ^ 6 < S.n z) (hp : 1 / 10 - 2 / 10 ^ 7 ≤ W.mass (ind (S.Pi z))) :
    1 / 5 - 2 / 10 ^ 6 ≤ S.n z ∧ 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z)) := by
  obtain ⟨T⟩ := S.exists_split h hz
  have ht' := S.n_le h hz
  have hp' := S.mass_Pi_le h hz
  have hPC : W.Q (ind (S.Pi z)) (ind S.C) ≤ S.n z * W.mass (ind (S.Pi z)) :=
    dich_Q_le_of_nb fun w hw => hmax w (S.Pi_subset z hw)
  have hR₁ := S.dich_mass_R₁_le T ht
  have hR₁0 := W.mass_ind_nonneg (T.S₁ \ S.K z)
  have hp0 : 0 < W.mass (ind (S.Pi z)) := by linarith
  have hθ0 : 0 ≤ (1 / 10 - 2 / 10 ^ 7) / W.mass (ind (S.Pi z)) :=
    div_nonneg (by norm_num) hp0.le
  have hθ1 : (1 / 10 - 2 / 10 ^ 7) / W.mass (ind (S.Pi z)) ≤ 1 := (div_le_one hp0).2 hp
  have hθ : (1 / 10 - 2 / 10 ^ 7) / W.mass (ind (S.Pi z)) * W.mass (ind (S.Pi z)) =
      1 / 10 - 2 / 10 ^ 7 := div_mul_cancel₀ _ hp0.ne'
  have hcut := S.dich_split_cut h hz T hθ0 hθ1 le_rfl zero_le_one (by rw [hθ]; linarith)
  have hL := S.dich_Q_R_le_left h hz T (m := min (W.mass (ind (S.Pi z))) (S.n z)) (min_le_left _ _)
    (min_le_right _ _)
  have hR := S.dich_Q_R_le_right h hz T (m := min (W.mass (ind (S.Pi z))) (S.n z)) (min_le_left _ _)
    (min_le_right _ _)
  have hR₂ := S.dich_mass_R₂_le T
  generalize (1 / 10 - 2 / 10 ^ 7) / W.mass (ind (S.Pi z)) = θ at *
  generalize W.mass (ind (S.Pi z)) = p at *
  generalize S.n z = t at *
  have e1 : (1 - θ) * W.Q (ind (S.Pi z)) (ind S.C) ≤ (p - (1 / 10 - 2 / 10 ^ 7)) * t := by
    have := mul_le_mul_of_nonneg_left hPC (show 0 ≤ 1 - θ by linarith)
    have e : (1 - θ) * (t * p) = (p - θ * p) * t := by ring
    rwa [e, hθ] at this
  refine dich_num_close ht ht' hp hp' ?_
  rcases le_or_gt p t with hpt | hpt
  · rw [min_eq_left hpt] at hL
    have e2 := hL.trans (mul_le_mul_of_nonneg_left hR₁ (by linarith))
    exact dich_num_big_left ht hp (by linarith)
  · rw [min_eq_right hpt.le] at hR
    have e2 := hR.trans (mul_le_mul_of_nonneg_left (hR₂ (by linarith)) (by linarith))
    exact dich_num_big_right ht hpt (by linarith)

/-- The case `p < 1/10 - χ` does not occur. -/
private theorem dich_case_small (h : W.Dense) {z : V} (hz : z ∈ S.C)
    (hmax : ∀ w ∈ S.C, S.n w ≤ S.n z) (ht : 1 / 10 + 2 / 10 ^ 6 < S.n z)
    (hp : W.mass (ind (S.Pi z)) < 1 / 10 - 2 / 10 ^ 7) : False := by
  obtain ⟨T⟩ := S.exists_split h hz
  have ht' := S.n_le h hz
  have hp0 := W.mass_ind_nonneg (S.Pi z)
  have hR₁ := S.dich_mass_R₁_le T ht
  have hL := S.dich_Q_R_le_left h hz T le_rfl (show W.mass (ind (S.Pi z)) ≤ S.n z by linarith)
  have hL' : W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z)) ≤
      S.n z * W.mass (ind (T.S₁ \ S.K z)) := dich_Q_le_of_nb fun w hw =>
    (W.nb_ind_mono (sdiff_subset.trans (S.dich_S₂_sub T)) w).trans
      (hmax w (S.dich_S₁_sub T (mem_sdiff.1 hw).1))
  have hcut := fun θ' : ℝ => S.dich_split_cut h hz T (θ := 1) (θ' := θ') zero_le_one le_rfl
  rcases le_or_gt (W.mass (ind (T.S₁ \ S.K z))) (1 / 10 - 2 / 10 ^ 7 - W.mass (ind (S.Pi z)))
    with hm | hm
  · have := hcut 1 zero_le_one le_rfl (by linarith)
    norm_num at this
  · have hm0 : 0 < W.mass (ind (T.S₁ \ S.K z)) := by linarith
    have hθ0 : 0 ≤ (1 / 10 - 2 / 10 ^ 7 - W.mass (ind (S.Pi z))) /
      W.mass (ind (T.S₁ \ S.K z)) := div_nonneg (by linarith) hm0.le
    have hθ1 : (1 / 10 - 2 / 10 ^ 7 - W.mass (ind (S.Pi z))) /
      W.mass (ind (T.S₁ \ S.K z)) ≤ 1 := (div_le_one hm0).2 hm.le
    have hθ : (1 / 10 - 2 / 10 ^ 7 - W.mass (ind (S.Pi z))) / W.mass (ind (T.S₁ \ S.K z)) *
      W.mass (ind (T.S₁ \ S.K z)) = 1 / 10 - 2 / 10 ^ 7 - W.mass (ind (S.Pi z)) :=
      div_mul_cancel₀ _ hm0.ne'
    have hc := hcut _ hθ0 hθ1 (by rw [hθ]; linarith)
    generalize (1 / 10 - 2 / 10 ^ 7 - W.mass (ind (S.Pi z))) /
      W.mass (ind (T.S₁ \ S.K z)) = θ' at *
    generalize W.mass (ind (T.S₁ \ S.K z)) = m at *
    generalize W.mass (ind (S.Pi z)) = p at *
    generalize S.n z = t at *
    have key : ∀ c : ℝ, W.Q (ind (T.S₁ \ S.K z)) (ind (T.S₂ \ S.Pi z)) ≤ c * m →
        1 / 50 < 26 / 10 ^ 11 + (m - (1 / 10 - 2 / 10 ^ 7 - p)) * c := fun c hc' => by
      have := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 1 - θ' by linarith)
      have e : (1 - θ') * (c * m) = (m - θ' * m) * c := by ring
      rw [e, hθ] at this
      linarith
    exact dich_num_small ht ht' hp0 hp hR₁ hm.le (key _ hL') (key _ hL)

theorem dichotomy (h : W.Dense) : (∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) ∨
    ∃ z ∈ S.C, 1 / 5 - 2 / 10 ^ 6 ≤ S.n z ∧ 1 / 5 - 1 / 10 ^ 6 ≤ W.mass (ind (S.Pi z)) := by
  rcases S.C.eq_empty_or_nonempty with hC | hC
  · left; intro w hw; rw [hC] at hw; exact absurd hw (notMem_empty w)
  obtain ⟨z, hz, hmax⟩ := exists_max_image S.C S.n hC
  rcases le_or_gt (S.n z) (1 / 10 + 2 / 10 ^ 6) with ht | ht
  · left; exact fun w hw => (hmax w hw).trans ht
  · right
    rcases le_or_gt (1 / 10 - 2 / 10 ^ 7) (W.mass (ind (S.Pi z))) with hp | hp
    · exact ⟨z, hz, S.dich_case_big h hz hmax ht hp⟩
    · exact (S.dich_case_small h hz hmax ht hp).elim

end Setup

end WG

end Erdos128
