import Erdos128.Window.Defs

/-!
# Lemma 4.1 (`star`) and its first consequences (Lemma 4.2)
-/

namespace Erdos128

open Finset
open scoped Classical

/-- The numerical end of `star`: `u` is the mass of `s`, `q` the integral to be bounded, `d` the
mass of `I \ H` and `c` the weight put on `I \ H`. -/
private theorem star_num {u q z e d c b Qs : ℝ} (hu : 1 / 5 < u)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 1000) (he0 : 0 < e) (he1 : e ≤ 1 / 10 ^ 20)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 5 + 1 / 10 ^ 13)
    (hc : (1 - c) * d = u - 1 / 10 - e)
    (hb : b ≤ u * (1 / 5 + 1 / 10 ^ 13)) (hQs : Qs ≤ 2 * z)
    (hD : 1 / 25 < Qs + 2 * (b - q + c * q)) : q ≤ 1 / 25 + 1 / 10 ^ 13 + 3 * z := by
  by_contra hq
  push Not at hq
  -- the density inequality, multiplied by `d`
  have h1 : (1 - c) * q < z + u * (1 / 5 + 1 / 10 ^ 13) - 1 / 50 := by linarith
  have h2 : (u - 1 / 10 - e) * q < d * (z + u * (1 / 5 + 1 / 10 ^ 13) - 1 / 50) := by
    have := mul_lt_mul_of_pos_left h1 hd0
    rw [← hc]; linarith
  have h3 : d * (z + u * (1 / 5 + 1 / 10 ^ 13) - 1 / 50) ≤
      (1 / 5 + 1 / 10 ^ 13) * (z + u * (1 / 5 + 1 / 10 ^ 13) - 1 / 50) :=
    mul_le_mul_of_nonneg_right hd1 (by linarith)
  have h4 : (u - 1 / 10 - e) * (1 / 25 + 1 / 10 ^ 13 + 3 * z) ≤ (u - 1 / 10 - e) * q :=
    mul_le_mul_of_nonneg_left hq.le (by linarith)
  have h5 : 0 ≤ (u - 1 / 5) * z := mul_nonneg (by linarith) hz0
  have h6 : e * z ≤ 1 / 10 ^ 20 * (1 / 1000) :=
    mul_le_mul he1 hz1 hz0 (by positivity)
  nlinarith

namespace WG

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

/-- Under `Dense`, completing `s` on `C` to a half by a function `F` on `I`. -/
private theorem dense_half (h : W.Dense) {s F : V → ℝ} (h0 : ∀ v, 0 ≤ s v) (h1 : ∀ v, s v ≤ 1)
    (hC : ∀ v, v ∉ S.C → s v = 0) (F0 : ∀ v, 0 ≤ F v) (F1 : ∀ v, F v ≤ 1)
    (hF : ∀ v, v ∉ S.I → F v = 0) (hm : W.mass s + W.mass F = 1 / 2) :
    1 / 25 < W.Q s s + 2 * W.Q s F := by
  have hf := h (fun v => s v + F v) (fun v => add_nonneg (h0 v) (F0 v))
    (fun v => by
      by_cases hv : v ∈ S.I
      · rw [hC v (Finset.disjoint_left.1 S.disj_IC hv), zero_add]; exact F1 v
      · rw [hF v hv, add_zero]; exact h1 v)
    (by rw [mass_add, hm])
  have hFF : W.Q F F = 0 := W.Q_eq_zero fun u v huv => by
    by_cases hu : u ∈ S.I
    · by_cases hv : v ∈ S.I
      · exact absurd huv (S.indep_I u hu v hv)
      · exact Or.inr (hF v hv)
    · exact Or.inl (hF u hu)
  simp only [Q_add_left, Q_add_right] at hf
  rw [W.Q_comm F s, hFF] at hf
  linarith

/-- The integral of `b` against a function on `C`. -/
private theorem Q_ind_I_le {s : V → ℝ} (h0 : ∀ v, 0 ≤ s v) (hC : ∀ v, v ∉ S.C → s v = 0) :
    W.Q s (ind S.I) ≤ W.mass s * (1 / 5 + 1 / 10 ^ 13) := by
  rw [mul_comm, ← mass_smul, Q_eq_mass]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ S.C
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [S.b_le v hv, S.e_pos]) (h0 v)
  · simp [hC v hv]

/-- **(*)** Under `Dense`, an almost independent `s` on `C` cannot be far from `H`. -/
theorem star (h : W.Dense) {s : V → ℝ} (h0 : ∀ v, 0 ≤ s v) (h1 : ∀ v, s v ≤ 1)
    (hC : ∀ v, v ∉ S.C → s v = 0) (hm : W.mass s ≤ 3 / 10 - 1 / 10 ^ 13) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1 / 1000) (hQ : W.Q s s ≤ 2 * z) {H : Finset V} (hH : H ⊆ S.I)
    (hH1 : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind H)) (hH2 : W.mass (ind H) ≤ 1 / 5 + 1 / 10 ^ 13) :
    W.mass (fun w => s w * W.nb (ind (S.I \ H)) w) ≤ 1 / 25 + 1 / 10 ^ 13 + 3 * z := by
  have he0 := S.e_pos
  have he1 := S.e_le
  have ha := S.mass_I
  have hb := S.Q_ind_I_le h0 hC
  have hu0 : 0 ≤ W.mass s := W.mass_nonneg h0
  have hd := W.mass_ind_sdiff hH
  change W.Q s (ind (S.I \ H)) ≤ _
  -- `N ∩ I` is the union of `N ∩ H` and `N ∩ (I \ H)`
  have hsplit : W.Q s (ind (S.I \ H)) = W.Q s (ind S.I) - W.Q s (ind H) := by
    rw [← Q_sub_right]; exact congrArg _ (funext (ind_sdiff hH))
  have hQH : 0 ≤ W.Q s (ind H) := W.Q_nonneg h0 (ind_nonneg H)
  rcases le_or_gt (W.mass s) (1 / 5) with hu | hu
  · have := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ 1 / 5 + 1 / 10 ^ 13 by positivity)
    norm_num at this hb ⊢
    linarith
  · have hd0 : 0 < W.mass (ind (S.I \ H)) := by rw [hd, ha]; norm_num at he1 hH2 ⊢; linarith
    have hd1 : W.mass (ind (S.I \ H)) ≤ 1 / 5 + 1 / 10 ^ 13 := by rw [hd, ha]; linarith
    obtain ⟨c, hc⟩ : ∃ c, c = (1 / 2 - W.mass s - W.mass (ind H)) / W.mass (ind (S.I \ H)) :=
      ⟨_, rfl⟩
    have hcd : c * W.mass (ind (S.I \ H)) = 1 / 2 - W.mass s - W.mass (ind H) := by
      rw [hc]; field_simp
    have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hd0.le
    have hc1 : c ≤ 1 := by
      rw [hc]; refine (div_le_one hd0).2 ?_
      rw [hd, ha]; norm_num at he1 ⊢; linarith
    have hD := S.dense_half h (F := fun v => ind H v + c * ind (S.I \ H) v) h0 h1 hC
      (fun v => add_nonneg (ind_nonneg H v) (mul_nonneg hc0 (ind_nonneg _ v)))
      (fun v => by
        by_cases hv : v ∈ H
        · have : v ∉ S.I \ H := fun h' => (mem_sdiff.1 h').2 hv
          rw [ind_of_mem hv, ind_of_notMem this]; simp
        · rw [ind_of_notMem hv, zero_add]
          exact (mul_le_of_le_one_right hc0 (ind_le_one _ v)).trans hc1)
      (fun v hv => by
        rw [ind_of_notMem fun h' => hv (hH h'), ind_of_notMem fun h' => hv (mem_sdiff.1 h').1]
        simp)
      (by rw [mass_add, mass_smul, hcd]; ring)
    rw [Q_add_right, Q_smul_right] at hD
    refine star_num (u := W.mass s) (e := S.e) (d := W.mass (ind (S.I \ H))) (c := c)
      (b := W.Q s (ind S.I)) (Qs := W.Q s s) hu hz0 hz1 he0 he1 hd0 hd1 ?_ hb hQ ?_
    · rw [sub_mul, hcd, one_mul, hd, ha]; ring
    · have : W.Q s (ind H) = W.Q s (ind S.I) - W.Q s (ind (S.I \ H)) := by linarith
      rw [this] at hD
      linarith

/-- `K w` is independent. -/
theorem K_indep (w : V) : W.IsIndep (S.K w) := fun u hu v hv huv =>
  W.tri w u v (S.mem_K.1 hu).1 huv (S.mem_K.1 hv).1

/-- The vertices of `Pi z` see almost the whole trace of `z`. -/
private theorem nb_tr_ge {z y : V} (hy : y ∈ S.Pi z) :
    1 / 5 - 3 / 10 ^ 13 + S.e ≤ W.nb (ind (S.tr z)) y := by
  have h1 := (mem_filter.1 hy).2
  have h2 := S.b_ge y (mem_filter.1 hy).1
  rw [W.nb_ind_sdiff (S.tr_subset z)] at h1
  norm_num at h1 h2 ⊢
  linarith

/-- `Pi z` is independent. -/
theorem Pi_indep {z : V} (hz : z ∈ S.C) : W.IsIndep (S.Pi z) := fun u hu v hv => by
  refine W.not_adj_of_nb (A := S.tr z) ?_
  have h1 := S.nb_tr_ge hu
  have h2 := S.nb_tr_ge hv
  have h3 := S.b_le z hz
  have h4 := S.e_pos
  rw [S.mass_tr]
  norm_num at h1 h2 h3 ⊢
  linarith

/-- If `y` is adjacent to `z`, it has no neighbours in the trace of `z`. -/
private theorem nb_tr_eq_zero {z y : V} (hzy : W.G.Adj z y) : W.nb (ind (S.tr z)) y = 0 := by
  have h1 := W.nb_add_nb_le (ind_nonneg (S.tr z)) hzy
  have h2 : W.nb (ind (S.tr z)) z = W.mass (ind (S.tr z)) := by
    rw [nb_ind_eq]; congr 2
    exact inter_eq_right.2 inter_subset_left
  have h3 := W.nb_ind_nonneg (S.tr z) y
  linarith

/-- Neighbours of neighbours of `z` are on the side of `z`. -/
theorem K_subset_Pi {z y : V} (hz : z ∈ S.C) (hy : y ∈ S.K z) : S.K y ⊆ S.Pi z := fun w hw => by
  obtain ⟨hzy, hyC⟩ := S.mem_K.1 hy
  obtain ⟨hyw, hwC⟩ := S.mem_K.1 hw
  refine mem_filter.2 ⟨hwC, ?_⟩
  have h1 := W.nb_add_nb_le (ind_nonneg (S.I \ S.tr z)) hyw
  rw [W.nb_ind_sdiff (S.tr_subset z) y, S.nb_tr_eq_zero hzy, W.mass_ind_sdiff (S.tr_subset z),
    S.mass_tr, S.mass_I] at h1
  have h2 := S.b_ge z hz
  have h3 := S.b_ge y hyC
  have h4 := S.e_pos
  norm_num at h1 h2 h3 ⊢
  linarith

/-- The mass of an independent set `P` in `C` whose vertices see almost the whole of `I \ H`. -/
private theorem mass_mul_le (h : W.Dense) {P H : Finset V} (hP : W.IsIndep P) (hPC : P ⊆ S.C)
    (hH : H ⊆ S.I) (hH1 : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind H))
    (hH2 : W.mass (ind H) ≤ 1 / 5 + 1 / 10 ^ 13) {t : ℝ} (ht : 1 / 5 - 3 / 10 ^ 13 ≤ t)
    (hPt : ∀ y ∈ P, t ≤ W.nb (ind (S.I \ H)) y) :
    t * W.mass (ind P) ≤ 1 / 25 + 1 / 10 ^ 13 := by
  have hQ : W.Q (ind P) (ind P) = 0 := W.Q_ind_eq_zero hP
  -- `star` for the multiples of `ind P`
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c * W.mass (ind P) ≤ 3 / 10 - 1 / 10 ^ 13 →
      t * (c * W.mass (ind P)) ≤ 1 / 25 + 1 / 10 ^ 13 := fun c hc0 hc1 hcm => by
    have h1 := S.star h (s := fun v => c * ind P v) (z := 0)
      (fun v => mul_nonneg hc0 (ind_nonneg P v))
      (fun v => (mul_le_of_le_one_right hc0 (ind_le_one P v)).trans hc1)
      (fun v hv => by rw [ind_of_notMem fun h' => hv (hPC h'), mul_zero])
      (by rw [mass_smul]; exact hcm) le_rfl (by norm_num)
      (by rw [Q_smul_left, Q_smul_right, hQ]; simp) hH hH1 hH2
    have h2 : W.mass (fun v => t * (c * ind P v)) ≤
        W.mass (fun v => c * ind P v * W.nb (ind (S.I \ H)) v) := by
      refine W.mass_mono fun v => ?_
      by_cases hv : v ∈ P
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hPt v hv) (mul_nonneg hc0 (ind_nonneg P v))
      · simp [ind_of_notMem hv]
    rw [mass_smul, mass_smul] at h2
    linarith
  rcases le_or_gt (W.mass (ind P)) (3 / 10 - 1 / 10 ^ 13) with hp | hp
  · have := key 1 zero_le_one le_rfl (by rw [one_mul]; exact hp)
    rwa [one_mul] at this
  · exfalso
    have hp0 : 0 < W.mass (ind P) := lt_trans (by norm_num) hp
    have h1 := key ((3 / 10 - 1 / 10 ^ 13) / W.mass (ind P))
      (div_nonneg (by norm_num) hp0.le) ((div_le_one hp0).2 hp.le)
      (by rw [div_mul_cancel₀ _ hp0.ne'])
    rw [div_mul_cancel₀ _ hp0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_right ht
      (show (0 : ℝ) ≤ 3 / 10 - 1 / 10 ^ 13 by norm_num)
    norm_num at h1 h2
    linarith

theorem n_le (h : W.Dense) {w : V} (hw : w ∈ S.C) : S.n w ≤ 1 / 5 + 7 / 10 ^ 13 := by
  have h1 := S.mass_mul_le h (S.K_indep w) (S.K_subset w) (S.tr_subset w) (t := 1 / 5 - 1 / 10 ^ 13)
    (by rw [S.mass_tr]; linarith [S.b_ge w hw, S.e_pos])
    (by rw [S.mass_tr]; linarith [S.b_le w hw, S.e_pos]) (by norm_num)
    (fun y hy => by
      rw [W.nb_ind_sdiff (S.tr_subset w), S.nb_tr_eq_zero (S.mem_K.1 hy).1]
      linarith [S.b_ge y (S.mem_K.1 hy).2, S.e_pos])
  rw [S.mass_K] at h1
  norm_num at h1 ⊢
  linarith

theorem mass_Pi_le (h : W.Dense) {z : V} (hz : z ∈ S.C) :
    W.mass (ind (S.Pi z)) ≤ 1 / 5 + 9 / 10 ^ 13 := by
  have hI := S.mass_I
  have h0 := S.e_pos
  have h2 := S.b_ge z hz
  have h3 := S.b_le z hz
  have h1 := S.mass_mul_le h (H := S.I \ S.tr z) (S.Pi_indep hz) (S.Pi_subset z) sdiff_subset
    (t := 1 / 5 - 3 / 10 ^ 13)
    (by rw [W.mass_ind_sdiff (S.tr_subset z), S.mass_tr]; linarith)
    (by rw [W.mass_ind_sdiff (S.tr_subset z), S.mass_tr]; linarith) le_rfl
    (fun y hy => by
      rw [Finset.sdiff_sdiff_eq_self (S.tr_subset z)]
      linarith [S.nb_tr_ge hy])
  norm_num at h1 ⊢
  linarith

end Setup

end WG

end Erdos128
