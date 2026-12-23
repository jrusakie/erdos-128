import Erdos128.Window.Defs

/-!
# Section 3, first half: the bad part of `I` (Lemmas 3.2, 3.3 and 3.4)
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

/-- An independent set spans no edges. -/
private theorem a1_Q_self {V : Type*} [Fintype V] {W : WG V} {A : Finset V} (hA : W.IsIndep A) :
    W.Q (ind A) (ind A) = 0 := W.Q_ind_eq_zero hA

/-- Lemma N: a set spanning few edges has mass at most about `2/5`. -/
theorem Dense.mass_le_of_Q {V : Type*} [Fintype V] {W : WG V} (h : W.Dense) {U : Finset V} {z : ℝ}
    (hz : z < 1 / 50) (hU : W.Q (ind U) (ind U) ≤ 2 * z) :
    W.mass (ind U) ≤ 2 / 5 + 20 / 3 * z := by
  have hz0 : 0 ≤ z := by
    have := W.Q_nonneg (ind_nonneg U) (ind_nonneg U)
    linarith
  rcases le_or_gt (1 / 2) (W.mass (ind U)) with h1 | h1
  · have := h.of_mass_ge (ind_nonneg U) (ind_le_one U) h1
    linarith
  rcases le_or_gt (W.mass (ind U)) (2 / 5) with h2 | h2
  · linarith
  obtain ⟨g, g0, g1, gU, gm, gQ⟩ := W.indep_exists_g U
    (fun A hA => (W.indep_lt h A hA).le.trans h2.le) h2.le h1
  have hf := h (fun v => ind U v + g v) (fun v => add_nonneg (ind_nonneg U v) (g0 v))
    (fun v => by
      by_cases hv : v ∈ U
      · simp [ind_of_mem hv, gU v hv]
      · simpa [ind_of_notMem hv] using g1 v)
    (by rw [mass_add, gm]; ring)
  have h3 : W.mass (fun v => g v * (W.mass (ind U) / 2 - W.nb (ind U) v)) =
      W.mass (ind U) / 2 * W.mass g - W.Q g (ind U) := by
    rw [Q_eq_mass, ← mass_smul, ← mass_sub]
    congr 1; funext v; ring
  simp only [Q_add_left, Q_add_right] at hf
  rw [W.Q_comm (ind U) g] at hf
  rw [h3, gm] at gQ
  nlinarith [sq_nonneg (W.mass (ind U) - 2 / 5)]

namespace MaxI

variable {V : Type*} [Fintype V] {W : WG V} (M : W.MaxI)

/-- The basic inequality for functions outside `I`. -/
theorem outside (h : W.Dense) {g : V → ℝ} (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1)
    (hI : ∀ v ∈ M.I, g v = 0) (hm : W.mass g = 1 / 10 + M.e) :
    2 * (W.mass (fun v => g v * M.δ v) - M.κ) < W.Q g g := by
  have hf := h (fun v => ind M.I v + g v) (fun v => add_nonneg (ind_nonneg M.I v) (h0 v))
    (fun v => by
      by_cases hv : v ∈ M.I
      · simp [ind_of_mem hv, hI v hv]
      · simpa [ind_of_notMem hv] using h1 v)
    (by rw [mass_add, hm, M.mass_I]; ring)
  have h3 : W.mass (fun v => g v * M.δ v) = W.mass (ind M.I) / 2 * W.mass g - W.Q g (ind M.I) := by
    rw [Q_eq_mass, ← mass_smul, ← mass_sub]
    congr 1; funext v; simp only [δ]; ring
  simp only [Q_add_left, Q_add_right, a1_Q_self M.indep] at hf
  rw [W.Q_comm (ind M.I) g] at hf
  rw [h3, hm, M.mass_I, κ]
  nlinarith

/-! #### Auxiliary facts -/

private theorem a1_kappa_pos : 0 < M.κ := by
  have h1 := M.e_pos
  have h2 := M.e_le
  rw [κ]
  nlinarith

/-- Filling a set of mass at most `r` up to mass `r` inside a larger set. -/
private theorem a1_fill (W : WG V) {A S : Finset V} {r : ℝ} (hAS : A ⊆ S)
    (hA : W.mass (ind A) ≤ r) (hS : r ≤ W.mass (ind S)) :
    ∃ k : V → ℝ, (∀ v, 0 ≤ k v) ∧ (∀ v, ind A v + k v ≤ 1) ∧ (∀ v, v ∉ S → k v = 0) ∧
      W.mass k = r - W.mass (ind A) := by
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      c * (W.mass (ind S) - W.mass (ind A)) = r - W.mass (ind A) := by
    rcases eq_or_lt_of_le (hA.trans hS) with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
    · exact ⟨(r - W.mass (ind A)) / (W.mass (ind S) - W.mass (ind A)),
        div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith),
        div_mul_cancel₀ _ (by linarith)⟩
  refine ⟨fun v => c * ind (S \ A) v, fun v => mul_nonneg hc0 (ind_nonneg _ v), fun v => ?_,
    fun v hv => ?_, ?_⟩
  · by_cases hv : v ∈ A
    · simp [ind, hv]
    · rw [ind_of_notMem hv, zero_add]
      exact (mul_le_of_le_one_left (ind_nonneg _ v) hc1).trans (ind_le_one _ v)
  · simp [ind, hv]
  · rw [mass_smul, W.mass_ind_sdiff hAS, hc]

/-- The basic inequality for a function on an independent set `A` that is equal to `1` on
`A' ⊆ A`. -/
private theorem a1_indep_fill (h : W.Dense) {A A' : Finset V} (hA : W.IsIndep A)
    (hAI : Disjoint A M.I) (hA' : A' ⊆ A) {t : ℝ} (hδ : ∀ v ∈ A, -t ≤ M.δ v)
    (hm' : W.mass (ind A') ≤ 1 / 10 + M.e) (hm : 1 / 10 + M.e ≤ W.mass (ind A)) :
    W.mass (fun v => ind A' v * M.δ v) < M.κ + (1 / 10 + M.e - W.mass (ind A')) * t := by
  obtain ⟨k, k0, k1, kS, km⟩ := a1_fill W hA' hm' hm
  have h0 : ∀ v, v ∉ A → ind A' v + k v = 0 := fun v hv => by
    rw [ind_of_notMem fun h => hv (hA' h), kS v hv, add_zero]
  have h1 := M.outside h (g := fun v => ind A' v + k v)
    (fun v => add_nonneg (ind_nonneg _ v) (k0 v)) k1
    (fun v hv => h0 v fun hvA => Finset.disjoint_left.1 hAI hvA hv) (by rw [mass_add, km]; ring)
  have h2 : W.Q (fun v => ind A' v + k v) (fun v => ind A' v + k v) = 0 :=
    W.Q_eq_zero fun u v huv => by
      by_cases hu : u ∈ A
      · exact Or.inr (h0 v fun hv => hA u hu v hv huv)
      · exact Or.inl (h0 u hu)
  have h3 : W.mass (fun v => ind A' v * M.δ v) - t * W.mass k ≤
      W.mass (fun v => (ind A' v + k v) * M.δ v) := by
    rw [← mass_smul, ← mass_sub]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ A
    · nlinarith [mul_le_mul_of_nonneg_left (hδ v hv) (k0 v)]
    · rw [h0 v hv, kS v hv, ind_of_notMem fun h => hv (hA' h)]; simp
  rw [h2] at h1
  rw [km] at h3
  linarith

/-- The basic inequality for a multiple of the indicator of an independent set. -/
private theorem a1_indep_scale (h : W.Dense) {A : Finset V} (hA : W.IsIndep A)
    (hAI : Disjoint A M.I) (hm : 1 / 10 + M.e ≤ W.mass (ind A)) :
    (1 / 10 + M.e) * W.mass (fun v => ind A v * M.δ v) < W.mass (ind A) * M.κ := by
  have he := M.e_pos
  have hp : 0 < W.mass (ind A) := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (1 / 10 + M.e) / W.mass (ind A) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hp.le
  have hc1 : c ≤ 1 := by rw [hc]; exact (div_le_one hp).2 hm
  have hcm : c * W.mass (ind A) = 1 / 10 + M.e := by rw [hc]; exact div_mul_cancel₀ _ hp.ne'
  have h1 := M.outside h (g := fun v => c * ind A v) (fun v => mul_nonneg hc0 (ind_nonneg _ v))
    (fun v => (mul_le_of_le_one_left (ind_nonneg _ v) hc1).trans (ind_le_one _ v))
    (fun v hv => by
      rw [ind_of_notMem fun hvA => Finset.disjoint_left.1 hAI hvA hv, mul_zero])
    (by rw [mass_smul, hcm])
  have h2 : W.mass (fun v => c * ind A v * M.δ v) = c * W.mass (fun v => ind A v * M.δ v) := by
    rw [← mass_smul]; congr 1; funext v; ring
  rw [h2, Q_smul_left, Q_smul_right, a1_Q_self hA] at h1
  rw [← hcm]
  nlinarith

/-- Lemma 3.2: independent sets outside `I` carry little of the positive part of `δ`. -/
theorem indep_pos (h : W.Dense) {A : Finset V} (hA : W.IsIndep A) (hAI : Disjoint A M.I) {t : ℝ}
    (ht : 0 ≤ t) (hδ : ∀ v ∈ A, -t ≤ M.δ v) (hm : 1 / 10 + M.e ≤ W.mass (ind A)) :
    W.mass (fun v => ind A v * max 0 (M.δ v)) ≤ 4 * M.κ + (1 / 10 + M.e) * t := by
  have he := M.e_pos
  have hκ := M.a1_kappa_pos
  have hsub : A.filter (fun v => 0 < M.δ v) ⊆ A := filter_subset _ _
  have h1 : W.mass (fun v => ind A v * max 0 (M.δ v)) =
      W.mass (fun v => ind (A.filter fun v => 0 < M.δ v) v * M.δ v) := by
    congr 1; funext v
    by_cases hv : v ∈ A
    · by_cases hv' : 0 < M.δ v
      · rw [ind_of_mem hv, ind_of_mem (mem_filter.2 ⟨hv, hv'⟩), max_eq_right hv'.le]
      · have h2 : v ∉ A.filter fun v => 0 < M.δ v := fun h => hv' (mem_filter.1 h).2
        rw [ind_of_notMem h2, max_eq_left (not_lt.1 hv')]; simp
    · have h2 : v ∉ A.filter fun v => 0 < M.δ v := fun h => hv (mem_filter.1 h).1
      rw [ind_of_notMem hv, ind_of_notMem h2]; simp
  rw [h1]
  generalize A.filter (fun v => 0 < M.δ v) = A' at hsub
  have hp0 := W.mass_ind_nonneg A'
  rcases le_or_gt (W.mass (ind A')) (1 / 10 + M.e) with h2 | h2
  · have h3 := M.a1_indep_fill h hA hAI hsub hδ h2 hm
    nlinarith [mul_nonneg hp0 ht]
  · have h3 := M.a1_indep_scale h (hA.mono hsub) (hAI.mono_left hsub) h2.le
    have h4 := W.indep_lt h A' (hA.mono hsub)
    generalize W.mass (fun v => ind A' v * M.δ v) = Y at h3 ⊢
    have h5 : 0 ≤ (1 / 10 + M.e) * t := mul_nonneg (by linarith) ht
    have h6 : (1 / 10 + M.e) * Y < 2 / 5 * M.κ := h3.trans (mul_lt_mul_of_pos_right h4 hκ)
    by_contra hc
    push Not at hc
    have h7 : 4 * M.κ < Y := by linarith
    nlinarith

/-! #### The vertices with large `δ` -/

private theorem a1_nb_eq (y : V) : W.nb (ind M.I) y = W.mass (ind M.I) / 2 - M.δ y := by
  rw [δ]; ring

/-- Two vertices whose `δ` have negative sum are not adjacent. -/
private theorem a1_not_adj {u v : V} (h : M.δ u + M.δ v < 0) : ¬ W.G.Adj u v := by
  refine W.not_adj_of_nb (A := M.I) ?_
  rw [a1_nb_eq, a1_nb_eq]; linarith

/-- The vertices with `δ < -t` form an independent set. -/
private theorem a1_indep_B {t : ℝ} (ht : 0 ≤ t) :
    W.IsIndep (univ.filter fun v => v ∉ M.I ∧ M.δ v < -t) := fun u hu v hv => by
  have h1 := (mem_filter.1 hu).2.2
  have h2 := (mem_filter.1 hv).2.2
  exact M.a1_not_adj (by linarith)

/-- The parts `I`, `δ < 0`, `δ > r'` and `0 ≤ δ ≤ r'` have total mass `1`. -/
private theorem a1_partition {r' : ℝ} (hr : 0 ≤ r') :
    W.mass (ind M.I) + W.mass (ind (univ.filter fun v => v ∉ M.I ∧ M.δ v < -0)) +
      W.mass (ind (univ.filter fun v => v ∉ M.I ∧ r' < M.δ v)) +
      W.mass (ind (univ.filter fun v => v ∉ M.I ∧ 0 ≤ M.δ v ∧ M.δ v ≤ r')) = 1 := by
  rw [← mass_add, ← mass_add, ← mass_add, ← W.mass_const 1]
  congr 1; funext v
  simp only [ind, mem_filter, mem_univ, true_and, neg_zero]
  by_cases h1 : v ∈ M.I
  · simp [h1]
  · by_cases h2 : M.δ v < 0
    · have h3 : ¬ r' < M.δ v := by linarith
      have h4 : ¬ 0 ≤ M.δ v := by linarith
      simp [h1, h2, h3, h4]
    · have h4 : 0 ≤ M.δ v := not_lt.1 h2
      by_cases h3 : r' < M.δ v
      · have h5 : ¬ M.δ v ≤ r' := not_le.2 h3
        simp [h1, h2, h3, h4, h5]
      · have h5 : M.δ v ≤ r' := not_lt.1 h3
        simp [h1, h2, h3, h4, h5]

/-- The vertices with `δ > r'` have mass less than `r`. -/
private theorem a1_large_lt (h : W.Dense) :
    W.mass (ind (univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v)) <
      1 / 10 + M.e := by
  have he := M.e_pos
  have he' := M.e_le
  have hL : ∀ v ∈ univ.filter (fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v),
      v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v := fun v hv => (mem_filter.1 hv).2
  generalize univ.filter (fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v) = L at hL
  by_contra hc
  push Not at hc
  have hp : 0 < W.mass (ind L) := by linarith
  obtain ⟨c, hc'⟩ : ∃ c, c = (1 / 10 + M.e) / W.mass (ind L) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc']; exact div_nonneg (by linarith) hp.le
  have hc1 : c ≤ 1 := by rw [hc']; exact (div_le_one hp).2 hc
  have hcm : c * W.mass (ind L) = 1 / 10 + M.e := by rw [hc']; exact div_mul_cancel₀ _ hp.ne'
  have g0 : ∀ v, 0 ≤ c * ind L v := fun v => mul_nonneg hc0 (ind_nonneg _ v)
  have gm : W.mass (fun v => c * ind L v) = 1 / 10 + M.e := by rw [mass_smul, hcm]
  have h1 := M.outside h g0
    (fun v => (mul_le_of_le_one_left (ind_nonneg _ v) hc1).trans (ind_le_one _ v))
    (fun v hv => by rw [ind_of_notMem fun hvL => (hL v hvL).1 hv, mul_zero]) gm
  have h2 := W.mantel g0
  rw [gm] at h2
  have h3 : (1 / 10 - 3 / 2 * M.e) * W.mass (fun v => c * ind L v) ≤
      W.mass (fun v => c * ind L v * M.δ v) := by
    rw [← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ L
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hL v hv).2.le (g0 v)
    · simp [ind_of_notMem hv]
  rw [gm] at h3
  have h4 : M.κ = 3 / 20 * M.e - M.e ^ 2 / 2 := rfl
  rw [h4] at h1
  generalize W.mass (fun v => c * ind L v * M.δ v) = Y at h1 h3
  nlinarith

/-- (A5') The integral of `δ - r'` over the vertices with `δ > r'`. -/
private theorem a1_large_int (h : W.Dense) {L : Finset V}
    (hL : L = univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v) :
    W.mass (fun v => ind L v * (M.δ v - (1 / 10 - 3 / 2 * M.e))) <
      M.κ + 5 / 2 * M.e * W.mass (ind L) - 3 / 4 * W.mass (ind L) ^ 2 := by
  have he := M.e_pos
  have he' := M.e_le
  have hI := M.mass_I
  have hl := M.a1_large_lt h
  have hpart := M.a1_partition (r' := 1 / 10 - 3 / 2 * M.e) (by linarith)
  rw [← hL] at hl hpart
  have hB := M.maximal _ (M.a1_indep_B le_rfl)
  have hM : ∀ v ∈ univ.filter (fun v => v ∉ M.I ∧ 0 ≤ M.δ v ∧ M.δ v ≤ 1 / 10 - 3 / 2 * M.e),
      v ∉ M.I ∧ 0 ≤ M.δ v ∧ M.δ v ≤ 1 / 10 - 3 / 2 * M.e := fun v hv => (mem_filter.1 hv).2
  generalize univ.filter (fun v => v ∉ M.I ∧ 0 ≤ M.δ v ∧ M.δ v ≤ 1 / 10 - 3 / 2 * M.e) = M0
    at hpart hM
  have hL' : ∀ v ∈ L, v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v := fun v hv => by
    rw [hL] at hv; exact (mem_filter.1 hv).2
  clear hL
  have hl0 := W.mass_ind_nonneg L
  obtain ⟨k, k0, k1, kM, km, kQ⟩ := W.indep_exists_h M.I M0 M.δ
    (q := 1 / 10 + M.e - W.mass (ind L)) (by linarith) (by rw [hI]; linarith)
    (fun y hy => (hM y hy).2.1) (fun y hy => by have := (hM y hy).2.2; rw [hI]; linarith)
    (fun y _ => M.a1_nb_eq y) (by linarith)
  have h1 := M.outside h (g := fun v => ind L v + k v)
    (fun v => add_nonneg (ind_nonneg L v) (k0 v))
    (fun v => by
      by_cases hv : v ∈ L
      · rw [kM v fun hv' => absurd (hL' v hv).2 (not_lt.2 (hM v hv').2.2), add_zero]
        exact ind_le_one L v
      · rw [ind_of_notMem hv, zero_add]; exact k1 v)
    (fun v hv => by
      rw [ind_of_notMem fun hv' => (hL' v hv').1 hv, kM v fun hv' => (hM v hv').1 hv, add_zero])
    (by rw [mass_add, km]; ring)
  have h2 : W.mass (fun v => (ind L v + k v) * M.δ v) =
      W.mass (fun v => ind L v * M.δ v) + W.mass (fun v => k v * M.δ v) := by
    rw [← mass_add]; congr 1; funext v; ring
  have h3 := W.mantel (ind_nonneg L)
  have h4 := W.Q_le_mul (ind_nonneg L) k0
  have h5 : W.mass (fun v => ind L v * (M.δ v - (1 / 10 - 3 / 2 * M.e))) =
      W.mass (fun v => ind L v * M.δ v) - (1 / 10 - 3 / 2 * M.e) * W.mass (ind L) := by
    rw [← mass_smul, ← mass_sub]; congr 1; funext v; ring
  simp only [Q_add_left, Q_add_right] at h1
  rw [W.Q_comm k (ind L), h2] at h1
  rw [km] at h4
  rw [h5]
  nlinarith

/-- Lemma 3.3, first half: the vertices with large `δ`. -/
theorem large_delta (h : W.Dense) :
    W.mass (ind (univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v)) ^ 2 ≤ M.e := by
  have he := M.e_pos
  have he' := M.e_le
  have h1 := M.a1_large_int h rfl
  have h2 := M.a1_large_lt h
  have h3 : 0 ≤ W.mass (fun v => ind (univ.filter fun v => v ∉ M.I ∧
      1 / 10 - 3 / 2 * M.e < M.δ v) v * (M.δ v - (1 / 10 - 3 / 2 * M.e))) := by
    refine W.mass_nonneg fun v => ?_
    by_cases hv : v ∈ univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v
    · exact mul_nonneg (ind_nonneg _ v) (by linarith [(mem_filter.1 hv).2.2])
    · rw [ind_of_notMem hv, zero_mul]
  have h4 := W.mass_ind_nonneg (univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v)
  have h5 : M.κ = 3 / 20 * M.e - M.e ^ 2 / 2 := rfl
  rw [h5] at h1
  generalize W.mass (ind (univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v)) = l
    at h1 h2 h4 ⊢
  nlinarith

/-! #### The vertices of `I` -/

/-- The vertices outside `I` with `-t ≤ δ`. -/
private noncomputable def Ct (t : ℝ) : Finset V := univ.filter fun v => v ∉ M.I ∧ -t ≤ M.δ v

/-- The vertices outside `I` with `δ < -t`. -/
private noncomputable def Bt (t : ℝ) : Finset V := univ.filter fun v => v ∉ M.I ∧ M.δ v < -t

private theorem a1_mem_Ct {t : ℝ} {v : V} : v ∈ M.Ct t ↔ v ∉ M.I ∧ -t ≤ M.δ v := by simp [Ct]

private theorem a1_mem_Bt {t : ℝ} {v : V} : v ∈ M.Bt t ↔ v ∉ M.I ∧ M.δ v < -t := by simp [Bt]

private theorem a1_mass_Ct (t : ℝ) :
    W.mass (ind M.I) + W.mass (ind (M.Bt t)) + W.mass (ind (M.Ct t)) = 1 := by
  rw [← mass_add, ← mass_add, ← W.mass_const 1]
  congr 1; funext v
  by_cases h1 : v ∈ M.I
  · simp [ind, a1_mem_Ct, a1_mem_Bt, h1]
  · by_cases h2 : M.δ v < -t
    · have h3 : ¬ -t ≤ M.δ v := not_le.2 h2
      simp [ind, a1_mem_Ct, a1_mem_Bt, h1, h2, h3]
    · have h3 : -t ≤ M.δ v := not_lt.1 h2
      simp [ind, a1_mem_Ct, a1_mem_Bt, h1, h2, h3]

private theorem a1_mass_Bt_le {t : ℝ} (ht : 0 ≤ t) : W.mass (ind (M.Bt t)) ≤ 2 / 5 - M.e := by
  rw [← M.mass_I]; exact M.maximal _ (M.a1_indep_B ht)

private theorem a1_mass_Ct_ge {t : ℝ} (ht : 0 ≤ t) : 2 * (1 / 10 + M.e) ≤ W.mass (ind (M.Ct t)) := by
  have h1 := M.a1_mass_Ct t
  have h2 := M.a1_mass_Bt_le ht
  rw [M.mass_I] at h1
  linarith

/-- Step (i): double counting between `I` and `C`. -/
private theorem a1_identity (C : Finset V) :
    W.mass (fun i => ind M.I i * (W.nb (fun v => ind C v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind C) i))) =
    (1 / 5 - M.e / 2) * (1 / 10 + M.e) * (W.mass (ind C) - 2 * (1 / 10 + M.e)) +
      W.mass (fun v => ind C v * (M.δ v * (1 / 10 - 3 / 2 * M.e - M.δ v))) := by
  have h1 : W.Q (fun v => ind C v * M.δ v) (ind M.I) + (1 / 10 + M.e) * W.Q (ind C) (ind M.I) =
      (1 / 5 - M.e / 2) * (1 / 10 + M.e) * W.mass (ind C) +
        W.mass (fun v => ind C v * (M.δ v * (1 / 10 - 3 / 2 * M.e - M.δ v))) := by
    rw [Q_eq_mass, Q_eq_mass, ← mass_smul, ← mass_smul, ← mass_add, ← mass_add]
    congr 1; funext v
    rw [a1_nb_eq, M.mass_I]; ring
  have h2 : W.mass (fun i => ind M.I i * (W.nb (fun v => ind C v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind C) i))) =
      W.Q (ind M.I) (fun v => ind C v * M.δ v) + (1 / 10 + M.e) * W.Q (ind M.I) (ind C) -
        (1 / 10 + M.e) ^ 2 * W.mass (ind M.I) := by
    rw [Q_eq_mass, Q_eq_mass, ← mass_smul, ← mass_smul, ← mass_add, ← mass_sub]
    congr 1; funext v; ring
  rw [h2, W.Q_comm, W.Q_comm (ind M.I) (ind C), h1, M.mass_I]
  ring

private theorem a1_nb_ind_mul (C : Finset V) (f : V → ℝ) (i : V) :
    W.nb (fun v => ind C v * f v) i = W.mass (fun v => ind (W.N i ∩ C) v * f v) := by
  rw [nb_eq_mass]; congr 1; funext v; rw [ind_inter]; ring

/-- The part of a set inside a neighbourhood is independent. -/
private theorem a1_star_indep (C : Finset V) (i : V) : W.IsIndep (W.N i ∩ C) :=
  fun u hu v hv huv =>
    W.tri i u v (W.mem_N.1 (mem_inter.1 hu).1) huv (W.mem_N.1 (mem_inter.1 hv).1)

/-- Step (ii): a vertex whose neighbourhood in `C` has mass at most `r`. -/
private theorem a1_vertex (h : W.Dense) {t : ℝ} (ht : 0 ≤ t) (i : V)
    (hi : W.nb (ind (M.Ct t)) i ≤ 1 / 10 + M.e) :
    W.nb (fun v => ind (M.Ct t) v * M.δ v) i -
        (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct t)) i) ≤
      M.κ + (1 / 10 + M.e - W.nb (ind (M.Ct t)) i) * t -
        (1 / 10 + M.e - W.nb (ind (M.Ct t)) i) ^ 2 / 2 := by
  have he := M.e_pos
  have hC := M.a1_mass_Ct_ge ht
  have hCI : ∀ v ∈ M.Ct t, v ∉ M.I ∧ -t ≤ M.δ v := fun v hv => M.a1_mem_Ct.1 hv
  generalize M.Ct t = C at hi hC hCI ⊢
  have hA := a1_star_indep (W := W) C i
  have hAC : W.N i ∩ C ⊆ C := inter_subset_right
  rw [a1_nb_ind_mul]
  rw [nb_ind_eq] at hi ⊢
  generalize W.N i ∩ C = A at hi hA hAC ⊢
  obtain ⟨k, k0, k1, kC, km⟩ := a1_fill W hAC hi (by linarith : 1 / 10 + M.e ≤ W.mass (ind C))
  have h1 := M.outside h (g := fun v => ind A v + k v)
    (fun v => add_nonneg (ind_nonneg _ v) (k0 v)) k1
    (fun v hv => by
      have hvC : v ∉ C := fun hvC => (hCI v hvC).1 hv
      rw [ind_of_notMem fun h => hvC (hAC h), kC v hvC, add_zero])
    (by rw [mass_add, km]; ring)
  have h2 : W.mass (fun v => ind A v * M.δ v) - t * W.mass k ≤
      W.mass (fun v => (ind A v + k v) * M.δ v) := by
    rw [← mass_smul, ← mass_sub]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ C
    · nlinarith [mul_le_mul_of_nonneg_left (hCI v hv).2 (k0 v)]
    · rw [kC v hv, ind_of_notMem fun h => hv (hAC h)]; simp
  have h3 := W.Q_le_mul (ind_nonneg A) k0
  have h4 := W.Q_le_mul k0 k0
  simp only [Q_add_left, Q_add_right, a1_Q_self hA] at h1
  rw [W.Q_comm k (ind A)] at h1
  rw [km] at h2 h3 h4
  nlinarith

private theorem a1_delta_le (v : V) : M.δ v ≤ 1 / 5 := by
  have h1 := W.nb_ind_nonneg M.I v
  have h2 := M.e_pos
  rw [δ, M.mass_I]; linarith

/-- Lemma 3.3, second half: the integral of `δ - r'` over the vertices with `δ > r'` is at most
about `κ`. -/
theorem a1_large_int' (h : W.Dense) {L : Finset V}
    (hL : L = univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v) :
    W.mass (fun v => ind L v * (M.δ v - (1 / 10 - 3 / 2 * M.e))) ≤ 101 / 100 * M.κ := by
  have he := M.e_pos
  have he' := M.e_le
  have h1 := M.a1_large_int h hL
  have h2 : W.mass (ind L) ^ 2 ≤ M.e := by rw [hL]; exact M.large_delta h
  have h3 := W.mass_ind_nonneg L
  have h4 : M.κ = 3 / 20 * M.e - M.e ^ 2 / 2 := rfl
  have h5 : W.mass (ind L) ≤ 1 / 10 ^ 6 := by
    by_contra hc
    push Not at hc
    have h6 : (1 / 10 ^ 6 : ℝ) ^ 2 < W.mass (ind L) ^ 2 :=
      pow_lt_pow_left₀ hc (by positivity) two_ne_zero
    norm_num at h6 he'
    linarith
  have h6 : M.e * W.mass (ind L) ≤ M.e * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left h5 he.le
  have h7 : M.e ^ 2 ≤ M.e * (1 / 10 ^ 12) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left he' he.le
  have h8 := sq_nonneg (W.mass (ind L))
  linarith

/-- Step (iii): the contribution of the vertices outside `I`. -/
private theorem a1_lower (h : W.Dense) {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ) {Y : Finset V}
    (hY : ∀ v ∈ Y, v ∉ M.I ∧ θ ≤ M.δ v ∧ M.δ v ≤ 1 / 10 - 3 / 2 * M.e - θ) :
    θ * (1 / 10 - 3 / 2 * M.e - θ) * W.mass (ind Y) -
        2 / 5 * (t * (1 / 10 - 3 / 2 * M.e + t)) - 101 / 500 * M.κ ≤
      W.mass (fun v => ind (M.Ct t) v * (M.δ v * (1 / 10 - 3 / 2 * M.e - M.δ v))) := by
  have he := M.e_pos
  have he' := M.e_le
  obtain ⟨L, hL⟩ : ∃ L, L = univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v :=
    ⟨_, rfl⟩
  have h1 := M.a1_large_int' h hL
  have hL' : ∀ v, v ∈ L ↔ v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v := fun v => by rw [hL]; simp
  have h2 := M.a1_mass_Bt_le le_rfl
  obtain ⟨r', hr'⟩ : ∃ r', r' = 1 / 10 - 3 / 2 * M.e := ⟨_, rfl⟩
  have hr0 : 0 < r' := by rw [hr']; linarith
  rw [← hr'] at h1 ⊢
  simp only [← hr'] at hL' hY
  have h3 : θ * (r' - θ) * W.mass (ind Y) - t * (r' + t) * W.mass (ind (M.Bt 0)) -
      1 / 5 * W.mass (fun v => ind L v * (M.δ v - r')) ≤
      W.mass (fun v => ind (M.Ct t) v * (M.δ v * (r' - M.δ v))) := by
    rw [← mass_smul, ← mass_smul, ← mass_smul, ← mass_sub, ← mass_sub]
    refine W.mass_mono fun v => ?_
    have ht' : 0 ≤ t * (r' + t) := mul_nonneg ht (by linarith)
    by_cases hI : v ∈ M.I
    · rw [ind_of_notMem fun hv => (hY v hv).1 hI, ind_of_notMem fun hv => ((hL' v).1 hv).1 hI,
        ind_of_notMem fun hv => (M.a1_mem_Ct.1 hv).1 hI]
      have := mul_nonneg ht' (ind_nonneg (M.Bt 0) v)
      linarith
    rcases lt_or_ge (M.δ v) 0 with hd | hd
    · have hYv : v ∉ Y := fun hv => by have := (hY v hv).2.1; linarith
      have hLv : v ∉ L := fun hv => by have := ((hL' v).1 hv).2; linarith
      have hBv : v ∈ M.Bt 0 := M.a1_mem_Bt.2 ⟨hI, by linarith⟩
      rw [ind_of_notMem hYv, ind_of_notMem hLv, ind_of_mem hBv]
      by_cases hCv : v ∈ M.Ct t
      · have := (M.a1_mem_Ct.1 hCv).2
        rw [ind_of_mem hCv]
        nlinarith
      · rw [ind_of_notMem hCv]; linarith
    · have hCv : v ∈ M.Ct t := M.a1_mem_Ct.2 ⟨hI, by linarith⟩
      have hBv : v ∉ M.Bt 0 := fun hv => by have := (M.a1_mem_Bt.1 hv).2; linarith
      rw [ind_of_mem hCv, ind_of_notMem hBv]
      by_cases hLv : v ∈ L
      · have h4 := ((hL' v).1 hLv).2
        have h5 := M.a1_delta_le v
        have hYv : v ∉ Y := fun hv => by have := (hY v hv).2.2; linarith
        rw [ind_of_mem hLv, ind_of_notMem hYv]
        nlinarith
      · have h4 : M.δ v ≤ r' := not_lt.1 fun h' => hLv ((hL' v).2 ⟨hI, h'⟩)
        rw [ind_of_notMem hLv]
        by_cases hYv : v ∈ Y
        · have h5 := (hY v hYv).2
          rw [ind_of_mem hYv]
          nlinarith
        · rw [ind_of_notMem hYv]
          nlinarith
  have h4 : t * (r' + t) * W.mass (ind (M.Bt 0)) ≤ t * (r' + t) * (2 / 5) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht (by linarith))
  linarith

/-- An independent set with `|δ| ≤ θ` can be added to the vertices with `δ < -θ`. -/
private theorem a1_union_le {θ : ℝ} (hθ : 0 ≤ θ) {S : Finset V} (hS : W.IsIndep S)
    (hSδ : ∀ v ∈ S, -θ ≤ M.δ v ∧ M.δ v ≤ θ) :
    W.mass (ind (M.Bt θ)) + W.mass (ind S) ≤ 2 / 5 - M.e := by
  have hdisj : Disjoint (M.Bt θ) S := Finset.disjoint_left.2 fun v hv hvS =>
    absurd (M.a1_mem_Bt.1 hv).2 (not_lt.2 (hSδ v hvS).1)
  rw [← W.mass_ind_union hdisj, ← M.mass_I]
  refine M.maximal _ fun u hu v hv => ?_
  rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
  · exact M.a1_not_adj (by linarith [(M.a1_mem_Bt.1 hu).2, (M.a1_mem_Bt.1 hv).2])
  · exact M.a1_not_adj (by linarith [(M.a1_mem_Bt.1 hu).2, (hSδ v hv).2])
  · exact M.a1_not_adj (by linarith [(M.a1_mem_Bt.1 hv).2, (hSδ u hu).2])
  · exact hS u hu v hv

/-- Step (v): a vertex whose neighbourhood in `C_θ` has mass at least `r`. -/
private theorem a1_good (h : W.Dense) (i : V)
    (hi : 1 / 10 + M.e ≤ W.nb (ind (M.Ct (100 * M.κ))) i) :
    W.nb (fun v => ind (M.Ct (100 * M.κ)) v * max 0 (M.δ v)) i ≤ 15 * M.κ ∧
      W.nb (ind (M.Ct (100 * M.κ))) i + W.mass (ind (M.Bt (100 * M.κ))) ≤
        2 / 5 - M.e + ((1 / 10 + M.e) / 2 + 1 / 200) := by
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.a1_kappa_pos
  have hθ : 0 ≤ 100 * M.κ := by linarith
  rw [a1_nb_ind_mul]
  rw [nb_ind_eq] at hi ⊢
  have hA := a1_star_indep (W := W) (M.Ct (100 * M.κ)) i
  have hAC : ∀ v ∈ W.N i ∩ M.Ct (100 * M.κ), v ∉ M.I ∧ -(100 * M.κ) ≤ M.δ v := fun v hv =>
    M.a1_mem_Ct.1 (mem_inter.1 hv).2
  generalize W.N i ∩ M.Ct (100 * M.κ) = A at hi hA hAC ⊢
  have hAI : Disjoint A M.I := Finset.disjoint_left.2 fun v hv => (hAC v hv).1
  have hAδ : ∀ v ∈ A, -(100 * M.κ) ≤ M.δ v := fun v hv => (hAC v hv).2
  constructor
  · have h1 := M.indep_pos h hA hAI hθ hAδ hi
    nlinarith
  · have hsub : A.filter (fun v => 100 * M.κ < M.δ v) ⊆ A := filter_subset _ _
    have hS : ∀ v ∈ A.filter (fun v => 100 * M.κ < M.δ v), 100 * M.κ < M.δ v := fun v hv =>
      (mem_filter.1 hv).2
    have hS' : ∀ v ∈ A \ A.filter (fun v => 100 * M.κ < M.δ v), v ∈ A ∧ M.δ v ≤ 100 * M.κ :=
      fun v hv => ⟨(mem_sdiff.1 hv).1, not_lt.1 fun h' =>
        (mem_sdiff.1 hv).2 (mem_filter.2 ⟨(mem_sdiff.1 hv).1, h'⟩)⟩
    generalize A.filter (fun v => 100 * M.κ < M.δ v) = A' at hsub hS hS'
    have h1 : 100 * M.κ * W.mass (ind A') ≤ W.mass (fun v => ind A' v * M.δ v) := by
      rw [← mass_smul]
      refine W.mass_mono fun v => ?_
      by_cases hv : v ∈ A'
      · rw [ind_of_mem hv]; linarith [hS v hv]
      · simp [ind_of_notMem hv]
    have h2 : W.mass (ind A') ≤ (1 / 10 + M.e) / 2 + 1 / 200 := by
      rcases le_or_gt (W.mass (ind A')) (1 / 10 + M.e) with h3 | h3
      · have h4 := M.a1_indep_fill h hA hAI hsub hAδ h3 hi
        by_contra hc
        push Not at hc
        nlinarith
      · have h4 := M.a1_indep_scale h (hA.mono hsub) (hAI.mono_left hsub) h3.le
        exfalso
        nlinarith [mul_pos hκ (by linarith : 0 < W.mass (ind A'))]
    have h3 := M.a1_union_le hθ (hA.mono sdiff_subset)
      fun v hv => ⟨hAδ v (hS' v hv).1, (hS' v hv).2⟩
    rw [W.mass_ind_sdiff hsub] at h3
    linarith

private theorem a1_kappa_le : M.κ ≤ 1 / 10 ^ 12 := by
  have he := M.e_pos
  have he' := M.e_le
  have h1 : M.κ = 3 / 20 * M.e - M.e ^ 2 / 2 := rfl
  have h2 := sq_nonneg M.e
  linarith

/-- Integration over `I` of a bound that is constant. -/
private theorem a1_int_le {F : V → ℝ} {c : ℝ} (hF : ∀ i ∈ M.I, F i ≤ c) :
    W.mass (fun i => ind M.I i * F i) ≤ c * (2 / 5 - M.e) := by
  rw [← M.mass_I, ← mass_smul]
  refine W.mass_mono fun i => ?_
  by_cases hi : i ∈ M.I
  · rw [ind_of_mem hi]; linarith [hF i hi]
  · simp [ind_of_notMem hi]

/-- The product `(a/2) r` is `1/50 + κ`. -/
private theorem a1_prod : (1 / 5 - M.e / 2) * (1 / 10 + M.e) = 1 / 50 + M.κ := by
  rw [κ]; ring

/-- Step (iv), first part: if no vertex of `I` is good then `C_θ` has mass about `2r`. -/
private theorem a1_bad_Ct (h : W.Dense)
    (hall : ∀ i ∈ M.I, W.nb (ind (M.Ct (100 * M.κ))) i ≤ 1 / 10 + M.e) :
    W.mass (ind (M.Ct (100 * M.κ))) - 2 * (1 / 10 + M.e) ≤ 500 * M.κ := by
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.a1_kappa_pos
  have hκ' := M.a1_kappa_le
  have hθ : 0 ≤ 100 * M.κ := by linarith
  have h1 := M.a1_identity (M.Ct (100 * M.κ))
  have h2 := M.a1_lower h hθ le_rfl (Y := ∅) (fun v hv => absurd hv (Finset.notMem_empty v))
  have h3 := M.a1_mass_Ct_ge hθ
  have h4 := M.a1_int_le (c := M.κ + (1 / 10 + M.e) * (100 * M.κ)) (F := fun i =>
    W.nb (fun v => ind (M.Ct (100 * M.κ)) v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct (100 * M.κ))) i)) fun i hi => by
    have h5 := M.a1_vertex h hθ i (hall i hi)
    have h6 := mul_nonneg (W.nb_ind_nonneg (M.Ct (100 * M.κ)) i) hθ
    have h7 := sq_nonneg (1 / 10 + M.e - W.nb (ind (M.Ct (100 * M.κ))) i)
    linarith
  rw [h1, a1_prod] at h4
  generalize W.mass (ind (M.Ct (100 * M.κ))) = c at h3 h4 ⊢
  generalize W.mass (fun v => ind (M.Ct (100 * M.κ)) v *
    (M.δ v * (1 / 10 - 3 / 2 * M.e - M.δ v))) = y at h2 h4
  have h5 : 0 ≤ M.κ * (c - 2 * (1 / 10 + M.e)) := mul_nonneg hκ.le (by linarith)
  have h6 : 0 ≤ M.e * M.κ := mul_nonneg he.le hκ.le
  have h7 : M.e * M.κ ≤ 1 / 10 ^ 12 * M.κ := mul_le_mul_of_nonneg_right he' hκ.le
  have h8 : M.κ * M.κ ≤ 1 / 10 ^ 12 * M.κ := mul_le_mul_of_nonneg_right hκ' hκ.le
  have h9 : 0 ≤ M.e * (M.e * M.κ) := mul_nonneg he.le h6
  nlinarith

/-- Step (iv), second part: if `C_θ` has mass about `2r`, then the vertices with `|δ| ≤ θ` are
few. -/
private theorem a1_bad_Z {c : ℝ} (hc : W.mass (ind (M.Ct (100 * M.κ))) - 2 * (1 / 10 + M.e) ≤ c)
    {Z : Finset V} (hZ : ∀ v ∈ Z, -(100 * M.κ) ≤ M.δ v ∧ M.δ v ≤ 100 * M.κ) :
    19 / 100 * W.mass (ind Z) ≤ 2 / 5 * c := by
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.a1_kappa_pos
  have hκ' := M.a1_kappa_le
  have hθ : 0 ≤ 100 * M.κ := by linarith
  have h1 := M.a1_mass_Ct (100 * M.κ)
  have h2 := M.a1_mass_Ct_ge hθ
  rw [M.mass_I] at h1
  have h3 := M.a1_int_le (F := W.nb (ind Z)) (c := c) fun i _ => by
    have h4 := M.a1_union_le hθ (a1_star_indep (W := W) Z i) fun v hv => hZ v (mem_inter.1 hv).2
    rw [← nb_ind_eq] at h4
    linarith
  have h4 : 19 / 100 * W.mass (ind Z) ≤ W.mass (fun v => ind Z v * W.nb (ind M.I) v) := by
    rw [← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ Z
    · rw [ind_of_mem hv, a1_nb_eq, M.mass_I]
      linarith [(hZ v hv).2]
    · simp [ind_of_notMem hv]
  have h5 : W.mass (fun i => ind M.I i * W.nb (ind Z) i) =
      W.mass (fun v => ind Z v * W.nb (ind M.I) v) := W.Q_comm (ind M.I) (ind Z)
  have h6 : 0 ≤ c * M.e := mul_nonneg (by linarith) he.le
  linarith

/-- Step (iv), third part: the vertices with `θ ≤ δ ≤ r' - θ` have mass at most `0.07`. -/
private theorem a1_bad_Y (h : W.Dense)
    (hall : ∀ i ∈ M.I, W.nb (ind (M.Ct M.κ)) i ≤ 1 / 10 + M.e) {Y : Finset V}
    (hY : ∀ v ∈ Y, v ∉ M.I ∧ 100 * M.κ ≤ M.δ v ∧
      M.δ v ≤ 1 / 10 - 3 / 2 * M.e - 100 * M.κ) :
    W.mass (ind Y) ≤ 7 / 100 := by
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.a1_kappa_pos
  have hκ' := M.a1_kappa_le
  have h1 := M.a1_identity (M.Ct M.κ)
  have h2 := M.a1_lower h hκ.le (by linarith : 0 ≤ 100 * M.κ) hY
  have h3 := M.a1_mass_Ct_ge hκ.le
  have h4 := M.a1_int_le (c := M.κ + (1 / 10 + M.e) * M.κ) (F := fun i =>
    W.nb (fun v => ind (M.Ct M.κ) v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct M.κ)) i)) fun i hi => by
    have h5 := M.a1_vertex h hκ.le i (hall i hi)
    have h6 := mul_nonneg (W.nb_ind_nonneg (M.Ct M.κ) i) hκ.le
    have h7 := sq_nonneg (1 / 10 + M.e - W.nb (ind (M.Ct M.κ)) i)
    linarith
  rw [h1, a1_prod] at h4
  have h5 : 0 ≤ (1 / 50 + M.κ) * (W.mass (ind (M.Ct M.κ)) - 2 * (1 / 10 + M.e)) :=
    mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ M.e * M.κ := mul_nonneg he.le hκ.le
  have h7 : M.e * M.κ ≤ 1 / 10 ^ 12 * M.κ := mul_le_mul_of_nonneg_right he' hκ.le
  have h8 : M.κ * M.κ ≤ 1 / 10 ^ 12 * M.κ := mul_le_mul_of_nonneg_right hκ' hκ.le
  have h9 : 0 ≤ M.e * (M.e * M.κ) := mul_nonneg he.le h6
  have h10 : 100 * M.κ * (1 / 10 - 3 / 2 * M.e - 100 * M.κ) * W.mass (ind Y) ≤
      69 / 100 * M.κ := by nlinarith
  have h11 : 0 ≤ W.mass (ind Y) := W.mass_ind_nonneg Y
  have h12 : M.κ * (999 / 100 * W.mass (ind Y)) ≤ M.κ * (69 / 100) := by
    refine le_trans ?_ (h10.trans_eq (by ring))
    have h13 : 999 / 100 ≤ 100 * (1 / 10 - 3 / 2 * M.e - 100 * M.κ) := by linarith
    have h14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h13 h11) hκ.le
    linarith
  have h15 := le_of_mul_le_mul_left h12 hκ
  linarith

/-- Step (iv), fourth part: the neighbourhoods in `C_κ` have average mass about `r`. -/
private theorem a1_bad_int (h : W.Dense)
    (hall : ∀ i ∈ M.I, W.nb (ind (M.Ct M.κ)) i ≤ 1 / 10 + M.e) :
    1 / 25 - 3 / 10 ^ 5 ≤ W.mass (fun v => ind (M.Ct M.κ) v * W.nb (ind M.I) v) := by
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.a1_kappa_pos
  have hκ' := M.a1_kappa_le
  have h1 := M.a1_identity (M.Ct M.κ)
  have h2 := M.a1_lower h hκ.le le_rfl (Y := ∅)
    (fun v hv => absurd hv (Finset.notMem_empty v))
  have h3 := M.a1_mass_Ct_ge hκ.le
  have h4 := M.a1_int_le (c := M.κ + (1 / 10 + M.e) * M.κ - 1 / 10 ^ 4 * (1 / 10 + M.e) +
      1 / (2 * 10 ^ 8)) (F := fun i => W.nb (fun v => ind (M.Ct M.κ) v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct M.κ)) i) -
        1 / 10 ^ 4 * W.nb (ind (M.Ct M.κ)) i) fun i hi => by
    have h5 := M.a1_vertex h hκ.le i (hall i hi)
    have h6 := mul_nonneg (W.nb_ind_nonneg (M.Ct M.κ) i) hκ.le
    have h7 := sq_nonneg (1 / 10 + M.e - W.nb (ind (M.Ct M.κ)) i - 1 / 10 ^ 4)
    linarith
  have h5 : W.mass (fun i => ind M.I i * (W.nb (fun v => ind (M.Ct M.κ) v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct M.κ)) i) -
        1 / 10 ^ 4 * W.nb (ind (M.Ct M.κ)) i)) =
      W.mass (fun i => ind M.I i * (W.nb (fun v => ind (M.Ct M.κ) v * M.δ v) i -
        (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct M.κ)) i))) -
      1 / 10 ^ 4 * W.mass (fun v => ind (M.Ct M.κ) v * W.nb (ind M.I) v) := by
    rw [← Q_eq_mass, W.Q_comm (ind (M.Ct M.κ)), Q_eq_mass, ← mass_smul, ← mass_sub]
    congr 1; funext i; ring
  rw [h5, h1, a1_prod] at h4
  have h6 : 0 ≤ (1 / 50 + M.κ) * (W.mass (ind (M.Ct M.κ)) - 2 * (1 / 10 + M.e)) :=
    mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ M.e * M.κ := mul_nonneg he.le hκ.le
  have h8 : M.e * M.κ ≤ 1 / 10 ^ 12 * M.κ := mul_le_mul_of_nonneg_right he' hκ.le
  have h9 : M.κ * M.κ ≤ 1 / 10 ^ 12 * M.κ := mul_le_mul_of_nonneg_right hκ' hκ.le
  have h10 : 0 ≤ M.e * (M.e * M.κ) := mul_nonneg he.le h7
  have h11 : M.e * M.e ≤ 1 / 10 ^ 12 * M.e := mul_le_mul_of_nonneg_right he' he.le
  generalize W.mass (fun v => ind (M.Ct M.κ) v * W.nb (ind M.I) v) = q at h4 ⊢
  generalize W.mass (fun v => ind (M.Ct M.κ) v *
    (M.δ v * (1 / 10 - 3 / 2 * M.e - M.δ v))) = y at h2 h4
  generalize (1 / 50 + M.κ) * (W.mass (ind (M.Ct M.κ)) - 2 * (1 / 10 + M.e)) = x at h4 h6
  nlinarith

/-- Step (iv): some vertex of `I` is good. -/
private theorem a1_exists_good (h : W.Dense) :
    ∃ i ∈ M.I, 1 / 10 + M.e ≤ W.nb (ind (M.Ct (100 * M.κ))) i := by
  by_contra hcon
  push Not at hcon
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.a1_kappa_pos
  have hκ' := M.a1_kappa_le
  have hc := M.a1_bad_Ct h fun i hi => (hcon i hi).le
  have hsub : M.Ct M.κ ⊆ M.Ct (100 * M.κ) := fun v hv => by
    rw [a1_mem_Ct] at hv ⊢; exact ⟨hv.1, by linarith [hv.2]⟩
  have hall : ∀ i ∈ M.I, W.nb (ind (M.Ct M.κ)) i ≤ 1 / 10 + M.e := fun i hi =>
    (W.nb_ind_mono hsub i).trans (hcon i hi).le
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset V, ∀ v, v ∈ Z ↔ v ∈ M.Ct M.κ ∧ M.δ v ≤ 100 * M.κ :=
    ⟨(M.Ct M.κ).filter fun v => M.δ v ≤ 100 * M.κ, fun v => mem_filter⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V, ∀ v, v ∈ Y ↔ v ∈ M.Ct M.κ ∧ 100 * M.κ ≤ M.δ v ∧
      M.δ v ≤ 1 / 10 - 3 / 2 * M.e - 100 * M.κ :=
    ⟨(M.Ct M.κ).filter fun v => 100 * M.κ ≤ M.δ v ∧
      M.δ v ≤ 1 / 10 - 3 / 2 * M.e - 100 * M.κ, fun v => mem_filter⟩
  have h1 := M.a1_bad_Z hc (Z := Z) fun v hv =>
    ⟨by linarith [(M.a1_mem_Ct.1 ((hZ v).1 hv).1).2], ((hZ v).1 hv).2⟩
  have h2 := M.a1_bad_Y h hall (Y := Y) fun v hv =>
    ⟨(M.a1_mem_Ct.1 ((hY v).1 hv).1).1, ((hY v).1 hv).2⟩
  have h3 := M.a1_bad_int h hall
  have h4 := W.mass_ind_mono hsub
  have h5 : W.mass (fun v => ind (M.Ct M.κ) v * W.nb (ind M.I) v) ≤
      21 / 100 * W.mass (ind Z) + 1 / 5 * W.mass (ind Y) +
        (1 / 10 + M.e + 100 * M.κ) * W.mass (ind (M.Ct M.κ)) := by
    rw [← mass_smul, ← mass_smul, ← mass_smul, ← mass_add, ← mass_add]
    refine W.mass_mono fun v => ?_
    have hZ0 := ind_nonneg Z v
    have hY0 := ind_nonneg Y v
    by_cases hv : v ∈ M.Ct M.κ
    · have hv' := (M.a1_mem_Ct.1 hv).2
      rw [ind_of_mem hv, a1_nb_eq, M.mass_I]
      rcases le_or_gt (M.δ v) (100 * M.κ) with h6 | h6
      · rw [ind_of_mem ((hZ v).2 ⟨hv, h6⟩)]; linarith
      · rcases le_or_gt (M.δ v) (1 / 10 - 3 / 2 * M.e - 100 * M.κ) with h7 | h7
        · rw [ind_of_mem ((hY v).2 ⟨hv, h6.le, h7⟩)]; linarith
        · linarith
    · rw [ind_of_notMem hv]; linarith
  have h6 : (1 / 10 + M.e + 100 * M.κ) * W.mass (ind (M.Ct M.κ)) ≤
      (1 / 10 + 1 / 10 ^ 9) * (1 / 5 + 1 / 10 ^ 9) :=
    mul_le_mul (by linarith) (by linarith) (W.mass_ind_nonneg _) (by norm_num)
  norm_num at h3 h6 hκ'
  linarith

/-- The numerical part of step (vi). -/
private theorem a1_final_num {e k q x y : ℝ} (he : 0 < e) (he' : e ≤ 1 / 10 ^ 12) (hk : 0 < k)
    (hk' : k ≤ 1 / 10 ^ 12) (hq : q ≤ 2 / 5 - e) (hx : 0 ≤ x) (hx1 : x ≤ 2 / 5)
    (hw : 0 ≤ x - (1 / 10 + e) / 2 + 1 / 200)
    (hy : -(2 / 5 * (100 * k * (1 / 10 - 3 / 2 * e + 100 * k))) - 101 / 500 * k ≤ y)
    (hsum : (1 / 50 + k) * x + y ≤ (k + (1 / 10 + e) * (100 * k)) * q +
      (15 * k + (1 / 10 + e) * (x - (1 / 10 + e) / 2 + 1 / 200)) * (2 / 5 - e - q)) :
    q ≤ 437 / 2500 := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw'⟩ : ∃ w, w = x - (1 / 10 + e) / 2 + 1 / 200 := ⟨_, rfl⟩
  rw [← hw'] at hw hsum
  have hw1 : w ≤ 2 / 5 := by linarith
  have h1 : 0 ≤ k * x := mul_nonneg hk.le hx
  have h2 : 0 ≤ e * k := mul_nonneg he.le hk.le
  have h3 : k * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by norm_num at hk' ⊢; linarith) hk.le
  have h4 : (k + (1 / 10 + e) * (100 * k)) * q ≤ 12 * k * (2 / 5) := by
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    have : e * k ≤ 1 / 10 ^ 12 * k := mul_le_mul_of_nonneg_right he' hk.le
    norm_num at this ⊢
    linarith
  have h5 : (1 / 10 + e) * w ≤ 1 / 10 * w + 1 / 10 ^ 12 := by
    have : e * w ≤ 1 / 10 ^ 12 * 1 := mul_le_mul he' (by linarith) hw (by norm_num)
    linarith
  have h6 : (15 * k + (1 / 10 + e) * w) * (2 / 5 - e - q) ≤
      (15 * k + (1 / 10 * w + 1 / 10 ^ 12)) * (563 / 2500) := by
    refine mul_le_mul (by linarith) (by linarith) (by linarith) ?_
    have : (0 : ℝ) ≤ 1 / 10 ^ 12 := by positivity
    linarith
  norm_num at hk' he' h6
  nlinarith

/-- Step (vi): the bad vertices of `I` have mass at most `0.1748`. -/
private theorem a1_bad_mass (h : W.Dense) {J : Finset V}
    (hJ : ∀ i, i ∈ J ↔ i ∈ M.I ∧ W.nb (ind (M.Ct (100 * M.κ))) i < 1 / 10 + M.e) :
    W.mass (ind J) ≤ 437 / 2500 := by
  have he := M.e_pos
  have hκ := M.a1_kappa_pos
  have hθ : 0 ≤ 100 * M.κ := by linarith
  have hJI : J ⊆ M.I := fun i hi => ((hJ i).1 hi).1
  obtain ⟨i₀, -, hi₀⟩ := M.a1_exists_good h
  have h0 := M.a1_mass_Ct (100 * M.κ)
  rw [M.mass_I] at h0
  have h1 := M.a1_identity (M.Ct (100 * M.κ))
  have h2 := M.a1_lower h hθ le_rfl (Y := ∅)
    (fun v hv => absurd hv (Finset.notMem_empty v))
  have h3 := M.a1_mass_Ct_ge hθ
  have h4 := (M.a1_good h i₀ hi₀).2
  have h5 : W.mass (fun i => ind M.I i * (W.nb (fun v => ind (M.Ct (100 * M.κ)) v * M.δ v) i -
      (1 / 10 + M.e) * (1 / 10 + M.e - W.nb (ind (M.Ct (100 * M.κ))) i))) ≤
      (M.κ + (1 / 10 + M.e) * (100 * M.κ)) * W.mass (ind J) +
      (15 * M.κ + (1 / 10 + M.e) * (W.mass (ind (M.Ct (100 * M.κ))) - 2 * (1 / 10 + M.e) -
        (1 / 10 + M.e) / 2 + 1 / 200)) * W.mass (ind (M.I \ J)) := by
    rw [← mass_smul, ← mass_smul, ← mass_add]
    refine W.mass_mono fun i => ?_
    by_cases hi : i ∈ M.I
    · by_cases hiJ : i ∈ J
      · have h6 := M.a1_vertex h hθ i ((hJ i).1 hiJ).2.le
        have h7 := mul_nonneg (W.nb_ind_nonneg (M.Ct (100 * M.κ)) i) hθ
        have h8 := sq_nonneg (1 / 10 + M.e - W.nb (ind (M.Ct (100 * M.κ))) i)
        have h9 : i ∉ M.I \ J := fun h' => (mem_sdiff.1 h').2 hiJ
        rw [ind_of_mem hi, ind_of_mem hiJ, ind_of_notMem h9]
        linarith
      · obtain ⟨h6, h7⟩ := M.a1_good h i (not_lt.1 fun h' => hiJ ((hJ i).2 ⟨hi, h'⟩))
        have h8 : W.nb (fun v => ind (M.Ct (100 * M.κ)) v * M.δ v) i ≤
            W.nb (fun v => ind (M.Ct (100 * M.κ)) v * max 0 (M.δ v)) i :=
          W.nb_mono (fun v => mul_le_mul_of_nonneg_left (le_max_right _ _) (ind_nonneg _ v)) i
        have h9 : (1 / 10 + M.e) * (W.nb (ind (M.Ct (100 * M.κ))) i - (1 / 10 + M.e)) ≤
            (1 / 10 + M.e) * (W.mass (ind (M.Ct (100 * M.κ))) - 2 * (1 / 10 + M.e) -
              (1 / 10 + M.e) / 2 + 1 / 200) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [ind_of_mem hi, ind_of_notMem hiJ, ind_of_mem (mem_sdiff.2 ⟨hi, hiJ⟩)]
        linarith
    · have h6 : i ∉ J := fun h' => hi (hJI h')
      have h7 : i ∉ M.I \ J := fun h' => hi (mem_sdiff.1 h').1
      rw [ind_of_notMem hi, ind_of_notMem h6, ind_of_notMem h7]; linarith
  rw [h1, a1_prod, W.mass_ind_sdiff hJI, M.mass_I] at h5
  have h6 := W.mass_ind_mono hJI
  rw [M.mass_I] at h6
  have h7 := W.mass_ind_nonneg (M.Bt (100 * M.κ))
  exact a1_final_num he M.e_le hκ M.a1_kappa_le h6 (by linarith) (by linarith) (by linarith)
    (by linarith) h5

/-- Lemma 3.4: outside a set `J ⊆ I` of mass at most `0.1748`, the neighbourhoods of the vertices
of `I` carry little of the positive part of `δ`. -/
theorem exists_bad (h : W.Dense) : ∃ J : Finset V, J ⊆ M.I ∧ W.mass (ind J) ≤ 437 / 2500 ∧
    ∀ i ∈ M.I, i ∉ J → W.nb (fun v => if v ∉ M.I ∧ -(100 * M.κ) ≤ M.δ v then max 0 (M.δ v) else 0) i
      ≤ 15 * M.κ := by
  have hfun : (fun v => if v ∉ M.I ∧ -(100 * M.κ) ≤ M.δ v then max 0 (M.δ v) else 0) =
      fun v => ind (M.Ct (100 * M.κ)) v * max 0 (M.δ v) := by
    funext v
    by_cases hv : v ∉ M.I ∧ -(100 * M.κ) ≤ M.δ v
    · rw [ite_eq_left hv, ind_of_mem (M.a1_mem_Ct.2 hv), one_mul]
    · rw [ite_eq_right hv, ind_of_notMem fun h => hv (M.a1_mem_Ct.1 h), zero_mul]
  rw [hfun]
  refine ⟨M.I.filter fun i => W.nb (ind (M.Ct (100 * M.κ))) i < 1 / 10 + M.e, filter_subset _ _,
    M.a1_bad_mass h fun i => mem_filter, fun i hi hiJ => ?_⟩
  exact (M.a1_good h i (not_lt.1 fun h' => hiJ (mem_filter.2 ⟨hi, h'⟩))).1

end MaxI

end WG

end Erdos128
