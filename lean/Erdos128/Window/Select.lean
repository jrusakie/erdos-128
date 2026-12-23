import Erdos128.Window.Split

/-!
# Choice of three edges of `C` (Lemmas 7.1, 7.2, 7.3 and Proposition 7.4)
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

private theorem sel_mass_C_le : W.mass (ind S.C) ≤ 3 / 5 + S.e := by
  have h1 := S.mass_total
  have h2 := S.mass_I
  have h3 := W.mass_ind_nonneg S.B
  have h4 := W.mass_ind_nonneg S.X
  linarith

/-- Removing a multiple of one half of `C`. -/
private theorem sel_half (h : W.Dense) {A A' : Finset V} (hd : Disjoint A A') (hu : A ∪ A' = S.C)
    (hQ : W.Q (ind A') (ind A') ≤ 2 * (26 / 10 ^ 11)) :
    1 / 10 - 2 / 10 ^ 7 < W.mass (ind A) ∧
      (1 / 50 - 26 / 10 ^ 11) * W.mass (ind A) ≤
        (W.mass (ind A) - (1 / 10 - 2 / 10 ^ 7)) * W.Q (ind A) (ind S.C) := by
  have hAC : A ⊆ S.C := hu ▸ subset_union_left
  have hC : ind S.C = fun v => ind A v + ind A' v := by
    rw [← hu]; exact funext (ind_union hd)
  have hs : 1 / 10 - 2 / 10 ^ 7 < W.mass (ind A) := by
    by_contra hc
    push Not at hc
    have h1 := S.cut h (x := ind A) (ind_nonneg A) (ind_le_one A)
      (fun v hv => ind_of_notMem fun hA => hv (hAC hA)) hc
    have h2 : (fun v => ind S.C v - ind A v) = ind A' := by
      rw [hC]; funext v; ring
    rw [h2] at h1
    norm_num at h1 hQ
    linarith
  refine ⟨hs, ?_⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = W.mass (ind A) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsd]; refine lt_trans ?_ hs; norm_num
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 / 10 - 2 / 10 ^ 7) / s := ⟨_, rfl⟩
  have hθs : θ * s = 1 / 10 - 2 / 10 ^ 7 := by rw [hθ]; field_simp
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by norm_num) hs0.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hs0, hsd]; exact hs.le
  have h1 := S.cut h (x := fun v => θ * ind A v) (fun v => mul_nonneg hθ0 (ind_nonneg A v))
    (fun v => (mul_le_of_le_one_left (ind_nonneg A v) hθ1).trans (ind_le_one A v))
    (fun v hv => by rw [ind_of_notMem fun hA => hv (hAC hA), mul_zero])
    (by rw [mass_smul, ← hsd, hθs])
  have h2 : (fun v => ind S.C v - θ * ind A v) = fun v => (1 - θ) * ind A v + ind A' v := by
    rw [hC]; funext v; ring
  rw [h2] at h1
  simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right] at h1
  rw [W.Q_comm (ind A') (ind A)] at h1
  have h3 : W.Q (ind A) (ind S.C) = W.Q (ind A) (ind A) + W.Q (ind A) (ind A') := by
    rw [hC, Q_add_right]
  have h4 := W.Q_nonneg (ind_nonneg A) (ind_nonneg A)
  have h5 := W.Q_nonneg (ind_nonneg A) (ind_nonneg A')
  rw [← hsd, h3]
  generalize W.Q (ind A) (ind A) = q at *
  generalize W.Q (ind A) (ind A') = r at *
  generalize W.Q (ind A') (ind A') = q' at *
  have h6 : 1 / 50 - 26 / 10 ^ 11 ≤ (1 - θ) * (q + r) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (mul_nonneg hθ0 h4),
      mul_nonneg (sub_nonneg.2 hθ1) h4]
  have h7 := mul_le_mul_of_nonneg_left h6 hs0.le
  have h8 : s * ((1 - θ) * (q + r)) = (s - θ * s) * (q + r) := by ring
  rw [h8, hθs] at h7
  linarith

/-- `∫_A n` for a subset `A` of `C`. -/
private theorem sel_Q_le {c : ℝ} (hn : ∀ w ∈ S.C, S.n w ≤ c) {A : Finset V} (hA : A ⊆ S.C) :
    W.Q (ind A) (ind S.C) ≤ c * W.mass (ind A) := by
  rw [Q_eq_mass, ← mass_smul]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ A
  · rw [ind_of_mem hv, one_mul, mul_one]; exact hn v (hA hv)
  · rw [ind_of_notMem hv, zero_mul, mul_zero]

/-- For Lemma 7.1 (a): a half of `C` has mass at least `3/10 - σ`. -/
private theorem sel_half_ge (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    {A A' : Finset V} (hd : Disjoint A A') (hu : A ∪ A' = S.C)
    (hQ : W.Q (ind A') (ind A') ≤ 2 * (26 / 10 ^ 11)) :
    3 / 10 - 421 / 10 ^ 8 ≤ W.mass (ind A) := by
  have hAC : A ⊆ S.C := hu ▸ subset_union_left
  obtain ⟨h1, h2⟩ := S.sel_half h hd hu hQ
  have h3 := S.sel_Q_le hn hAC
  have hs0 : 0 < W.mass (ind A) := lt_trans (by norm_num) h1
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1.le)
  generalize W.Q (ind A) (ind S.C) = N at *
  generalize W.mass (ind A) = s at *
  have h5 : (1 / 50 - 26 / 10 ^ 11) * s ≤
      ((s - (1 / 10 - 2 / 10 ^ 7)) * (1 / 10 + 2 / 10 ^ 6)) * s := by linarith
  have h6 := le_of_mul_le_mul_right h5 hs0
  norm_num at h6 ⊢
  linarith

/-- For Lemma 7.1 (b): one half of `C`. -/
private theorem sel_half_Q (h : W.Dense) {A A' : Finset V} (hd : Disjoint A A') (hu : A ∪ A' = S.C)
    (hQ : W.Q (ind A') (ind A') ≤ 2 * (26 / 10 ^ 11)) :
    (1 / 50 - 26 / 10 ^ 11) *
      (3 / 2 - 8 * (2 / 10 ^ 7) - 5 / 2 * (W.mass (ind A) - 3 / 10)) ≤ W.Q (ind A) (ind S.C) := by
  obtain ⟨h1, h2⟩ := S.sel_half h hd hu hQ
  generalize W.Q (ind A) (ind S.C) = N at *
  generalize W.mass (ind A) = s at *
  have h3 : (s - (1 / 10 - 2 / 10 ^ 7)) *
      (3 / 2 - 8 * (2 / 10 ^ 7) - 5 / 2 * (s - 3 / 10)) ≤ s := by
    norm_num
    nlinarith [sq_nonneg (s - 3 / 10 + 21 / 10 * (2 / 10 ^ 7))]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 / 50 - 26 / 10 ^ 11 by norm_num)
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h1)
  linarith

/-- The first half of a splitting. -/
private theorem sel_S₁_ge (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z : V}
    (P : S.Split z) : 3 / 10 - 421 / 10 ^ 8 ≤ W.mass (ind P.S₁) :=
  S.sel_half_ge h hn P.disj P.union (by rw [W.Q_ind_eq_zero P.indep₂]; norm_num)

/-- The second half of a splitting. -/
private theorem sel_S₂_ge (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z : V}
    (P : S.Split z) : 3 / 10 - 421 / 10 ^ 8 ≤ W.mass (ind P.S₂) :=
  S.sel_half_ge h hn P.disj.symm (by rw [union_comm]; exact P.union) P.Q₁

private theorem sel_S_add {z : V} (P : S.Split z) :
    W.mass (ind P.S₁) + W.mass (ind P.S₂) = W.mass (ind S.C) := by
  rw [← W.mass_ind_union P.disj, P.union]

/-- Lemma 7.1 (a): both halves of a splitting have mass about `3/10`. -/
theorem mass_split (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z : V}
    (P : S.Split z) :
    (3 / 10 - 421 / 10 ^ 8 ≤ W.mass (ind P.S₁) ∧
      W.mass (ind P.S₁) ≤ 3 / 10 + 421 / 10 ^ 8 + S.e) ∧
    (3 / 10 - 421 / 10 ^ 8 ≤ W.mass (ind P.S₂) ∧
      W.mass (ind P.S₂) ≤ 3 / 10 + 421 / 10 ^ 8 + S.e) := by
  have h1 := S.sel_S₁_ge h hn P
  have h2 := S.sel_S₂_ge h hn P
  have h3 := S.sel_S_add P
  have h4 := S.sel_mass_C_le
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

/-- Lemma 7.1 (a), second part: the side of any vertex of `C` has mass at most about `1/10`. -/
theorem mass_Pi_le_tenth (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z : V}
    (hz : z ∈ S.C) : W.mass (ind (S.Pi z)) ≤ 1 / 10 + 43 / 10 ^ 7 := by
  obtain ⟨P⟩ := S.exists_split h hz
  have h1 := P.three₂
  have h2 : 3 / 10 - 421 / 10 ^ 8 ≤ min (W.mass (ind P.S₂)) (3 / 10 - 1 / 10 ^ 13) :=
    le_min (S.sel_S₂_ge h hn P) (by norm_num)
  linarith

/-- Part of Lemma 5.2: `C` is not empty. -/
theorem sel_C_nonempty (h : W.Dense) : S.C.Nonempty := by
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  have h1 := S.cut h (x := fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ => rfl)
    (by rw [mass_const]; norm_num)
  have h2 : (fun v => ind S.C v - 0) = fun _ => (0 : ℝ) := by
    funext v; rw [hc]; simp [ind]
  rw [h2, W.Q_eq_zero fun _ _ _ => Or.inl rfl] at h1
  norm_num at h1

set_option linter.unusedVariables false in
/-- The total deficit of the degrees inside `C`. -/
theorem deficit (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    W.mass (fun w => ind S.C w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) ≤ 13 / 10 ^ 7 := by
  obtain ⟨z, hz⟩ := S.sel_C_nonempty h
  obtain ⟨P⟩ := S.exists_split h hz
  have h1 := S.sel_half_Q h P.disj P.union (by rw [W.Q_ind_eq_zero P.indep₂]; norm_num)
  have h2 := S.sel_half_Q h P.disj.symm (by rw [union_comm]; exact P.union) P.Q₁
  have h3 := S.sel_S_add P
  have h4 := S.sel_mass_C_le
  have h5 : W.mass (fun w => ind S.C w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) =
      (1 / 10 + 2 / 10 ^ 6) * W.mass (ind S.C) - W.Q (ind S.C) (ind S.C) := by
    rw [Q_eq_mass, ← mass_smul, ← mass_sub]
    congr 1; funext v; unfold n; ring
  have h6 : W.Q (ind S.C) (ind S.C) = W.Q (ind P.S₁) (ind S.C) + W.Q (ind P.S₂) (ind S.C) := by
    rw [← Q_add_left]
    refine congrArg (fun f => W.Q f (ind S.C)) (funext fun v => ?_)
    rw [← ind_union P.disj, P.union]
  have h7 := S.e_le
  rw [h5, h6]
  norm_num at h1 h2 h4 h7 ⊢
  linarith

/-- Inequality (*) for an almost independent part of `C` of mass at most `3/10 + σ + e`. -/
private theorem sel_star (h : W.Dense) {A H : Finset V} (hA : A ⊆ S.C)
    (hQ : W.Q (ind A) (ind A) ≤ 2 * (26 / 10 ^ 11)) (hm : W.mass (ind A) ≤ 3 / 10 + 422 / 10 ^ 8)
    (hH : H ⊆ S.I) (hH1 : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind H))
    (hH2 : W.mass (ind H) ≤ 1 / 5 + 1 / 10 ^ 13) :
    W.mass (fun w => ind A w * W.nb (ind (S.I \ H)) w) ≤ 1 / 25 + 1 / 10 ^ 6 := by
  rcases le_or_gt (W.mass (ind A)) (3 / 10 - 1 / 10 ^ 13) with hs | hs
  · have h1 := S.star h (s := ind A) (ind_nonneg A) (ind_le_one A)
      (fun v hv => ind_of_notMem fun h' => hv (hA h')) hs (z := 26 / 10 ^ 11) (by norm_num)
      (by norm_num) hQ hH hH1 hH2
    refine h1.trans ?_
    norm_num
  · obtain ⟨a, ha⟩ : ∃ a, a = W.mass (ind A) := ⟨_, rfl⟩
    rw [← ha] at hs hm
    have ha0 : 0 < a := lt_trans (by norm_num) hs
    obtain ⟨c, hc⟩ : ∃ c, c = (3 / 10 - 1 / 10 ^ 13) / a := ⟨_, rfl⟩
    have hca : c * a = 3 / 10 - 1 / 10 ^ 13 := by rw [hc]; field_simp
    have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by norm_num) ha0.le
    have hc1 : c ≤ 1 := by rw [hc, div_le_one ha0]; exact hs.le
    have hq0 := W.Q_nonneg (ind_nonneg A) (ind_nonneg A)
    have h1 := S.star h (s := fun v => c * ind A v) (fun v => mul_nonneg hc0 (ind_nonneg A v))
      (fun v => (mul_le_of_le_one_left (ind_nonneg A v) hc1).trans (ind_le_one A v))
      (fun v hv => by rw [ind_of_notMem fun h' => hv (hA h'), mul_zero])
      (by rw [mass_smul, ← ha, hca]) (z := 26 / 10 ^ 11) (by norm_num) (by norm_num)
      (by
        rw [Q_smul_left, Q_smul_right]
        exact ((mul_le_of_le_one_left (mul_nonneg hc0 hq0) hc1).trans
          (mul_le_of_le_one_left hq0 hc1)).trans hQ) hH hH1 hH2
    have h2 : W.mass (fun w => c * ind A w * W.nb (ind (S.I \ H)) w) =
        c * W.mass (fun w => ind A w * W.nb (ind (S.I \ H)) w) := by
      rw [← mass_smul]; congr 1; funext v; ring
    rw [h2] at h1
    generalize W.mass (fun w => ind A w * W.nb (ind (S.I \ H)) w) = J at *
    have h3 := mul_le_mul_of_nonneg_left h1 ha0.le
    have h4 : a * (c * J) = c * a * J := by ring
    rw [h4, hca] at h3
    norm_num at h3 hm ⊢
    linarith

/-- Markov's inequality, taking into account a part `A₀` of `A` on which `F` is large. -/
private theorem sel_markov {A A₀ : Finset V} (hA : A₀ ⊆ A) {F : V → ℝ} {c₀ c₁ t M : ℝ}
    (h0 : ∀ v ∈ A, c₀ ≤ F v) (h1 : ∀ v ∈ A₀, c₁ ≤ F v)
    (hM : W.mass (fun v => ind A v * F v) ≤ M) :
    t * W.mass (ind ((A \ A₀).filter fun v => t ≤ F v - c₀)) ≤
      M - c₁ * W.mass (ind A₀) - c₀ * (W.mass (ind A) - W.mass (ind A₀)) := by
  refine W.markov (F := fun v => F v - c₀)
    (fun v hv => sub_nonneg.2 (h0 v (mem_sdiff.1 hv).1)) ?_
  have h2 : W.mass (fun v => ind (A \ A₀) v * (F v - c₀)) =
      W.mass (fun v => ind A v * F v) - W.mass (fun v => ind A₀ v * F v) -
        c₀ * (W.mass (ind A) - W.mass (ind A₀)) := by
    rw [← mass_sub, ← mass_sub, ← mass_smul, ← mass_sub]
    congr 1; funext v
    rw [ind_sdiff hA]; ring
  have h3 : c₁ * W.mass (ind A₀) ≤ W.mass (fun v => ind A₀ v * F v) := by
    rw [← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ A₀
    · rw [ind_of_mem hv]; linarith [h1 v hv]
    · rw [ind_of_notMem hv]; simp
  rw [h2]
  linarith

/-- The vertices of `C` whose trace meets that of `z` in about `1/10`. -/
private noncomputable def Mid (z : V) : Finset V :=
  S.C.filter fun w => |W.nb (ind (S.tr z)) w - 1 / 10| ≤ 1 / 40

private theorem sel_nb_sdiff (z w : V) :
    W.nb (ind (S.I \ S.tr z)) w = W.nb (ind S.I) w - W.nb (ind (S.tr z)) w :=
  W.nb_ind_sdiff (S.tr_subset z) w

/-- Neighbours have disjoint traces. -/
private theorem sel_nb_tr_eq_zero {z w : V} (hw : w ∈ S.K z) : W.nb (ind (S.tr z)) w = 0 := by
  have h1 : W.G.Adj z w := (S.mem_K.1 hw).1
  rw [nb_eq_mass, ← W.mass_const 0]
  congr 1; funext u
  by_cases hu : u ∈ S.tr z
  · have h2 : u ∉ W.N w := fun h3 => W.tri z w u h1 (W.mem_N.1 h3) (S.mem_tr.1 hu).1
    rw [ind_of_notMem h2, zero_mul]
  · rw [ind_of_notMem hu, mul_zero]

/-- Lemma 7.2 on the first half. -/
private theorem sel_mid₁ (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z : V}
    (hz : z ∈ S.C) (P : S.Split z) :
    W.mass (ind ((P.S₁ \ S.K z) \ S.Mid z)) ≤
      4 * (1 / 10 + 2 / 10 ^ 6 - S.n z) + 8 / 10 ^ 5 := by
  have hSC : P.S₁ ⊆ S.C := P.union ▸ subset_union_left
  have htr := S.mass_tr z
  have hb1 := S.b_ge z hz
  have hb2 := S.b_le z hz
  have he := S.e_pos
  have he' := S.e_le
  have h1 := S.sel_S₁_ge h hn P
  have h2 := S.sel_S₂_ge h hn P
  have h3 := S.sel_S_add P
  have h4 := S.sel_mass_C_le
  have h5 : W.mass (ind P.S₁) ≤ 3 / 10 + 422 / 10 ^ 8 := by
    norm_num at h1 h2 h4 he' ⊢
    linarith
  have hJ := S.sel_star h hSC P.Q₁ h5 (S.tr_subset z) (by linarith) (by linarith)
  have hsub : (P.S₁ \ S.K z) \ S.Mid z ⊆ (P.S₁ \ S.K z).filter
      fun v => 1 / 40 ≤ W.nb (ind (S.I \ S.tr z)) v - (1 / 10 - 1 / 10 ^ 8) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
    refine mem_filter.2 ⟨hw1, ?_⟩
    have hwS := (mem_sdiff.1 hw1).1
    have hw3 := P.low w hwS
    have hw4 := S.b_ge w (hSC hwS)
    have hw5 : W.nb (ind (S.tr z)) w < 1 / 10 - 1 / 40 := by
      by_contra hc
      push Not at hc
      refine hw2 (mem_filter.2 ⟨hSC hwS, abs_le.2 ⟨by linarith, ?_⟩⟩)
      norm_num at hw3 hb2 ⊢
      linarith
    rw [sel_nb_sdiff]
    norm_num at hw4 hw5 ⊢
    linarith
  have hM := sel_markov (t := 1 / 40) (c₀ := 1 / 10 - 1 / 10 ^ 8) (c₁ := 1 / 5 - 3 / 10 ^ 13)
    P.K_sub (fun w hw => by
      have hw3 := P.low w hw
      have hw4 := S.b_ge w (hSC hw)
      rw [sel_nb_sdiff]
      norm_num at hw3 hw4 hb2 ⊢
      linarith) (fun w hw => by
      have hw4 := S.b_ge w (S.K_subset z hw)
      rw [sel_nb_sdiff, S.sel_nb_tr_eq_zero hw]
      norm_num at hw4 ⊢
      linarith) hJ
  have h6 := W.mass_ind_mono hsub
  have h7 := S.n_nonneg z
  rw [S.mass_K z] at hM
  norm_num at h1 hM h6 ⊢
  linarith

/-- Lemma 7.2 on the second half. -/
private theorem sel_mid₂ (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z y : V}
    (hz : z ∈ S.C) (hy : y ∈ S.K z) (P : S.Split z) :
    W.mass (ind ((P.S₂ \ S.Pi z) \ S.Mid z)) ≤
      4 * (1 / 10 + 2 / 10 ^ 6 - S.n y) + 8 / 10 ^ 5 := by
  have hSC : P.S₂ ⊆ S.C := P.union ▸ subset_union_right
  have htr := S.mass_tr z
  have hb1 := S.b_ge z hz
  have hb2 := S.b_le z hz
  have he := S.e_pos
  have he' := S.e_le
  have hI := S.mass_I
  have h1 := S.sel_S₁_ge h hn P
  have h2 := S.sel_S₂_ge h hn P
  have h3 := S.sel_S_add P
  have h4 := S.sel_mass_C_le
  have h5 : W.mass (ind P.S₂) ≤ 3 / 10 + 422 / 10 ^ 8 := by
    norm_num at h1 h2 h4 he' ⊢
    linarith
  have hH := W.mass_ind_sdiff (S.tr_subset z)
  have hJ := S.sel_star h hSC (by rw [W.Q_ind_eq_zero P.indep₂]; norm_num) h5
    (H := S.I \ S.tr z) sdiff_subset (by rw [hH]; linarith) (by rw [hH]; linarith)
  rw [Finset.sdiff_sdiff_eq_self (S.tr_subset z)] at hJ
  have hsub : (P.S₂ \ S.Pi z) \ S.Mid z ⊆ (P.S₂ \ S.Pi z).filter
      fun v => 1 / 40 ≤ W.nb (ind (S.tr z)) v - (1 / 10 - 1 / 10 ^ 8) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
    refine mem_filter.2 ⟨hw1, ?_⟩
    have hwS := (mem_sdiff.1 hw1).1
    have hw3 := P.high w hwS
    have hw5 : 1 / 10 + 1 / 40 < W.nb (ind (S.tr z)) w := by
      by_contra hc
      push Not at hc
      refine hw2 (mem_filter.2 ⟨hSC hwS, abs_le.2 ⟨?_, by linarith⟩⟩)
      norm_num at hw3 hb1 ⊢
      linarith
    norm_num at hw5 ⊢
    linarith
  have hM := sel_markov (t := 1 / 40) (c₀ := 1 / 10 - 1 / 10 ^ 8) (c₁ := 1 / 5 - 3 / 10 ^ 13)
    P.Pi_sub (fun w hw => by
      have hw3 := P.high w hw
      norm_num at hw3 hb1 ⊢
      linarith) (fun w hw => by
      have hw4 := S.b_ge w (S.Pi_subset z hw)
      have hw5 : W.nb (ind (S.I \ S.tr z)) w ≤ 2 / 10 ^ 13 := (mem_filter.1 hw).2
      rw [sel_nb_sdiff] at hw5
      norm_num at hw4 hw5 ⊢
      linarith) hJ
  have h6 := W.mass_ind_mono hsub
  have h7 := S.n_nonneg y
  have h8 := W.mass_ind_mono (S.K_subset_Pi hz hy)
  rw [S.mass_K y] at h8
  norm_num at h2 hM h6 ⊢
  linarith

/-- Lemma 7.2: most of `C` lies in the middle of `z`, if `z` and a neighbour have small deficit. -/
theorem sel_mid (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z y : V}
    (hz : z ∈ S.C) (hy : y ∈ S.K z) :
    W.mass (ind (S.C \ S.Mid z)) ≤ 1 / 5 +
      4 * ((1 / 10 + 2 / 10 ^ 6 - S.n z) + (1 / 10 + 2 / 10 ^ 6 - S.n y)) + 2 / 10 ^ 4 := by
  obtain ⟨P⟩ := S.exists_split h hz
  have h1 := S.sel_mid₁ h hn hz P
  have h2 := S.sel_mid₂ h hn hz hy P
  have h3 := hn z hz
  have h4 := S.mass_Pi_le_tenth h hn hz
  have hsub : S.C \ S.Mid z ⊆ (S.K z ∪ S.Pi z) ∪
      ((P.S₁ \ S.K z) \ S.Mid z ∪ (P.S₂ \ S.Pi z) \ S.Mid z) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
    rw [← P.union] at hw1
    by_cases hK : w ∈ S.K z
    · exact mem_union_left _ (mem_union_left _ hK)
    by_cases hP : w ∈ S.Pi z
    · exact mem_union_left _ (mem_union_right _ hP)
    refine mem_union_right _ ?_
    rcases mem_union.1 hw1 with hw3 | hw3
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hw3, hK⟩, hw2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hw3, hP⟩, hw2⟩)
  have h5 := W.mass_ind_mono hsub
  have h6 := W.mass_ind_union_le (S.K z ∪ S.Pi z)
    ((P.S₁ \ S.K z) \ S.Mid z ∪ (P.S₂ \ S.Pi z) \ S.Mid z)
  have h7 := W.mass_ind_union_le (S.K z) (S.Pi z)
  have h8 := W.mass_ind_union_le ((P.S₁ \ S.K z) \ S.Mid z) ((P.S₂ \ S.Pi z) \ S.Mid z)
  rw [S.mass_K z] at h7
  norm_num at h1 h2 h3 h4 ⊢
  linarith

/-! ### Averaging the deficit over the edges -/

/-- The deficit of the degrees inside `C`, extended by `0`. -/
private noncomputable def df (v : V) : ℝ := ind S.C v * (1 / 10 + 2 / 10 ^ 6 - S.n v)

private theorem df_of_mem {v : V} (hv : v ∈ S.C) : S.df v = 1 / 10 + 2 / 10 ^ 6 - S.n v := by
  unfold df; rw [ind_of_mem hv, one_mul]

private theorem df_of_notMem {v : V} (hv : v ∉ S.C) : S.df v = 0 := by
  unfold df; rw [ind_of_notMem hv, zero_mul]

private theorem df_nonneg (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) (v : V) : 0 ≤ S.df v := by
  by_cases hv : v ∈ S.C
  · rw [S.df_of_mem hv]; exact sub_nonneg.2 (hn v hv)
  · rw [S.df_of_notMem hv]

/-- The deficit summed over the edges that start in `R`. -/
private theorem sel_edges_le (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    {R : Finset V} (hR : R ⊆ S.C) :
    W.mass (fun v => ind R v * (S.n v * S.df v + W.nb S.df v)) ≤
      2 * (1 / 10 + 2 / 10 ^ 6) * (13 / 10 ^ 7) := by
  have h0 := S.df_nonneg hn
  have hD : W.mass S.df ≤ 13 / 10 ^ 7 := S.deficit h hn
  have h1 : W.mass (fun v => ind R v * (S.n v * S.df v)) ≤ (1 / 10 + 2 / 10 ^ 6) * W.mass S.df := by
    rw [← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ R
    · rw [ind_of_mem hv, one_mul]; exact mul_le_mul_of_nonneg_right (hn v (hR hv)) (h0 v)
    · rw [ind_of_notMem hv, zero_mul]; exact mul_nonneg (by norm_num) (h0 v)
  have h2 : W.mass (fun v => ind R v * W.nb S.df v) ≤ (1 / 10 + 2 / 10 ^ 6) * W.mass S.df := by
    rw [← Q_eq_mass, Q_comm, Q_eq_mass, ← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ S.C
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((W.nb_ind_mono hR v).trans (hn v hv)) (h0 v)
    · rw [S.df_of_notMem hv, zero_mul, mul_zero]
  have h3 : W.mass (fun v => ind R v * (S.n v * S.df v + W.nb S.df v)) =
      W.mass (fun v => ind R v * (S.n v * S.df v)) + W.mass (fun v => ind R v * W.nb S.df v) := by
    rw [← mass_add]; congr 1; funext v; ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 1 / 10 + 2 / 10 ^ 6 by norm_num)
  linarith

/-- The number of edges that start in `R`. -/
private theorem sel_edges_ge (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    {R : Finset V} (hR : R ⊆ S.C) :
    (1 / 10 + 2 / 10 ^ 6) * W.mass (ind R) - 13 / 10 ^ 7 ≤ W.mass (fun v => ind R v * S.n v) := by
  have h0 := S.df_nonneg hn
  have hD : W.mass S.df ≤ 13 / 10 ^ 7 := S.deficit h hn
  have h1 : W.mass (fun v => (1 / 10 + 2 / 10 ^ 6) * ind R v - S.df v) ≤
      W.mass (fun v => ind R v * S.n v) := by
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ R
    · rw [ind_of_mem hv, S.df_of_mem (hR hv)]; linarith
    · rw [ind_of_notMem hv]; linarith [h0 v]
  rw [mass_sub, mass_smul] at h1
  linarith

/-- Some neighbour of `z` in `C` has at most the average deficit. -/
private theorem sel_neighbour (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z : V} {c : ℝ}
    (hz : 0 < S.n z) (hc : W.nb S.df z / S.n z ≤ c) : ∃ y ∈ S.K z, S.df y ≤ c := by
  obtain ⟨y, hy, hyc⟩ := W.exists_le_of_mass_le (w := ind (S.K z)) (F := S.df) (c := c)
    (ind_nonneg _) (by rw [S.mass_K]; exact hz) (by
      have h1 : W.mass (fun v => ind (S.K z) v * S.df v) ≤ W.nb S.df z := by
        rw [nb_eq_mass]
        exact W.mass_mono fun v =>
          mul_le_mul_of_nonneg_right (ind_mono inter_subset_left v) (S.df_nonneg hn v)
      rw [S.mass_K]
      exact h1.trans ((div_le_iff₀ hz).1 hc))
  refine ⟨y, ?_, hyc⟩
  by_contra hyK
  rw [ind_of_notMem hyK] at hy
  exact lt_irrefl _ hy

/-- Lemma 7.3: some edge that starts in `R` has a small total deficit. -/
theorem sel_edge (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    {R : Finset V} (hR : R ⊆ S.C) {r : ℝ} (hr : 19 / 100 ≤ r) (hrR : r ≤ W.mass (ind R)) :
    ∃ z ∈ R, ∃ y ∈ S.K z, S.df z + S.df y ≤ 202 / 100 * (13 / 10 ^ 7) / r := by
  have h0 := S.df_nonneg hn
  have hr0 : 0 < r := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = 202 / 100 * (13 / 10 ^ 7) / r := ⟨_, rfl⟩
  have hmr : m * r = 202 / 100 * (13 / 10 ^ 7) := by rw [hm]; field_simp
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hm1 : m ≤ 1 / 10 ^ 4 := by
    rw [hm, div_le_iff₀ hr0]; norm_num; linarith
  rw [← hm]
  have h1 := S.sel_edges_le h hn hR
  have h2 := S.sel_edges_ge h hn hR
  have hw : ∀ v, 0 ≤ ind R v * S.n v := fun v => mul_nonneg (ind_nonneg R v) (S.n_nonneg v)
  have hw0 : 0 < W.mass (fun v => ind R v * S.n v) := by
    refine lt_of_lt_of_le ?_ h2
    norm_num; linarith
  -- the average over the starting points
  obtain ⟨z, hz, hzm⟩ := W.exists_le_of_mass_le (w := fun v => ind R v * S.n v)
    (F := fun v => S.df v + W.nb S.df v / S.n v) (c := m) hw hw0 (by
      have h3 : W.mass (fun v => ind R v * S.n v * (S.df v + W.nb S.df v / S.n v)) ≤
          W.mass (fun v => ind R v * (S.n v * S.df v + W.nb S.df v)) := by
        refine W.mass_mono fun v => ?_
        rcases (S.n_nonneg v).eq_or_lt with hv | hv
        · rw [← hv]; simp only [mul_zero, zero_mul, zero_add]
          exact mul_nonneg (ind_nonneg R v) (W.nb_nonneg h0 v)
        · refine le_of_eq ?_
          field_simp
      have h4 : m * ((1 / 10 + 2 / 10 ^ 6) * r - 13 / 10 ^ 7) ≤
          m * W.mass (fun v => ind R v * S.n v) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) hm0
        have := mul_le_mul_of_nonneg_left hrR (show (0 : ℝ) ≤ 1 / 10 + 2 / 10 ^ 6 by norm_num)
        linarith
      have h5 : m * ((1 / 10 + 2 / 10 ^ 6) * r - 13 / 10 ^ 7) =
          (1 / 10 + 2 / 10 ^ 6) * (m * r) - 13 / 10 ^ 7 * m := by ring
      rw [h5, hmr] at h4
      refine h3.trans (h1.trans (le_trans ?_ h4))
      norm_num at hm1 ⊢
      linarith)
  have hzR : z ∈ R := by
    by_contra hc
    rw [ind_of_notMem hc, zero_mul] at hz
    exact lt_irrefl _ hz
  have hzn : 0 < S.n z := by rwa [ind_of_mem hzR, one_mul] at hz
  obtain ⟨y, hyK, hy⟩ := S.sel_neighbour hn hzn (c := m - S.df z) (by linarith)
  exact ⟨z, hzR, y, hyK, by linarith⟩

/-! ### The choice -/

private theorem sel_mass_C_ge (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    3 / 5 - 842 / 10 ^ 8 ≤ W.mass (ind S.C) := by
  obtain ⟨z, hz⟩ := S.sel_C_nonempty h
  obtain ⟨P⟩ := S.exists_split h hz
  have h1 := S.sel_S₁_ge h hn P
  have h2 := S.sel_S₂_ge h hn P
  have h3 := S.sel_S_add P
  norm_num at h1 h2 ⊢
  linarith

/-- The trace of `a` seen from `b` is the trace of `b` seen from `a`. -/
private theorem sel_nb_tr_comm (a b : V) :
    W.nb (ind (S.tr a)) b = W.nb (ind (S.tr b)) a := by
  rw [nb_ind_eq, nb_ind_eq]
  unfold tr
  rw [inter_left_comm]

private theorem Mid_subset (z : V) : S.Mid z ⊆ S.C := filter_subset _ _

private theorem sel_Mid_abs {z w : V} (hw : w ∈ S.Mid z) :
    |W.nb (ind (S.tr z)) w - 1 / 10| ≤ 1 / 40 := (mem_filter.1 hw).2

/-- The deficit of an edge controls the vertices outside the middle of its starting point. -/
private theorem sel_mid' (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) {z y : V}
    (hz : z ∈ S.C) (hy : y ∈ S.K z) :
    W.mass (ind (S.C \ S.Mid z)) ≤ 1 / 5 + 4 * (S.df z + S.df y) + 2 / 10 ^ 4 := by
  rw [S.df_of_mem hz, S.df_of_mem (S.K_subset z hy)]
  exact S.sel_mid h hn hz hy

/-- Three vertices of `C`, pairwise in each other's middle, with neighbours of small deficit. -/
private theorem sel_three (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    ∃ z₀ ∈ S.C, ∃ z₁ ∈ S.Mid z₀, ∃ z₂ ∈ S.Mid z₀ ∩ S.Mid z₁,
      ∃ y₀ ∈ S.K z₀, ∃ y₁ ∈ S.K z₁, ∃ y₂ ∈ S.K z₂,
        S.df z₀ + S.df y₀ + (S.df z₁ + S.df y₁) + (S.df z₂ + S.df y₂) ≤ 25 / 10 ^ 6 := by
  have hC := S.sel_mass_C_ge h hn
  -- the first edge
  obtain ⟨z₀, hz₀, y₀, hy₀, hd₀⟩ := S.sel_edge h hn (R := S.C) Subset.rfl (r := 5999 / 10000)
    (by norm_num) (le_trans (by norm_num) hC)
  have hM₀ := S.sel_mid' h hn hz₀ hy₀
  have h₀ := W.mass_ind_sdiff (S.Mid_subset z₀)
  have hR₁ : 3997 / 10000 ≤ W.mass (ind (S.Mid z₀)) := by
    norm_num at hC hd₀ hM₀ ⊢
    linarith
  -- the second edge
  obtain ⟨z₁, hz₁, y₁, hy₁, hd₁⟩ := S.sel_edge h hn (S.Mid_subset z₀) (by norm_num) hR₁
  have hM₁ := S.sel_mid' h hn (S.Mid_subset z₀ hz₁) hy₁
  have h₁ := W.mass_ind_sdiff (inter_subset_left.trans (S.Mid_subset z₀) :
    S.Mid z₀ ∩ S.Mid z₁ ⊆ S.C)
  have h₂ := W.mass_ind_union_le (S.C \ S.Mid z₀) (S.C \ S.Mid z₁)
  rw [← Finset.sdiff_inter_distrib_right] at h₂
  have hR₂ : 1995 / 10000 ≤ W.mass (ind (S.Mid z₀ ∩ S.Mid z₁)) := by
    norm_num at hC hd₀ hd₁ hM₀ hM₁ ⊢
    linarith
  -- the third edge
  obtain ⟨z₂, hz₂, y₂, hy₂, hd₂⟩ := S.sel_edge h hn
    (inter_subset_left.trans (S.Mid_subset z₀) : S.Mid z₀ ∩ S.Mid z₁ ⊆ S.C) (by norm_num) hR₂
  refine ⟨z₀, hz₀, z₁, hz₁, z₂, hz₂, y₀, hy₀, y₁, hy₁, y₂, hy₂, ?_⟩
  norm_num at hd₀ hd₁ hd₂ ⊢
  linarith

theorem select (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    ∃ z y : Fin 3 → V, (∀ j, z j ∈ S.C) ∧ (∀ j, y j ∈ S.K (z j)) ∧
      (∀ j k, j ≠ k → |W.nb (ind (S.tr (z j))) (z k) - 1 / 10| ≤ 1 / 40) ∧
      ∑ j, ((1 / 10 + 2 / 10 ^ 6 - S.n (z j)) + (1 / 10 + 2 / 10 ^ 6 - S.n (y j))) ≤
        25 / 10 ^ 6 := by
  obtain ⟨z₀, hz₀, z₁, hz₁, z₂, hz₂, y₀, hy₀, y₁, hy₁, y₂, hy₂, hd⟩ := S.sel_three h hn
  obtain ⟨hz₂₀, hz₂₁⟩ := mem_inter.1 hz₂
  have hC₁ := S.Mid_subset z₀ hz₁
  have hC₂ := S.Mid_subset z₀ hz₂₀
  have h01 := S.sel_Mid_abs hz₁
  have h02 := S.sel_Mid_abs hz₂₀
  have h12 := S.sel_Mid_abs hz₂₁
  have h10 := h01
  have h20 := h02
  have h21 := h12
  rw [S.sel_nb_tr_comm] at h10 h20 h21
  refine ⟨![z₀, z₁, z₂], ![y₀, y₁, y₂], ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact hz₀
    · exact hC₁
    · exact hC₂
  · intro j; fin_cases j
    · exact hy₀
    · exact hy₁
    · exact hy₂
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact h01
    · exact h02
    · exact h10
    · exact absurd rfl hjk
    · exact h12
    · exact h20
    · exact h21
    · exact absurd rfl hjk
  · rw [S.df_of_mem hz₀, S.df_of_mem hC₁, S.df_of_mem hC₂, S.df_of_mem (S.K_subset _ hy₀),
      S.df_of_mem (S.K_subset _ hy₁), S.df_of_mem (S.K_subset _ hy₂)] at hd
    rw [Fin.sum_univ_three]
    exact hd

end Setup

end WG

end Erdos128
