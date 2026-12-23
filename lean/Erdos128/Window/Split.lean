import Erdos128.Window.Star

/-!
# Splittings (Lemma 5.1) and the cut inequality (Lemma 5.2)

`splitHi z i r` is the second half of the splitting of `C` at `z`: the vertices that see more than
half of `tr z` by a margin `r`, and those in the middle (within `r` of one half) that see `i`.
The vertex `i` is chosen so that few edges of `C` avoid its neighbourhood (`split_exists_i`), and
the margin `r` among `20000` levels whose windows are disjoint (`split_exists_window`).
-/

namespace Erdos128

open Finset
open scoped Classical

/-- A point lies in at most one window. -/
private theorem split_window_lt {δ t m : ℝ} (hδ : 0 < δ) {j k : ℕ} (hjk : j < k)
    (hj : (m - δ * (j + 2) ≤ t ∧ t < m - δ * (j + 1)) ∨ (m + δ * j < t ∧ t ≤ m + δ * (j + 1)))
    (hk : (m - δ * (k + 2) ≤ t ∧ t < m - δ * (k + 1)) ∨ (m + δ * k < t ∧ t ≤ m + δ * (k + 1))) :
    False := by
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have h2 : 0 ≤ δ * ((k : ℝ) - (j + 1)) := mul_nonneg hδ.le (by linarith)
  have h3 : 0 ≤ δ * (j : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg j)
  have h4 : 0 ≤ δ * (k : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg k)
  rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hk with ⟨c, d⟩ | ⟨c, d⟩ <;> nlinarith

/-- The weight `c` for which `ind P + c ind (T \ P)` has mass `min |T| m`. -/
private theorem split_weight {p t m : ℝ} (hpm : p ≤ m) :
    ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ p + c * (t - p) = min t m := by
  rcases le_or_gt t m with h | h
  · exact ⟨1, zero_le_one, le_rfl, by rw [min_eq_left h]; ring⟩
  · have h1 : 0 < t - p := by linarith
    refine ⟨(m - p) / (t - p), div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith), ?_⟩
    rw [min_eq_right h.le]; field_simp; ring

/-- `ind P + c ind (T \ P)` is at most `ind T`. -/
private theorem split_fill_le {V : Type*} {P T : Finset V} (hPT : P ⊆ T) {c : ℝ} (hc1 : c ≤ 1)
    (v : V) : ind P v + c * ind (T \ P) v ≤ ind T v := by
  by_cases hP : v ∈ P
  · rw [ind_of_mem hP, ind_of_mem (hPT hP), ind_of_notMem fun h => (mem_sdiff.1 h).2 hP]; simp
  · by_cases hT : v ∈ T
    · rw [ind_of_notMem hP, ind_of_mem hT, ind_of_mem (mem_sdiff.2 ⟨hT, hP⟩)]; linarith
    · rw [ind_of_notMem hP, ind_of_notMem hT, ind_of_notMem fun h => hT (mem_sdiff.1 h).1]; simp

namespace WG

section general

variable {V : Type*} [Fintype V] (W : WG V)

/-- Comparison of the edge form of indicators, edge by edge. -/
private theorem split_Q_ind_le {A B A' B' : Finset V}
    (h : ∀ u ∈ A, ∀ v ∈ B, W.G.Adj u v → u ∈ A' ∧ v ∈ B') :
    W.Q (ind A) (ind B) ≤ W.Q (ind A') (ind B') := by
  rw [Q_eq_sum, Q_eq_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  split_ifs with huv
  · by_cases hu : u ∈ A
    · by_cases hv : v ∈ B
      · obtain ⟨hu', hv'⟩ := h u hu v hv huv
        rw [ind_of_mem hu, ind_of_mem hv, ind_of_mem hu', ind_of_mem hv']
      · rw [ind_of_notMem hv, mul_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (W.μ_nonneg u) (ind_nonneg _ _))
          (mul_nonneg (W.μ_nonneg v) (ind_nonneg _ _))
    · rw [ind_of_notMem hu, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (W.μ_nonneg u) (ind_nonneg _ _))
        (mul_nonneg (W.μ_nonneg v) (ind_nonneg _ _))
  · exact le_rfl

/-- The edges of `C` that avoid the neighbourhood of `i`. -/
private theorem split_Q_avoid (C : Finset V) (i : V) :
    W.Q (ind (C \ W.N i)) (ind (C \ W.N i)) =
      W.Q (ind C) (ind C) - 2 * W.nb (fun v => ind C v * W.nb (ind C) v) i := by
  have h1 : ind (C \ W.N i) = fun v => ind C v - ind (C ∩ W.N i) v := by
    funext v
    rw [← sdiff_inter_self_left]
    exact ind_sdiff inter_subset_left v
  have h2 : W.Q (ind (C ∩ W.N i)) (ind (C ∩ W.N i)) = 0 :=
    W.Q_ind_eq_zero fun u hu v hv huv =>
      W.tri i u v (W.mem_N.1 (mem_inter.1 hu).2) huv (W.mem_N.1 (mem_inter.1 hv).2)
  have h3 : W.Q (ind (C ∩ W.N i)) (ind C) = W.nb (fun v => ind C v * W.nb (ind C) v) i := by
    rw [nb_eq_mass, Q_eq_mass]
    congr 1; funext v
    rw [ind_inter]; ring
  rw [h1, Q_sub_left, Q_sub_right, Q_sub_right, h2, W.Q_comm (ind C) (ind (C ∩ W.N i)), h3]
  ring

/-- The windows are disjoint, so their masses add up to at most the mass of `C`. -/
private theorem split_windows (C : Finset V) (T : V → ℝ) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ k ∈ range N, W.mass (ind (C.filter fun w =>
      (m - δ * (k + 2) ≤ T w ∧ T w < m - δ * (k + 1)) ∨
        (m + δ * k < T w ∧ T w ≤ m + δ * (k + 1)))) ≤ W.mass (ind C) := by
  rw [← mass_sum]
  refine W.mass_mono fun v => ?_
  by_cases hv : ∃ k ∈ range N, v ∈ C.filter fun w =>
      (m - δ * (k + 2) ≤ T w ∧ T w < m - δ * (k + 1)) ∨
        (m + δ * k < T w ∧ T w ≤ m + δ * (k + 1))
  · obtain ⟨k, hk, hkv⟩ := hv
    rw [sum_eq_single_of_mem k hk fun j _ hjk => ind_of_notMem fun hj => ?_, ind_of_mem hkv,
      ind_of_mem (mem_filter.1 hkv).1]
    rcases lt_or_gt_of_ne hjk with h | h
    · exact split_window_lt hδ h (mem_filter.1 hj).2 (mem_filter.1 hkv).2
    · exact split_window_lt hδ h (mem_filter.1 hkv).2 (mem_filter.1 hj).2
  · push Not at hv
    rw [sum_eq_zero fun k hk => ind_of_notMem (hv k hk)]
    exact ind_nonneg C v

/-- One of the `20000` windows has small mass. -/
private theorem split_exists_window (C : Finset V) (T : V → ℝ) (m : ℝ) {δ c : ℝ} (hδ : 0 < δ)
    (hC : W.mass (ind C) ≤ c) :
    ∃ k : ℕ, k < 20000 ∧ W.mass (ind (C.filter fun w =>
      (m - δ * (k + 2) ≤ T w ∧ T w < m - δ * (k + 1)) ∨
        (m + δ * k < T w ∧ T w ≤ m + δ * (k + 1)))) ≤ c / 20000 := by
  obtain ⟨k, hk, hk'⟩ := exists_le_of_sum_le (s := range 20000)
    (f := fun k : ℕ => W.mass (ind (C.filter fun w =>
      (m - δ * (k + 2) ≤ T w ∧ T w < m - δ * (k + 1)) ∨
        (m + δ * k < T w ∧ T w ≤ m + δ * (k + 1))))) (g := fun _ => c / 20000)
    ⟨0, mem_range.2 (by norm_num)⟩ (by
      rw [sum_const, card_range, nsmul_eq_mul]
      have := W.split_windows C T m hδ 20000
      push_cast
      linarith)
  exact ⟨k, mem_range.1 hk, hk'⟩

/-- The edges between the two windows of level `r`. -/
private theorem split_Q_windows (C : Finset V) (T : V → ℝ) {m r δ ε : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hD : W.mass (ind (C.filter fun w => (m - (r + δ) ≤ T w ∧ T w < m - r) ∨
      (m + (r - δ) < T w ∧ T w ≤ m + r))) ≤ ε) :
    2 * W.Q (ind (C.filter fun w => m - (r + δ) ≤ T w ∧ T w < m - r))
      (ind (C.filter fun w => m + (r - δ) < T w ∧ T w ≤ m + r)) ≤ ε ^ 2 / 2 := by
  have h1 := W.Q_le_mul (ind_nonneg (C.filter fun w => m - (r + δ) ≤ T w ∧ T w < m - r))
    (ind_nonneg (C.filter fun w => m + (r - δ) < T w ∧ T w ≤ m + r))
  have hdisj : Disjoint (C.filter fun w => m - (r + δ) ≤ T w ∧ T w < m - r)
      (C.filter fun w => m + (r - δ) < T w ∧ T w ≤ m + r) :=
    disjoint_filter.2 fun w _ h h' => by linarith [h.2, h'.1]
  rw [filter_or, W.mass_ind_union hdisj] at hD
  have h2 := W.mass_ind_nonneg (C.filter fun w => m - (r + δ) ≤ T w ∧ T w < m - r)
  have h3 := W.mass_ind_nonneg (C.filter fun w => m + (r - δ) < T w ∧ T w ≤ m + r)
  generalize W.mass (ind (C.filter fun w => m - (r + δ) ≤ T w ∧ T w < m - r)) = α at *
  generalize W.mass (ind (C.filter fun w => m + (r - δ) < T w ∧ T w ≤ m + r)) = β at *
  nlinarith [sq_nonneg (α - β), mul_self_le_mul_self (add_nonneg h2 h3) hD]

/-- A set `S₁` whose edges `u v` satisfy `2 m - δ ≤ T u + T v`, with `T ≤ m + r` on `S₁`, and such
that the vertices of `S₁` with `m - r ≤ T` avoid the neighbourhood of `i`, spans few edges. -/
private theorem split_Q_low {C S₁ : Finset V} (T : V → ℝ) (i : V) {m r δ η ε : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) (hsub : S₁ ⊆ C) (hlow : ∀ w ∈ S₁, T w ≤ m + r)
    (hedge : ∀ u ∈ C, ∀ v ∈ C, W.G.Adj u v → 2 * m - δ ≤ T u + T v)
    (hmid : ∀ w ∈ S₁, ¬ T w < m - r → ¬ W.G.Adj w i)
    (hi : W.Q (ind (C \ W.N i)) (ind (C \ W.N i)) ≤ η)
    (hD : W.mass (ind (C.filter fun w => (m - (r + δ) ≤ T w ∧ T w < m - r) ∨
      (m + (r - δ) < T w ∧ T w ≤ m + r))) ≤ ε) :
    W.Q (ind S₁) (ind S₁) ≤ η + ε ^ 2 / 2 := by
  have hS : ind S₁ = fun v => ind (S₁.filter fun w => T w < m - r) v +
      ind (S₁.filter fun w => ¬ T w < m - r) v := by
    funext v
    rw [← ind_union (disjoint_filter_filter_not S₁ S₁ _), filter_union_filter_not_eq]
  have hLL : W.Q (ind (S₁.filter fun w => T w < m - r))
      (ind (S₁.filter fun w => T w < m - r)) = 0 :=
    W.Q_ind_eq_zero fun u hu v hv huv => by
      have h1 := hedge u (hsub (mem_filter.1 hu).1) v (hsub (mem_filter.1 hv).1) huv
      have h2 := (mem_filter.1 hu).2
      have h3 := (mem_filter.1 hv).2
      linarith
  have hMM : W.Q (ind (S₁.filter fun w => ¬ T w < m - r))
      (ind (S₁.filter fun w => ¬ T w < m - r)) ≤ η := by
    have hM : (S₁.filter fun w => ¬ T w < m - r) ⊆ C \ W.N i := fun w hw =>
      mem_sdiff.2 ⟨hsub (mem_filter.1 hw).1, fun h =>
        hmid w (mem_filter.1 hw).1 (mem_filter.1 hw).2 (W.mem_N.1 h).symm⟩
    exact (W.Q_mono (ind_nonneg _) (ind_nonneg _) (ind_mono hM) (ind_mono hM)).trans hi
  have hLM : W.Q (ind (S₁.filter fun w => T w < m - r)) (ind (S₁.filter fun w => ¬ T w < m - r)) ≤
      W.Q (ind (C.filter fun w => m - (r + δ) ≤ T w ∧ T w < m - r))
        (ind (C.filter fun w => m + (r - δ) < T w ∧ T w ≤ m + r)) :=
    W.split_Q_ind_le fun u hu v hv huv => by
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      have h1 := hedge u (hsub hu1) v (hsub hv1) huv
      have h2 := hlow v hv1
      exact ⟨mem_filter.2 ⟨hsub hu1, by linarith, hu2⟩, mem_filter.2 ⟨hsub hv1, by linarith, h2⟩⟩
  have hW := W.split_Q_windows C T hδ hr hD
  rw [hS, Q_add_left, Q_add_right, Q_add_right, hLL,
    W.Q_comm (ind (S₁.filter fun w => ¬ T w < m - r)) (ind (S₁.filter fun w => T w < m - r))]
  linarith

end general

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

private theorem split_mass_C : W.mass (ind S.C) ≤ 6001 / 10000 := by
  have h1 := S.mass_total
  have h2 := S.mass_I
  have h3 := W.mass_ind_nonneg S.B
  have h4 := W.mass_ind_nonneg S.X
  have h5 := S.e_le
  have h6 : (1 : ℝ) / 10 ^ 20 ≤ 1 / 10000 := by norm_num
  linarith

/-- Some `i` such that few edges of `C` avoid its neighbourhood. -/
private theorem split_exists_i :
    ∃ i, W.Q (ind (S.C \ W.N i)) (ind (S.C \ W.N i)) ≤ 1 / 10 ^ 13 := by
  obtain ⟨q, hq⟩ : ∃ q, q = W.Q (ind S.C) (ind S.C) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have hq1 : q ≤ 19 / 100 := by
    have h1 := W.mantel (ind_nonneg S.C)
    have h2 := S.split_mass_C
    have h3 := W.mass_ind_nonneg S.C
    rw [← hq] at h1
    nlinarith
  have hI := S.mass_I
  have he := S.e_pos
  have he' : S.e ≤ 1 / 100 := S.e_le.trans (by norm_num)
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, g = fun v => ind S.C v * W.nb (ind S.C) v := ⟨_, rfl⟩
  have hgq : W.mass g = q := by rw [hg, hq]; rfl
  have h1 : (1 / 5 - 1 / 10 ^ 13 + S.e) * q ≤ W.Q (ind S.I) g := by
    rw [Q_comm, Q_eq_mass, ← hgq, ← mass_smul]
    refine W.mass_mono fun v => ?_
    rw [hg]
    by_cases hv : v ∈ S.C
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (S.b_ge v hv)
        (mul_nonneg (ind_nonneg _ _) (W.nb_ind_nonneg _ _))
    · simp [ind_of_notMem hv]
  have h2 : W.mass (fun i => ind S.I i * (q - 2 * W.nb g i)) =
      q * W.mass (ind S.I) - 2 * W.Q (ind S.I) g := by
    rw [Q_eq_mass, ← mass_smul, ← mass_smul, ← mass_sub]
    congr 1; funext v; ring
  obtain ⟨i, -, hi⟩ := W.exists_le_of_mass_le (w := ind S.I) (F := fun i => q - 2 * W.nb g i)
    (c := 1 / 10 ^ 13) (ind_nonneg _) (by linarith) (by rw [h2, hI]; nlinarith)
  exact ⟨i, by rw [split_Q_avoid, ← hq, ← hg]; exact hi⟩

/-- The second half of the splitting: the vertices of `C` that see more than half of `tr z` (by a
margin `r`), and those in the middle that see `i`. -/
private noncomputable def splitHi (z i : V) (r : ℝ) : Finset V :=
  S.C.filter fun w => W.mass (ind (S.tr z)) / 2 + r < W.nb (ind (S.tr z)) w ∨
    (W.mass (ind (S.tr z)) / 2 - r ≤ W.nb (ind (S.tr z)) w ∧ W.G.Adj w i)

private theorem mem_splitHi {z i w : V} {r : ℝ} : w ∈ S.splitHi z i r ↔ w ∈ S.C ∧
    (W.mass (ind (S.tr z)) / 2 + r < W.nb (ind (S.tr z)) w ∨
      (W.mass (ind (S.tr z)) / 2 - r ≤ W.nb (ind (S.tr z)) w ∧ W.G.Adj w i)) := by
  rw [splitHi, mem_filter]

private theorem splitHi_high {z i w : V} {r : ℝ} (hr : 0 ≤ r) (hw : w ∈ S.splitHi z i r) :
    W.mass (ind (S.tr z)) / 2 - r ≤ W.nb (ind (S.tr z)) w := by
  rcases (S.mem_splitHi.1 hw).2 with h | h
  · linarith
  · exact h.1

private theorem splitHi_low {z i w : V} {r : ℝ} (hw : w ∈ S.C \ S.splitHi z i r) :
    W.nb (ind (S.tr z)) w ≤ W.mass (ind (S.tr z)) / 2 + r := by
  by_contra hc
  push Not at hc
  exact (mem_sdiff.1 hw).2 (S.mem_splitHi.2 ⟨(mem_sdiff.1 hw).1, Or.inl hc⟩)

private theorem splitHi_indep {z i : V} {r : ℝ} (hr : 0 ≤ r) : W.IsIndep (S.splitHi z i r) := by
  intro u hu v hv huv
  have h1 := W.nb_add_nb_le (ind_nonneg (S.tr z)) huv
  have hu1 := S.splitHi_high hr hu
  have hv1 := S.splitHi_high hr hv
  rcases (S.mem_splitHi.1 hu).2 with hu2 | hu2
  · linarith
  · rcases (S.mem_splitHi.1 hv).2 with hv2 | hv2
    · linarith
    · exact W.tri u v i huv hv2.2 hu2.2

/-- Two adjacent vertices of `C` see together almost all of `tr z`. -/
private theorem split_edge (z : V) {u v : V} (hu : u ∈ S.C) (hv : v ∈ S.C) (huv : W.G.Adj u v) :
    W.mass (ind (S.tr z)) - 2 / 10 ^ 13 ≤ W.nb (ind (S.tr z)) u + W.nb (ind (S.tr z)) v := by
  have h1 := W.nb_add_nb_le (ind_nonneg (S.I \ S.tr z)) huv
  rw [W.nb_ind_sdiff (S.tr_subset z), W.nb_ind_sdiff (S.tr_subset z),
    W.mass_ind_sdiff (S.tr_subset z), S.mass_I] at h1
  have h2 := S.b_ge u hu
  have h3 := S.b_ge v hv
  have h4 := S.e_pos
  linarith

/-- The mass inequality of Lemma 5.1 for one half `T` of the splitting, with core `P`. -/
private theorem split_three (h : W.Dense) {P T H : Finset V} (hPT : P ⊆ T) (hT : T ⊆ S.C)
    (hQ : W.Q (ind T) (ind T) ≤ 2 * (26 / 10 ^ 11)) (hH : H ⊆ S.I)
    (hH1 : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind H)) (hH2 : W.mass (ind H) ≤ 1 / 5 + 1 / 10 ^ 13)
    (hP : W.mass (ind P) ≤ 1 / 5 + 9 / 10 ^ 13)
    (h1 : ∀ w ∈ P, 1 / 5 - 3 / 10 ^ 13 ≤ W.nb (ind (S.I \ H)) w)
    (h2 : ∀ w ∈ T, 1 / 10 - 2 / 10 ^ 13 - 4 / 10 ^ 9 ≤ W.nb (ind (S.I \ H)) w) :
    W.mass (ind P) + min (W.mass (ind T)) (3 / 10 - 1 / 10 ^ 13) ≤ 2 / 5 + 2 / 10 ^ 8 := by
  have hp0 := W.mass_ind_nonneg P
  have hpm : W.mass (ind P) ≤ 3 / 10 - 1 / 10 ^ 13 := hP.trans (by norm_num)
  obtain ⟨c, hc0, hc1, hc⟩ := split_weight (t := W.mass (ind T)) hpm
  have hu : min (W.mass (ind T)) (3 / 10 - 1 / 10 ^ 13) ≤ 3 / 10 - 1 / 10 ^ 13 := min_le_right _ _
  have hs0 : ∀ v, 0 ≤ ind P v + c * ind (T \ P) v := fun v =>
    add_nonneg (ind_nonneg P v) (mul_nonneg hc0 (ind_nonneg _ v))
  have hsT : ∀ v, ind P v + c * ind (T \ P) v ≤ ind T v := split_fill_le hPT hc1
  have hsm : W.mass (fun v => ind P v + c * ind (T \ P) v) =
      min (W.mass (ind T)) (3 / 10 - 1 / 10 ^ 13) := by
    rw [mass_add, mass_smul, W.mass_ind_sdiff hPT, hc]
  have hstar := S.star h (s := fun v => ind P v + c * ind (T \ P) v) hs0
    (fun v => (hsT v).trans (ind_le_one T v))
    (fun v hv => le_antisymm ((hsT v).trans (ind_of_notMem fun hvT => hv (hT hvT)).le) (hs0 v))
    (by rw [hsm]; exact hu) (z := 26 / 10 ^ 11) (by norm_num) (by norm_num)
    ((W.Q_mono hs0 hs0 hsT hsT).trans hQ) hH hH1 hH2
  have hlow : (1 / 5 - 3 / 10 ^ 13) * W.mass (ind P) +
      (1 / 10 - 2 / 10 ^ 13 - 4 / 10 ^ 9) * (c * (W.mass (ind T) - W.mass (ind P))) ≤
      W.mass (fun w => (ind P w + c * ind (T \ P) w) * W.nb (ind (S.I \ H)) w) := by
    rw [← W.mass_ind_sdiff hPT, ← mass_smul, ← mass_smul, ← mass_smul, ← mass_add]
    refine W.mass_mono fun v => ?_
    have h3 : (1 / 5 - 3 / 10 ^ 13) * ind P v ≤ ind P v * W.nb (ind (S.I \ H)) v := by
      by_cases hv : v ∈ P
      · rw [ind_of_mem hv, mul_one, one_mul]; exact h1 v hv
      · simp [ind_of_notMem hv]
    have h4 : (1 / 10 - 2 / 10 ^ 13 - 4 / 10 ^ 9) * (c * ind (T \ P) v) ≤
        c * ind (T \ P) v * W.nb (ind (S.I \ H)) v := by
      by_cases hv : v ∈ T \ P
      · rw [ind_of_mem hv, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_left (h2 v (mem_sdiff.1 hv).1) hc0
      · simp [ind_of_notMem hv]
    rw [add_mul]; exact add_le_add h3 h4
  have hc' : c * (W.mass (ind T) - W.mass (ind P)) =
      min (W.mass (ind T)) (3 / 10 - 1 / 10 ^ 13) - W.mass (ind P) := by linarith
  rw [hc'] at hlow
  have hfin := hlow.trans hstar
  generalize min (W.mass (ind T)) (3 / 10 - 1 / 10 ^ 13) = u at *
  generalize W.mass (ind P) = p at *
  norm_num at hfin hu hP ⊢
  linarith

/-- The first half of the splitting spans few edges. -/
private theorem splitHi_Q {z i : V} {k : ℕ} {r : ℝ} (hr : r = 2 / 10 ^ 13 * (k + 1))
    (hi : W.Q (ind (S.C \ W.N i)) (ind (S.C \ W.N i)) ≤ 1 / 10 ^ 13)
    (hD : W.mass (ind (S.C.filter fun w =>
      (W.mass (ind (S.tr z)) / 2 - 2 / 10 ^ 13 * (k + 2) ≤ W.nb (ind (S.tr z)) w ∧
        W.nb (ind (S.tr z)) w < W.mass (ind (S.tr z)) / 2 - 2 / 10 ^ 13 * (k + 1)) ∨
      (W.mass (ind (S.tr z)) / 2 + 2 / 10 ^ 13 * k < W.nb (ind (S.tr z)) w ∧
        W.nb (ind (S.tr z)) w ≤ W.mass (ind (S.tr z)) / 2 + 2 / 10 ^ 13 * (k + 1)))) ≤
      6001 / 10000 / 20000) :
    W.Q (ind (S.C \ S.splitHi z i r)) (ind (S.C \ S.splitHi z i r)) ≤ 2 * (26 / 10 ^ 11) := by
  have e1 : 2 / 10 ^ 13 * ((k : ℝ) + 2) = r + 2 / 10 ^ 13 := by rw [hr]; ring
  have e2 : 2 / 10 ^ 13 * (k : ℝ) = r - 2 / 10 ^ 13 := by rw [hr]; ring
  have hr0 : 2 / 10 ^ 13 ≤ r := by
    have : (0 : ℝ) ≤ 2 / 10 ^ 13 * k := by positivity
    linarith
  rw [← hr, e1, e2] at hD
  refine (W.split_Q_low (W.nb (ind (S.tr z))) i (by norm_num) hr0 sdiff_subset
    (fun w hw => S.splitHi_low hw) (fun u hu v hv huv => ?_) (fun w hw h1 h2 => ?_) hi hD).trans ?_
  · have := S.split_edge z hu hv huv
    linarith
  · exact (mem_sdiff.1 hw).2 (S.mem_splitHi.2 ⟨(mem_sdiff.1 hw).1, Or.inr ⟨not_lt.1 h1, h2⟩⟩)
  · norm_num

/-- The neighbours of `z` do not see the trace of `z`. -/
private theorem split_nb_K {z y : V} (hy : y ∈ S.K z) : W.nb (ind (S.tr z)) y = 0 := by
  have h1 := W.nb_add_nb_le (ind_nonneg (S.tr z)) (S.mem_K.1 hy).1
  have h2 : W.nb (ind (S.tr z)) z = W.mass (ind (S.tr z)) := by
    rw [nb_ind_eq, tr, ← inter_assoc, inter_self]
  linarith [W.nb_ind_nonneg (S.tr z) y]

/-- The vertices of `Pi z` see almost all of the trace of `z`. -/
private theorem split_nb_Pi {z y : V} (hy : y ∈ S.Pi z) :
    1 / 5 - 3 / 10 ^ 13 ≤ W.nb (ind (S.tr z)) y := by
  have h1 := (mem_filter.1 hy).2
  have h2 := S.b_ge y (S.Pi_subset z hy)
  rw [W.nb_ind_sdiff (S.tr_subset z)] at h1
  linarith [S.e_pos]

theorem exists_split (h : W.Dense) {z : V} (hz : z ∈ S.C) : Nonempty (S.Split z) := by
  obtain ⟨i, hi⟩ := S.split_exists_i
  obtain ⟨k, hk, hD⟩ := W.split_exists_window S.C (W.nb (ind (S.tr z)))
    (W.mass (ind (S.tr z)) / 2) (δ := 2 / 10 ^ 13) (by norm_num) S.split_mass_C
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 / 10 ^ 13 * (k + 1) := ⟨_, rfl⟩
  have hQ := S.splitHi_Q hr hi hD
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 4 / 10 ^ 9 := by
    have : (k : ℝ) + 1 ≤ 20000 := by exact_mod_cast hk
    rw [hr]; linarith
  -- the size of the trace of `z`
  have he := S.e_pos
  have hm1 : 1 / 5 - 1 / 10 ^ 13 + S.e ≤ W.mass (ind (S.tr z)) := by
    rw [S.mass_tr]; exact S.b_ge z hz
  have hm2 : W.mass (ind (S.tr z)) ≤ 1 / 5 + 1 / 10 ^ 13 - S.e := by
    rw [S.mass_tr]; exact S.b_le z hz
  have hlow := fun w (hw : w ∈ S.C \ S.splitHi z i r) => S.splitHi_low hw
  have hhigh := fun w (hw : w ∈ S.splitHi z i r) => S.splitHi_high hr0 hw
  have hind : W.IsIndep (S.splitHi z i r) := S.splitHi_indep hr0
  have hsub : S.splitHi z i r ⊆ S.C := filter_subset _ _
  have hK : S.K z ⊆ S.C \ S.splitHi z i r := fun y hy => by
    refine mem_sdiff.2 ⟨S.K_subset z hy, fun hy' => ?_⟩
    have h1 := hhigh y hy'
    rw [S.split_nb_K hy] at h1
    norm_num at h1 hr1 hm1
    linarith
  have hP : S.Pi z ⊆ S.splitHi z i r := fun y hy => by
    refine S.mem_splitHi.2 ⟨S.Pi_subset z hy, Or.inl ?_⟩
    have h1 := S.split_nb_Pi hy
    norm_num at h1 hr1 hm2 ⊢
    linarith
  generalize S.splitHi z i r = S₂ at *
  refine ⟨⟨S.C \ S₂, S₂, sdiff_disjoint, sdiff_union_of_subset hsub, hK, hP, hind, hQ,
    fun w hw => (hlow w hw).trans (by linarith), fun w hw => le_trans (by linarith) (hhigh w hw),
    ?_, ?_⟩⟩
  · rw [← S.mass_K]
    refine S.split_three h hK sdiff_subset hQ (S.tr_subset z) (by linarith) (by linarith)
      (by rw [S.mass_K]; exact (S.n_le h hz).trans (by norm_num)) (fun w hw => ?_) fun w hw => ?_
    · rw [W.nb_ind_sdiff (S.tr_subset z), S.split_nb_K hw]
      linarith [S.b_ge w (S.K_subset z hw)]
    · rw [W.nb_ind_sdiff (S.tr_subset z)]
      linarith [S.b_ge w (mem_sdiff.1 hw).1, hlow w hw]
  · have hI := S.mass_I
    refine S.split_three h hP hsub ?_ (H := S.I \ S.tr z) sdiff_subset
      (by rw [W.mass_ind_sdiff (S.tr_subset z)]; linarith)
      (by rw [W.mass_ind_sdiff (S.tr_subset z)]; linarith) (S.mass_Pi_le h hz) ?_ ?_
    · rw [W.Q_ind_eq_zero hind]; norm_num
    · rw [Finset.sdiff_sdiff_eq_self (S.tr_subset z)]
      exact fun w hw => S.split_nb_Pi hw
    · rw [Finset.sdiff_sdiff_eq_self (S.tr_subset z)]
      exact fun w hw => by linarith [hhigh w hw]

/-- Lemma 5.2: removing at most `1/10 - χ` from `C` leaves more than `1/50`. -/
theorem cut (h : W.Dense) {x : V → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hC : ∀ v, v ∉ S.C → x v = 0) (hm : W.mass x ≤ 1 / 10 - 2 / 10 ^ 7) :
    1 / 25 < W.Q (fun v => ind S.C v - x v) (fun v => ind S.C v - x v) := by
  have hg0 : ∀ v, 0 ≤ ind S.C v - x v := fun v => by
    by_cases hv : v ∈ S.C
    · rw [ind_of_mem hv]; linarith [h1 v]
    · rw [ind_of_notMem hv, hC v hv]; norm_num
  have hg1 : ∀ v, ind S.C v - x v ≤ 1 := fun v => by linarith [ind_le_one S.C v, h0 v]
  have hmass : W.mass (fun v => ind S.B v + (ind S.C v - x v)) =
      W.mass (ind S.B) + (W.mass (ind S.C) - W.mass x) := by
    rw [mass_add, mass_sub]
  have htot := S.mass_total
  have hI := S.mass_I
  have hX := S.mass_X
  have he := S.e_pos
  have hf := h.of_mass_ge (g := fun v => ind S.B v + (ind S.C v - x v))
    (fun v => add_nonneg (ind_nonneg S.B v) (hg0 v))
    (fun v => by
      by_cases hv : v ∈ S.B
      · have hv' : v ∉ S.C := fun h' => Finset.disjoint_left.1 S.disj_CB h' hv
        simp [ind_of_mem hv, ind_of_notMem hv', hC v hv']
      · simpa [ind_of_notMem hv] using hg1 v)
    (by rw [hmass]; linarith)
  have hBB : W.Q (ind S.B) (ind S.B) = 0 := W.Q_ind_eq_zero S.indep_B
  have hBC : W.Q (ind S.B) (fun v => ind S.C v - x v) = 0 := by
    refine W.Q_eq_zero fun u v huv => ?_
    by_cases hu : u ∈ S.B
    · right
      have hv : v ∉ S.C := fun hv => S.no_BC u hu v hv huv
      rw [ind_of_notMem hv, hC v hv, sub_zero]
    · exact Or.inl (ind_of_notMem hu)
  have hexp : W.Q (fun v => ind S.B v + (ind S.C v - x v))
      (fun v => ind S.B v + (ind S.C v - x v)) =
      W.Q (fun v => ind S.C v - x v) (fun v => ind S.C v - x v) := by
    rw [W.Q_add_left (ind S.B) (fun v => ind S.C v - x v),
      W.Q_add_right (ind S.B) (ind S.B) (fun v => ind S.C v - x v),
      W.Q_add_right (fun v => ind S.C v - x v) (ind S.B) (fun v => ind S.C v - x v),
      W.Q_comm (fun v => ind S.C v - x v) (ind S.B), hBB, hBC]
    ring
  rwa [hexp] at hf

end Setup

end WG

end Erdos128
