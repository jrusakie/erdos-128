import Erdos128.Window.PartA1

/-!
# Section 3, second half: `δ` is almost nonpositive (Proposition 3.1)

Let `J ⊆ I` be the exceptional set of `exists_bad` and `θ = 40000 κ`.  A vertex outside `I` with
`δ > 0` has large `δ` (`large_delta`), or sees a set of mass at least `1/400` of `I \ J`
(`partA2_mass_delta_seen`), or has a large trace on `J`.  The vertices of the last kind lie in an
independent set `T` (`partA2_exists_T`): it consists of the vertices whose trace on `J` is larger
than one half of `J`, or about one half of `J` and which are adjacent to a suitable `i ∈ I`.  The
rest of the vertices with `δ ≤ θ` spans few edges, hence is small, so `T` is large and `indep_pos`
applies to it.
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

section aux

variable {V : Type*} [Fintype V] (W : WG V)

/-- Comparison of edge forms along the edges. -/
private theorem partA2_Q_le_add {f g f₁ g₁ f₂ g₂ : V → ℝ}
    (h : ∀ u v, W.G.Adj u v → f u * g v ≤ f₁ u * g₁ v + f₂ u * g₂ v) :
    W.Q f g ≤ W.Q f₁ g₁ + W.Q f₂ g₂ := by
  rw [Q_eq_sum, Q_eq_sum, Q_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hvu
  · have h1 := mul_le_mul_of_nonneg_left (h v u hvu) (mul_nonneg (W.μ_nonneg v) (W.μ_nonneg u))
    calc W.μ v * f v * (W.μ u * g u) = W.μ v * W.μ u * (f v * g u) := by ring
      _ ≤ W.μ v * W.μ u * (f₁ v * g₁ u + f₂ v * g₂ u) := h1
      _ = _ := by ring
  · simp

/-- Among five windows around `c ± k/1000` one has small mass. -/
private theorem partA2_exists_window (O : Finset V) (g : V → ℝ) (c : ℝ) {t : ℝ} (ht : t ≤ 1 / 4000)
    (hO : W.mass (ind O) ≤ 6005 / 10000) :
    ∃ w : ℝ, 1 / 1000 ≤ w ∧ w ≤ 5 / 1000 ∧
      W.mass (ind (O.filter fun v => |(|g v - c| - w)| ≤ t)) ≤ 1201 / 10000 := by
  by_contra hc
  push Not at hc
  have h1 := hc (1 / 1000) (by norm_num) (by norm_num)
  have h2 := hc (2 / 1000) (by norm_num) (by norm_num)
  have h3 := hc (3 / 1000) (by norm_num) (by norm_num)
  have h4 := hc (4 / 1000) (by norm_num) (by norm_num)
  have h5 := hc (5 / 1000) (by norm_num) (by norm_num)
  have h6 : W.mass (ind (O.filter fun v => |(|g v - c| - 1 / 1000)| ≤ t)) +
      W.mass (ind (O.filter fun v => |(|g v - c| - 2 / 1000)| ≤ t)) +
      W.mass (ind (O.filter fun v => |(|g v - c| - 3 / 1000)| ≤ t)) +
      W.mass (ind (O.filter fun v => |(|g v - c| - 4 / 1000)| ≤ t)) +
      W.mass (ind (O.filter fun v => |(|g v - c| - 5 / 1000)| ≤ t)) ≤ W.mass (ind O) := by
    rw [← mass_add, ← mass_add, ← mass_add, ← mass_add]
    refine W.mass_mono fun v => ?_
    simp only [ind, mem_filter]
    by_cases hv : v ∈ O
    · simp only [hv, true_and, ite_true]
      generalize |g v - c| = s
      have e : ∀ a b : ℝ, a + 1 / 1000 ≤ b → |s - a| ≤ t → ¬ |s - b| ≤ t := by
        intro a b hab h1 h2
        rw [abs_le] at h1 h2
        linarith [h1.1, h1.2, h2.1, h2.2]
      by_cases p1 : |s - 1 / 1000| ≤ t
      · rw [ite_eq_left p1, ite_eq_right (e _ _ (by norm_num) p1),
          ite_eq_right (e _ _ (by norm_num) p1), ite_eq_right (e _ _ (by norm_num) p1),
          ite_eq_right (e _ _ (by norm_num) p1)]
        norm_num
      by_cases p2 : |s - 2 / 1000| ≤ t
      · rw [ite_eq_right p1, ite_eq_left p2, ite_eq_right (e _ _ (by norm_num) p2),
          ite_eq_right (e _ _ (by norm_num) p2), ite_eq_right (e _ _ (by norm_num) p2)]
        norm_num
      by_cases p3 : |s - 3 / 1000| ≤ t
      · rw [ite_eq_right p1, ite_eq_right p2, ite_eq_left p3,
          ite_eq_right (e _ _ (by norm_num) p3), ite_eq_right (e _ _ (by norm_num) p3)]
        norm_num
      by_cases p4 : |s - 4 / 1000| ≤ t
      · rw [ite_eq_right p1, ite_eq_right p2, ite_eq_right p3, ite_eq_left p4,
          ite_eq_right (e _ _ (by norm_num) p4)]
        norm_num
      rw [ite_eq_right p1, ite_eq_right p2, ite_eq_right p3, ite_eq_right p4]
      split_ifs <;> norm_num
    · simp [hv]
  linarith

/-- A set in which each vertex sees more than half of `J`, or about half of it together with `i`. -/
private theorem partA2_indep_of_traces {J T : Finset V} {i : V} {w : ℝ} (hw : 0 ≤ w)
    (hT : ∀ v ∈ T, W.mass (ind J) / 2 + w < W.nb (ind J) v ∨
      (|W.nb (ind J) v - W.mass (ind J) / 2| ≤ w ∧ W.G.Adj i v)) : W.IsIndep T := by
  intro u hu v hv huv
  have h1 := W.nb_add_nb_le (ind_nonneg J) huv
  rcases hT u hu with h2 | ⟨h2, h2'⟩ <;> rcases hT v hv with h3 | ⟨h3, h3'⟩
  · linarith
  · rw [abs_le] at h3; linarith
  · rw [abs_le] at h2; linarith
  · exact W.tri i u v h2' huv h3'

/-- Removing the neighbourhood of `i` from a set. -/
private theorem partA2_Q_filter (R : Finset V) (i : V) :
    W.Q (ind (R.filter fun v => ¬ W.G.Adj i v)) (ind (R.filter fun v => ¬ W.G.Adj i v)) =
      W.Q (ind R) (ind R) - 2 * W.nb (fun v => ind R v * W.nb (ind R) v) i := by
  have h1 : (R.filter fun v => ¬ W.G.Adj i v) = R \ (W.N i ∩ R) := by
    ext v; simp only [mem_filter, mem_sdiff, mem_inter, mem_N]; tauto
  have h2 : W.Q (ind (W.N i ∩ R)) (ind (W.N i ∩ R)) = 0 :=
    W.Q_ind_eq_zero fun u hu v hv huv =>
      W.tri i u v (W.mem_N.1 (mem_inter.1 hu).1) huv (W.mem_N.1 (mem_inter.1 hv).1)
  have h3 : W.Q (ind (W.N i ∩ R)) (ind R) = W.nb (fun v => ind R v * W.nb (ind R) v) i := by
    rw [nb_eq_mass, Q_ind_ind]
    congr 1; funext v
    rw [ind_inter]; ring
  have h4 : ind (R \ (W.N i ∩ R)) = fun v => ind R v - ind (W.N i ∩ R) v :=
    funext (ind_sdiff inter_subset_right)
  rw [h1, h4, Q_sub_left, Q_sub_right, Q_sub_right, h2, W.Q_comm (ind R) (ind (W.N i ∩ R)), h3]
  ring

/-- Subadditivity for a cover by three sets. -/
private theorem partA2_mass_le_three {A B C D : Finset V} (h : ∀ v ∈ A, v ∈ B ∨ v ∈ C ∨ v ∈ D) :
    W.mass (ind A) ≤ W.mass (ind B) + W.mass (ind C) + W.mass (ind D) := by
  have h1 : A ⊆ B ∪ (C ∪ D) := fun v hv => by simpa [mem_union] using h v hv
  linarith [W.mass_ind_mono h1, W.mass_ind_union_le B (C ∪ D), W.mass_ind_union_le C D]

/-- Subadditivity for a cover by four sets. -/
private theorem partA2_mass_le_four {A B C D E : Finset V}
    (h : ∀ v ∈ A, v ∈ B ∨ v ∈ C ∨ v ∈ D ∨ v ∈ E) :
    W.mass (ind A) ≤ W.mass (ind B) + W.mass (ind C) + W.mass (ind D) + W.mass (ind E) := by
  have h1 : A ⊆ B ∪ (C ∪ (D ∪ E)) := fun v hv => by simpa [mem_union] using h v hv
  linarith [W.mass_ind_mono h1, W.mass_ind_union_le B (C ∪ (D ∪ E)),
    W.mass_ind_union_le C (D ∪ E), W.mass_ind_union_le D E]

end aux

namespace MaxI

variable {V : Type*} [Fintype V] {W : WG V} (M : W.MaxI)

private theorem partA2_kappa_pos : 0 < M.κ := by
  have h1 := M.e_pos
  have h2 := M.e_le
  unfold κ
  nlinarith

private theorem partA2_kappa_le : M.κ ≤ 3 / 20 * M.e := by
  unfold κ
  linarith [sq_nonneg M.e]

private theorem partA2_nb_I (v : V) : W.nb (ind M.I) v = W.mass (ind M.I) / 2 - M.δ v := by
  unfold δ; ring

/-- Adjacent vertices have disjoint traces on `I`. -/
private theorem partA2_delta_add_nonneg {u v : V} (huv : W.G.Adj u v) : 0 ≤ M.δ u + M.δ v := by
  have h1 := W.nb_add_nb_le (ind_nonneg M.I) huv
  rw [M.partA2_nb_I, M.partA2_nb_I] at h1
  linarith

/-- The traces of adjacent vertices cover `J ⊆ I` up to `δ u + δ v`. -/
private theorem partA2_traces_cover {J : Finset V} (hJ : J ⊆ M.I) {u v : V} (huv : W.G.Adj u v) :
    W.mass (ind J) - (M.δ u + M.δ v) ≤ W.nb (ind J) u + W.nb (ind J) v := by
  have h1 := W.nb_add_nb_le (ind_nonneg (M.I \ J)) huv
  rw [W.nb_ind_sdiff hJ, W.nb_ind_sdiff hJ, W.mass_ind_sdiff hJ, M.partA2_nb_I, M.partA2_nb_I] at h1
  linarith

/-- The mass outside `I`. -/
private theorem partA2_mass_compl : W.mass (ind (univ.filter fun v => v ∉ M.I)) = 3 / 5 + M.e := by
  have h1 : (univ.filter fun v => v ∉ M.I) = univ \ M.I := by ext v; simp
  rw [h1, W.mass_ind_sdiff (subset_univ _), mass_ind_univ, M.mass_I]
  ring

/-- Some vertex `i` of `I` sees an end of almost every edge of an almost balanced part. -/
private theorem partA2_exists_few_missed {θ : ℝ} (hθ : 0 ≤ θ) (R : Finset V)
    (hR : ∀ v ∈ R, M.δ v ≤ θ) :
    ∃ i ∈ M.I, W.Q (ind (R.filter fun v => ¬ W.G.Adj i v))
      (ind (R.filter fun v => ¬ W.G.Adj i v)) ≤ 3 * θ := by
  have ha := M.mass_I
  have he := M.e_le
  have h1 : W.mass (fun i => ind M.I i * W.Q (ind (R.filter fun v => ¬ W.G.Adj i v))
      (ind (R.filter fun v => ¬ W.G.Adj i v))) =
      W.mass (fun v => ind R v * W.nb (ind R) v * (2 * M.δ v)) := by
    simp only [W.partA2_Q_filter]
    have h2 : W.mass (fun i => ind M.I i * (W.Q (ind R) (ind R) -
        2 * W.nb (fun v => ind R v * W.nb (ind R) v) i)) =
        W.mass (ind M.I) * W.Q (ind R) (ind R) -
          2 * W.Q (ind M.I) (fun v => ind R v * W.nb (ind R) v) := by
      rw [Q_eq_mass (W := W) (ind M.I), mul_comm (W.mass (ind M.I)), ← mass_smul, ← mass_smul,
        ← mass_sub]
      congr 1; funext v; ring
    rw [h2, W.Q_comm (ind M.I), Q_eq_mass, Q_eq_mass, ← mass_smul, ← mass_smul, ← mass_sub]
    congr 1; funext v
    rw [M.partA2_nb_I]; ring
  have h3 : W.mass (fun v => ind R v * W.nb (ind R) v * (2 * M.δ v)) ≤
      2 * θ * W.Q (ind R) (ind R) := by
    rw [Q_eq_mass, ← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ R
    · have := mul_nonneg (ind_nonneg R v) (W.nb_ind_nonneg R v)
      nlinarith [hR v hv]
    · simp [ind_of_notMem hv]
  have h4 : W.Q (ind R) (ind R) ≤ 1 / 2 := by
    have h5 := W.mantel (ind_nonneg R)
    have h6 := W.mass_ind_le_one R
    have h7 := W.mass_ind_nonneg R
    nlinarith
  obtain ⟨i, hi, hi'⟩ := W.exists_le_of_mass_le (w := ind M.I) (c := 3 * θ)
    (F := fun i => W.Q (ind (R.filter fun v => ¬ W.G.Adj i v))
      (ind (R.filter fun v => ¬ W.G.Adj i v))) (ind_nonneg _) (by rw [ha]; linarith)
    (by rw [h1, ha]; nlinarith)
  refine ⟨i, ?_, hi'⟩
  by_contra hc
  rw [ind_of_notMem hc] at hi
  exact lt_irrefl _ hi

/-- Step 1: the vertices that see enough of `I \ J` carry little of `δ`. -/
private theorem partA2_mass_delta_seen {J Y : Finset V}
    (hb : ∀ i ∈ M.I, i ∉ J →
      W.nb (fun v => if v ∉ M.I ∧ -(100 * M.κ) ≤ M.δ v then max 0 (M.δ v) else 0) i ≤ 15 * M.κ)
    (hY : ∀ v ∈ Y, v ∉ M.I ∧ 0 < M.δ v ∧ 1 / 400 ≤ W.nb (ind (M.I \ J)) v) :
    W.mass (fun v => ind Y v * M.δ v) ≤ 2400 * M.κ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ,
    φ = fun v => if v ∉ M.I ∧ -(100 * M.κ) ≤ M.δ v then max 0 (M.δ v) else 0 := ⟨_, rfl⟩
  rw [← hφ] at hb
  have hκ := M.partA2_kappa_pos
  have hφ0 : ∀ v, 0 ≤ φ v := fun v => by
    rw [hφ]; dsimp only; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have h1 : W.mass (fun v => 1 / 400 * (ind Y v * M.δ v)) ≤ W.Q φ (ind (M.I \ J)) := by
    rw [Q_eq_mass]
    refine W.mass_mono fun v => ?_
    have h0 := W.nb_ind_nonneg (M.I \ J) v
    by_cases hv : v ∈ Y
    · obtain ⟨h2, h3, h4⟩ := hY v hv
      have h5 : φ v = M.δ v := by
        rw [hφ]; dsimp only
        rw [ite_eq_left ⟨h2, by linarith⟩, max_eq_right h3.le]
      rw [ind_of_mem hv, h5]
      nlinarith
    · rw [ind_of_notMem hv]
      have := mul_nonneg (hφ0 v) h0
      linarith
  have h2 : W.Q (ind (M.I \ J)) φ ≤ 15 * M.κ * W.mass (ind (M.I \ J)) := by
    rw [Q_eq_mass, ← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ M.I \ J
    · rw [ind_of_mem hv]
      linarith [hb v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2]
    · simp [ind_of_notMem hv]
  have h3 : W.mass (ind (M.I \ J)) ≤ 2 / 5 := by
    have := W.mass_ind_mono (sdiff_subset : M.I \ J ⊆ M.I)
    rw [M.mass_I] at this
    linarith [M.e_pos]
  rw [mass_smul, W.Q_comm] at h1
  nlinarith

/-- Step 4: a set of vertices with `δ ≤ θ` whose traces on `J` are below or around one half, the
latter ones not seen by `i`, spans few edges and is therefore small. -/
private theorem partA2_mass_rest_le (h : W.Dense) {J R P U : Finset V} (hJ : J ⊆ M.I)
    {θ w : ℝ} {i : V} (hθ : θ ≤ 1 / 10 ^ 8) (hw : 1 / 1000 ≤ w)
    (hR : ∀ v, v ∉ M.I → M.δ v ≤ θ → ¬ W.G.Adj i v → v ∈ R) (hRQ : W.Q (ind R) (ind R) ≤ 3 * θ)
    (hP : ∀ v, v ∉ M.I → |(|W.nb (ind J) v - W.mass (ind J) / 2| - w)| ≤ 2 * θ → v ∈ P)
    (hPm : W.mass (ind P) ≤ 1201 / 10000)
    (hU : ∀ v ∈ U, v ∉ M.I ∧ M.δ v ≤ θ ∧ (-θ ≤ M.δ v →
      W.nb (ind J) v < W.mass (ind J) / 2 - w ∨
        (|W.nb (ind J) v - W.mass (ind J) / 2| ≤ w ∧ ¬ W.G.Adj i v))) :
    W.mass (ind U) ≤ 4244 / 10000 := by
  have h1 : W.Q (ind U) (ind U) ≤ W.Q (ind R) (ind R) + W.Q (ind P) (ind P) := by
    refine W.partA2_Q_le_add fun u v huv => ?_
    have hR0 := mul_nonneg (ind_nonneg R u) (ind_nonneg R v)
    have hP0 := mul_nonneg (ind_nonneg P u) (ind_nonneg P v)
    by_cases hu : u ∈ U
    swap
    · rw [ind_of_notMem hu]; linarith
    by_cases hv : v ∈ U
    swap
    · rw [ind_of_notMem hv]; linarith
    obtain ⟨hu1, hu2, hu3⟩ := hU u hu
    obtain ⟨hv1, hv2, hv3⟩ := hU v hv
    have h2 := M.partA2_delta_add_nonneg huv
    have h3 := M.partA2_traces_cover hJ huv
    rcases hu3 (by linarith) with h4 | ⟨h4, h4'⟩ <;>
      rcases hv3 (by linarith) with h5 | ⟨h5, h5'⟩
    · exfalso; linarith
    · rw [abs_le] at h5
      have hPu : u ∈ P := hP u hu1 (by
        rw [abs_of_neg (a := W.nb (ind J) u - _) (by linarith), abs_le]
        constructor <;> linarith)
      have hPv : v ∈ P := hP v hv1 (by
        rw [abs_of_pos (a := W.nb (ind J) v - _) (by linarith), abs_le]
        constructor <;> linarith)
      rw [ind_of_mem hu, ind_of_mem hv, ind_of_mem hPu, ind_of_mem hPv]; linarith
    · rw [abs_le] at h4
      have hPu : u ∈ P := hP u hu1 (by
        rw [abs_of_pos (a := W.nb (ind J) u - _) (by linarith), abs_le]
        constructor <;> linarith)
      have hPv : v ∈ P := hP v hv1 (by
        rw [abs_of_neg (a := W.nb (ind J) v - _) (by linarith), abs_le]
        constructor <;> linarith)
      rw [ind_of_mem hu, ind_of_mem hv, ind_of_mem hPu, ind_of_mem hPv]; linarith
    · rw [ind_of_mem hu, ind_of_mem hv, ind_of_mem (hR u hu1 hu2 h4'),
        ind_of_mem (hR v hv1 hv2 h5')]
      linarith
  have h2 := W.mantel (ind_nonneg P)
  have h3 := W.mass_ind_nonneg P
  have h4 := h.mass_le_of_Q (U := U) (z := 365 / 100000) (by norm_num) (by nlinarith)
  linarith

/-- Steps 3 and 4: an independent set `T` outside `I` that contains the vertices with a large trace
on `J`, and that misses only a small part of the vertices with `δ ≤ θ`. -/
private theorem partA2_exists_T (h : W.Dense) {J : Finset V} (hJI : J ⊆ M.I)
    (hJ : W.mass (ind J) ≤ 437 / 2500) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10 ^ 8) :
    ∃ T : Finset V, W.IsIndep T ∧ (∀ v ∈ T, v ∉ M.I ∧ -θ ≤ M.δ v) ∧
      (∀ v, v ∉ M.I → -θ ≤ M.δ v → 975 / 10000 < W.nb (ind J) v → v ∈ T) ∧
      W.mass (ind (univ.filter fun v => v ∉ M.I ∧ M.δ v ≤ θ ∧ v ∉ T)) ≤ 4244 / 10000 := by
  obtain ⟨i, -, hi⟩ := M.partA2_exists_few_missed hθ0 (univ.filter fun v => v ∉ M.I ∧ M.δ v ≤ θ)
    (fun v hv => (mem_filter.1 hv).2.2)
  obtain ⟨w, hw1, hw5, hw⟩ := W.partA2_exists_window (univ.filter fun v => v ∉ M.I) (W.nb (ind J))
    (W.mass (ind J) / 2) (t := 2 * θ) (by linarith) (by rw [M.partA2_mass_compl]; linarith [M.e_le])
  obtain ⟨T, hT⟩ : ∃ T : Finset V, ∀ v, v ∈ T ↔ v ∉ M.I ∧ -θ ≤ M.δ v ∧
      (W.mass (ind J) / 2 + w < W.nb (ind J) v ∨
        (|W.nb (ind J) v - W.mass (ind J) / 2| ≤ w ∧ W.G.Adj i v)) :=
    ⟨univ.filter fun v => v ∉ M.I ∧ -θ ≤ M.δ v ∧ (W.mass (ind J) / 2 + w < W.nb (ind J) v ∨
      (|W.nb (ind J) v - W.mass (ind J) / 2| ≤ w ∧ W.G.Adj i v)), fun v => by simp⟩
  refine ⟨T, W.partA2_indep_of_traces (by linarith) fun v hv => ((hT v).1 hv).2.2,
    fun v hv => ⟨((hT v).1 hv).1, ((hT v).1 hv).2.1⟩,
    fun v h1 h2 h3 => (hT v).2 ⟨h1, h2, Or.inl (by linarith)⟩, ?_⟩
  refine M.partA2_mass_rest_le h hJI hθ hw1 (i := i) (fun v h1 h2 h3 => ?_) hi
    (fun v h1 h2 => ?_) hw fun v hv => ?_
  · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ v, h1, h2⟩, h3⟩
  · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ v, h1⟩, h2⟩
  · obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hv
    refine ⟨h1, h2, fun h4 => ?_⟩
    have h5 : ¬ (W.mass (ind J) / 2 + w < W.nb (ind J) v ∨
        (|W.nb (ind J) v - W.mass (ind J) / 2| ≤ w ∧ W.G.Adj i v)) := fun h5 =>
      h3 ((hT v).2 ⟨h1, h4, h5⟩)
    push Not at h5
    rcases le_or_gt |W.nb (ind J) v - W.mass (ind J) / 2| w with h6 | h6
    · exact Or.inr ⟨h6, h5.2 h6⟩
    · left
      rcases lt_abs.1 h6 with h7 | h7 <;> linarith [h5.1]

/-- Step 2: outside `I`, a vertex with `δ > 0` has large `δ`, or sees enough of `I \ J`, or has a
large trace on `J`. -/
private theorem partA2_classify {J : Finset V} (hJI : J ⊆ M.I) (v : V)
    (h1 : ¬ 1 / 10 - 3 / 2 * M.e < M.δ v) (h2 : ¬ 1 / 400 ≤ W.nb (ind (M.I \ J)) v) :
    975 / 10000 < W.nb (ind J) v := by
  have h3 := W.nb_ind_sdiff hJI v
  rw [M.partA2_nb_I, M.mass_I] at h3
  linarith [M.e_pos]

/-- Outside `I` the positive part of `δ` is small. -/
theorem partA (h : W.Dense) {x : ℝ} (hx : 0 < x) :
    W.mass (ind (univ.filter fun v => v ∉ M.I ∧ x < M.δ v)) ≤ √M.e + 1000 * M.e / x := by
  have he := M.e_pos
  have he' := M.e_le
  have hκ := M.partA2_kappa_pos
  have hκ' := M.partA2_kappa_le
  obtain ⟨J, hJI, hJ, hb⟩ := M.exists_bad h
  obtain ⟨T, hT, hTI, hTY, hU⟩ := M.partA2_exists_T h hJI hJ (θ := 40000 * M.κ) (by linarith)
    (by linarith)
  -- the vertices with large `δ`
  have hl := Real.le_sqrt_of_sq_le (M.large_delta h)
  have hs : √M.e ≤ 1 / 10 ^ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  -- the vertices that see enough of `I \ J`
  have hY := M.partA2_mass_delta_seen (Y := univ.filter fun v => v ∉ M.I ∧ 0 < M.δ v ∧
    1 / 400 ≤ W.nb (ind (M.I \ J)) v) hb fun v hv => (mem_filter.1 hv).2
  have hclass : ∀ v, v ∉ M.I → 0 < M.δ v →
      v ∈ (univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v) ∨
      v ∈ (univ.filter fun v => v ∉ M.I ∧ 0 < M.δ v ∧ 1 / 400 ≤ W.nb (ind (M.I \ J)) v) ∨
      v ∈ T := by
    intro v hv hv0
    by_cases h1 : 1 / 10 - 3 / 2 * M.e < M.δ v
    · exact Or.inl (mem_filter.2 ⟨mem_univ v, hv, h1⟩)
    by_cases h2 : 1 / 400 ≤ W.nb (ind (M.I \ J)) v
    · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ v, hv, hv0, h2⟩))
    · exact Or.inr (Or.inr (hTY v hv (by linarith) (M.partA2_classify hJI v h1 h2)))
  have hY0 : ∀ v ∈ (univ.filter fun v => v ∉ M.I ∧ 0 < M.δ v ∧
      1 / 400 ≤ W.nb (ind (M.I \ J)) v), 0 ≤ M.δ v := fun v hv => (mem_filter.1 hv).2.2.1.le
  generalize (univ.filter fun v => v ∉ M.I ∧ 1 / 10 - 3 / 2 * M.e < M.δ v) = L at hl hclass
  generalize (univ.filter fun v => v ∉ M.I ∧ 0 < M.δ v ∧
    1 / 400 ≤ W.nb (ind (M.I \ J)) v) = Y at hY hclass hY0
  -- `T` is large
  have h1 : W.mass (ind (Y.filter fun v => 40000 * M.κ ≤ M.δ v)) ≤ 6 / 100 := by
    have h2 := W.markov (A := Y) (F := M.δ) (c := 40000 * M.κ) hY0 hY
    by_contra hc
    push Not at hc
    nlinarith
  have h2 : W.mass (ind (univ.filter fun v => v ∉ M.I)) ≤ W.mass (ind T) +
      W.mass (ind (univ.filter fun v => v ∉ M.I ∧ M.δ v ≤ 40000 * M.κ ∧ v ∉ T)) +
      W.mass (ind L) + W.mass (ind (Y.filter fun v => 40000 * M.κ ≤ M.δ v)) := by
    refine W.partA2_mass_le_four fun v hv => ?_
    have hv' := (mem_filter.1 hv).2
    by_cases hvT : v ∈ T
    · exact Or.inl hvT
    rcases le_or_gt (M.δ v) (40000 * M.κ) with h3 | h3
    · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ v, hv', h3, hvT⟩))
    rcases hclass v hv' (by linarith) with h4 | h4 | h4
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (mem_filter.2 ⟨h4, h3.le⟩)))
    · exact absurd h4 hvT
  rw [M.partA2_mass_compl] at h2
  -- hence `T` carries little of the positive part of `δ`
  have h3 := M.indep_pos h hT (Finset.disjoint_left.2 fun v hv => (hTI v hv).1)
    (t := 40000 * M.κ) (by linarith) (fun v hv => (hTI v hv).2) (by linarith)
  have h4 : 4 * M.κ + (1 / 10 + M.e) * (40000 * M.κ) ≤ 4005 * M.κ := by nlinarith
  -- conclusion
  have h5 := W.partA2_mass_le_three (A := univ.filter fun v => v ∉ M.I ∧ x < M.δ v) (B := L)
    (C := Y.filter fun v => x ≤ M.δ v) (D := T.filter fun v => x ≤ max 0 (M.δ v)) fun v hv => by
      obtain ⟨-, hv1, hv2⟩ := mem_filter.1 hv
      rcases hclass v hv1 (by linarith) with h6 | h6 | h6
      · exact Or.inl h6
      · exact Or.inr (Or.inl (mem_filter.2 ⟨h6, hv2.le⟩))
      · exact Or.inr (Or.inr (mem_filter.2 ⟨h6, hv2.le.trans (le_max_right _ _)⟩))
  have h6 := W.markov (A := Y) (F := M.δ) (c := x) hY0 hY
  have h7 := W.markov (A := T) (F := fun v => max 0 (M.δ v)) (c := x)
    (fun v _ => le_max_left _ _) (h3.trans h4)
  have h8 : W.mass (ind (Y.filter fun v => x ≤ M.δ v)) +
      W.mass (ind (T.filter fun v => x ≤ max 0 (M.δ v))) ≤ 1000 * M.e / x := by
    rw [le_div_iff₀ hx]
    linarith
  linarith

end MaxI

end WG

end Erdos128
