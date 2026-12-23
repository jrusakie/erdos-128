import Erdos128.Window.Defs

/-!
# The local theorem at the Petersen graph (Theorem 9.1)
-/

namespace Erdos128

open Finset
open scoped Classical

/-! ### Combinatorics of the Petersen graph -/

/-- The label of the pair `{a, b}`. -/
private def lb : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

/-- For adjacent labels `x = ab` and `y = cd`, the six labels `ab, cd, ac, bd, ad, bc`. -/
private def sx (x y : Fin 10) : Fin 6 → Fin 10 :=
  ![x, y, lb (pr x).1 (pr y).1, lb (pr x).2 (pr y).2, lb (pr x).1 (pr y).2, lb (pr x).2 (pr y).1]

/-- The perfect matching `01, 23, 45` on `Fin 6`. -/
private def mt (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨
    (i = 5 ∧ j = 4)

private instance : DecidableRel mt := fun i j => by unfold mt; infer_instance

private theorem sx_adj : ∀ x y : Fin 10, PAdj x y → ∀ i j : Fin 6, ¬ mt i j →
    ¬ PAdj (sx x y i) (sx x y j) := by decide +kernel

private theorem sx_inj : ∀ x y : Fin 10, PAdj x y → ∀ i j : Fin 6, sx x y i = sx x y j → i = j := by
  decide +kernel

private theorem PAdj_symm : ∀ x y : Fin 10, PAdj x y → PAdj y x := by decide +kernel

private theorem PAdj_ne : ∀ x y : Fin 10, PAdj x y → x ≠ y := by decide +kernel

/-- Two different labels have adjacent neighbours. -/
private theorem PAdj_sep : ∀ x y : Fin 10, x ≠ y → ∃ z z', PAdj x z ∧ PAdj y z' ∧ PAdj z z' := by
  decide +kernel

/-- Two labels that are not adjacent have a common neighbour. -/
private theorem PAdj_common : ∀ x y : Fin 10, ¬ PAdj x y → ∃ z, PAdj x z ∧ PAdj y z := by
  decide +kernel

/-- The label `y` contains the element `k`. -/
private def lm (k : Fin 5) (y : Fin 10) : Prop := (pr y).1 = k ∨ (pr y).2 = k

private instance : DecidableRel lm := fun i j => by unfold lm; infer_instance

/-- Three pairwise intersecting labels without a common element are the neighbours of a label, and
no other label intersects the three. -/
private theorem tri_center : ∀ y₁ y₂ y₃ : Fin 10, ¬ PAdj y₁ y₂ → ¬ PAdj y₁ y₃ → ¬ PAdj y₂ y₃ →
    ¬ lm (pr y₁).1 y₂ → ¬ lm (pr y₁).2 y₃ →
    ∃ x₀, ∀ y, ¬ PAdj y y₁ → ¬ PAdj y y₂ → ¬ PAdj y y₃ → PAdj x₀ y := by decide +kernel

/-- An independent set of labels is contained in a star or in a neighbourhood. -/
private theorem star_or_nbhd {P : Fin 10 → Prop} (h : ∀ y y', PAdj y y' → P y → P y' → False) :
    (∃ k, ∀ y, P y → lm k y) ∨ ∃ x₀, ∀ y, P y → PAdj x₀ y := by
  by_cases h0 : ∃ y₁, P y₁
  · obtain ⟨y₁, hy₁⟩ := h0
    by_cases h1 : ∀ y, P y → lm (pr y₁).1 y
    · exact Or.inl ⟨_, h1⟩
    by_cases h2 : ∀ y, P y → lm (pr y₁).2 y
    · exact Or.inl ⟨_, h2⟩
    push Not at h1 h2
    obtain ⟨y₂, hy₂, h12⟩ := h1
    obtain ⟨y₃, hy₃, h13⟩ := h2
    obtain ⟨x₀, hx₀⟩ := tri_center y₁ y₂ y₃ (fun hh => h _ _ hh hy₁ hy₂)
      (fun hh => h _ _ hh hy₁ hy₃) (fun hh => h _ _ hh hy₂ hy₃) h12 h13
    exact Or.inr ⟨x₀, fun y hy => hx₀ y (fun hh => h _ _ hh hy hy₁) (fun hh => h _ _ hh hy hy₂)
      (fun hh => h _ _ hh hy hy₃)⟩
  · push Not at h0
    exact Or.inl ⟨0, fun y hy => absurd hy (h0 y)⟩

/-- The sum of `c` over the last five labels attached to an ordered edge. -/
private def five {R : Type*} [Add R] (c : Fin 10 → R) (x y : Fin 10) : R :=
  c (sx x y 1) + c (sx x y 2) + c (sx x y 3) + c (sx x y 4) + c (sx x y 5)

/-- Bounds for the traces, in units of `10⁻⁴`, when the large ones have labels containing `k`. -/
private def h₁ (k : Fin 5) (u : Fin 10) : ℕ := if lm k u then 10000 else 24

/-- Bounds for the traces, in units of `10⁻⁴`, when the large ones have labels adjacent to `x₀` and
the one with label `z` is at most half of the part. -/
private def h₂ (x₀ z u : Fin 10) : ℕ := if u = z then 509 else if PAdj x₀ u then 10000 else 24

private theorem count₁ : ∀ k, 4500 ≤ ∑ x, ∑ y, if PAdj x y then 1000 - five (h₁ k) x y else 0 := by
  decide +kernel

private theorem count₂ : ∀ x₀ z, PAdj x₀ z →
    4500 ≤ ∑ x, ∑ y, if PAdj x y then 1000 - five (h₂ x₀ z) x y else 0 := by
  decide +kernel

private theorem benefit_of_le {c : Fin 10 → ℝ} (h : Fin 10 → ℕ) (hc : ∀ u, c u ≤ h u / 10 ^ 4)
    (hh : 4500 ≤ ∑ x, ∑ y, if PAdj x y then 1000 - five h x y else 0) :
    45 / 100 ≤ ∑ x, ∑ y, if PAdj x y then max 0 (1 / 10 - five c x y) else 0 := by
  have h1 : ((4500 : ℕ) : ℝ) ≤
      ((∑ x, ∑ y, if PAdj x y then 1000 - five h x y else 0 : ℕ) : ℝ) := Nat.cast_le.2 hh
  have h2 : ((∑ x, ∑ y, if PAdj x y then 1000 - five h x y else 0 : ℕ) : ℝ) ≤
      ∑ x, ∑ y, 10 ^ 4 * if PAdj x y then max 0 (1 / 10 - five c x y) else 0 := by
    push_cast
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split_ifs with hxy
    · have h3 : five c x y ≤ (five h x y : ℕ) / 10 ^ 4 := by
        simp only [five]; push_cast
        linarith [hc (sx x y 1), hc (sx x y 2), hc (sx x y 3), hc (sx x y 4), hc (sx x y 5)]
      rcases le_total (five h x y) 1000 with h4 | h4
      · rw [Nat.cast_sub h4]
        have := le_max_right 0 (1 / 10 - five c x y)
        push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le h4]
        have := le_max_left 0 (1 / 10 - five c x y)
        push_cast; linarith
    · simp
  simp only [← mul_sum] at h2
  push_cast at h1 h2
  linarith

/-- The benefit of a vertex outside all the parts: `c u` is the trace on the part `u`. -/
private theorem benefit {c : Fin 10 → ℝ} (h0 : ∀ u, c u ≤ 1)
    (h1 : ∀ y y', PAdj y y' → 24 / 10 ^ 4 ≤ c y → 24 / 10 ^ 4 ≤ c y' → False)
    (h2 : ∀ x₀, ∃ z, PAdj x₀ z ∧ c z ≤ 509 / 10 ^ 4) :
    45 / 100 ≤ ∑ x, ∑ y, if PAdj x y then max 0 (1 / 10 - five c x y) else 0 := by
  rcases star_or_nbhd h1 with ⟨k, hk⟩ | ⟨x₀, hx₀⟩
  · refine benefit_of_le (h₁ k) (fun u => ?_) (count₁ k)
    unfold h₁
    split_ifs with hu
    · have := h0 u; push_cast; linarith
    · have := lt_of_not_ge fun h => hu (hk u h); push_cast; linarith
  · obtain ⟨z, hz, hz'⟩ := h2 x₀
    refine benefit_of_le (h₂ x₀ z) (fun u => ?_) (count₂ x₀ z hz)
    unfold h₂
    split_ifs with hu hu'
    · subst hu; push_cast; exact hz'
    · have := h0 u; push_cast; linarith
    · have := lt_of_not_ge fun h => hu' (hx₀ u h); push_cast; linarith

/-! ### Arithmetic -/

/-- Arithmetic of the first half (`φ ≥ 0`). -/
private theorem star_arith₁ {n₁ n₂ n₃ n₄ n₅ τ J L φ : ℝ} (hτ : 0 ≤ τ)
    (hL : |n₁| + |n₂| + |n₃| + |n₄| + |n₅| + τ ≤ L) (hφ : φ = -(n₁ + n₂ + n₃ + n₄ + n₅ + τ))
    (h : 1 / 50 < φ * (1 / 10 + n₁ + τ) + (1 / 10 + n₂) * (1 / 10 + n₃) +
      (1 / 10 + n₄) * (1 / 10 + n₅) + J + τ ^ 2 / 4) :
    n₁ / 10 + (τ / 10 - J) < 3 / 2 * L ^ 2 := by
  have a₁ := abs_nonneg n₁
  have a₂ := abs_nonneg n₂
  have a₃ := abs_nonneg n₃
  have a₄ := abs_nonneg n₄
  have a₅ := abs_nonneg n₅
  have hL0 : 0 ≤ L := by linarith
  have hφL : |φ| ≤ L := by
    rw [hφ, abs_neg]
    refine le_trans ?_ hL
    have := abs_add_le (n₁ + n₂ + n₃ + n₄ + n₅) τ
    have := abs_add_le (n₁ + n₂ + n₃ + n₄) n₅
    have := abs_add_le (n₁ + n₂ + n₃) n₄
    have := abs_add_le (n₁ + n₂) n₃
    have := abs_add_le n₁ n₂
    rw [abs_of_nonneg hτ] at *
    linarith
  have hp : ∀ {p q : ℝ}, |p| ≤ L → p * q ≤ L * |q| := fun {p q} hp =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg q))
  have h1 : φ * n₁ ≤ L * |n₁| := hp hφL
  have h2 : φ * τ ≤ L * τ := by simpa [abs_of_nonneg hτ] using hp (q := τ) hφL
  have h3 : n₂ * n₃ ≤ L * |n₃| := hp (by linarith)
  have h4 : n₄ * n₅ ≤ L * |n₅| := hp (by linarith)
  have h5 : τ * τ ≤ L * L := mul_le_mul (by linarith) (by linarith) hτ hL0
  have h6 : L * (|n₁| + τ + |n₃| + |n₅|) ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) hL0
  subst hφ
  nlinarith

/-- Arithmetic of the second half (`φ < 0`). -/
private theorem star_arith₂ {n₁ n₂ n₃ n₄ n₅ τ J L φ : ℝ} (hτ : 0 ≤ τ)
    (hL : |n₁| + |n₂| + |n₃| + |n₄| + |n₅| + τ ≤ L) (hφ : φ = -(n₁ + n₂ + n₃ + n₄ + n₅ + τ))
    (h : 1 / 50 < (1 / 10 + n₂ + φ) * (1 / 10 + n₃) +
      (1 / 10 + n₄) * (1 / 10 + n₅) + J + τ ^ 2 / 4) :
    n₁ / 10 + (τ / 10 - J) < 3 / 2 * L ^ 2 := by
  have a₁ := abs_nonneg n₁
  have a₂ := abs_nonneg n₂
  have a₃ := abs_nonneg n₃
  have a₄ := abs_nonneg n₄
  have a₅ := abs_nonneg n₅
  have hL0 : 0 ≤ L := by linarith
  have hφL : |φ| ≤ L := by
    rw [hφ, abs_neg]
    refine le_trans ?_ hL
    have := abs_add_le (n₁ + n₂ + n₃ + n₄ + n₅) τ
    have := abs_add_le (n₁ + n₂ + n₃ + n₄) n₅
    have := abs_add_le (n₁ + n₂ + n₃) n₄
    have := abs_add_le (n₁ + n₂) n₃
    have := abs_add_le n₁ n₂
    rw [abs_of_nonneg hτ] at *
    linarith
  have hp : ∀ {p q : ℝ}, |p| ≤ L → p * q ≤ L * |q| := fun {p q} hp =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg q))
  have h1 : φ * n₃ ≤ L * |n₃| := hp hφL
  have h3 : n₃ * n₂ ≤ L * |n₂| := hp (by linarith)
  have h4 : n₄ * n₅ ≤ L * |n₅| := hp (by linarith)
  have h5 : τ * τ ≤ L * L := mul_le_mul (by linarith) (by linarith) hτ hL0
  have h6 : L * (|n₂| + |n₃| + |n₅|) ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) hL0
  subst hφ
  nlinarith

namespace WG

variable {V : Type*} [Fintype V] {W : WG V}

/-! ### The halves -/

private theorem Q_sum_left {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (g : V → ℝ) :
    W.Q (fun v => ∑ i ∈ s, f i v) g = ∑ i ∈ s, W.Q (f i) g := by
  simp only [Q_eq_mass, sum_mul]
  exact W.mass_sum s fun i v => f i v * W.nb g v

omit [Fintype V] in
/-- The indicators of disjoint sets add up to at most one. -/
private theorem sum_ind_le_one {ι : Type*} [Fintype ι] {X : ι → Finset V}
    (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (v : V) : ∑ i, ind (X i) v ≤ 1 := by
  by_cases h : ∃ i, v ∈ X i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact ind_le_one _ v
    · intro j _ hj
      exact ind_of_notMem fun hv => Finset.disjoint_left.1 (hd j i hj) hv hi
    · intro hn; exact absurd (mem_univ i) hn
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => ind_of_notMem (h i)]
    exact zero_le_one

/-- The inequality given by `Dense` for a weighted union of six parts and a set `T`. -/
private theorem half_ineq (hW : W.Dense) {X : Fin 6 → Finset V} {T : Finset V}
    (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (hT : ∀ i, Disjoint (X i) T)
    (he : ∀ i j, ¬ mt i j → ∀ u ∈ X i, ∀ v ∈ X j, ¬ W.G.Adj u v)
    {t : Fin 6 → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (hm : ∑ i, t i * W.mass (ind (X i)) + W.mass (ind T) = 1 / 2) :
    1 / 25 < ∑ i, ∑ j, (if mt i j then
        (t i * W.mass (ind (X i))) * (t j * W.mass (ind (X j))) else 0) +
      2 * ∑ i, t i * W.Q (ind T) (ind (X i)) + W.mass (ind T) ^ 2 / 2 := by
  have hf := hW (fun v => ∑ i, t i * ind (X i) v + ind T v)
    (fun v => add_nonneg (sum_nonneg fun i _ => mul_nonneg (ht0 i) (ind_nonneg _ v))
      (ind_nonneg T v))
    (fun v => by
      by_cases hv : v ∈ T
      · have : ∑ i, t i * ind (X i) v = 0 := sum_eq_zero fun i _ => by
          rw [ind_of_notMem fun h => Finset.disjoint_left.1 (hT i) h hv, mul_zero]
        rw [this, zero_add]; exact ind_le_one T v
      · rw [ind_of_notMem hv, add_zero]
        exact (sum_le_sum fun i _ => mul_le_of_le_one_left (ind_nonneg _ v) (ht1 i)).trans
          (sum_ind_le_one hd v))
    (by
      rw [mass_add, mass_sum, ← hm]
      simp only [mass_smul])
  refine hf.trans_le ?_
  have hS : ∀ g : V → ℝ, W.Q (fun v => ∑ i, t i * ind (X i) v) g = ∑ i, t i * W.Q (ind (X i)) g :=
    fun g => by
      rw [Q_sum_left]; exact sum_congr rfl fun i _ => W.Q_smul_left _ _ _
  have h1 : W.Q (fun v => ∑ i, t i * ind (X i) v) (fun v => ∑ i, t i * ind (X i) v) ≤
      ∑ i, ∑ j, (if mt i j then
        (t i * W.mass (ind (X i))) * (t j * W.mass (ind (X j))) else 0) := by
    rw [hS]
    refine sum_le_sum fun i _ => ?_
    rw [Q_comm, hS, mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs with hij
    · rw [Q_comm]
      have := mul_le_mul_of_nonneg_left (W.Q_le_mul (ind_nonneg (X i)) (ind_nonneg (X j)))
        (mul_nonneg (ht0 i) (ht0 j))
      linarith
    · rw [Q_comm, W.Q_ind_eq_zero (he i j hij)]; simp
  have h2 : W.Q (ind T) (ind T) ≤ W.mass (ind T) ^ 2 / 2 := W.mantel (ind_nonneg T)
  have h3 : W.Q (fun v => ∑ i, t i * ind (X i) v + ind T v)
      (fun v => ∑ i, t i * ind (X i) v + ind T v) =
      W.Q (fun v => ∑ i, t i * ind (X i) v) (fun v => ∑ i, t i * ind (X i) v) +
        2 * W.Q (fun v => ∑ i, t i * ind (X i) v) (ind T) + W.Q (ind T) (ind T) := by
    rw [W.Q_add_left (fun v => ∑ i, t i * ind (X i) v) (ind T),
      W.Q_add_right _ (fun v => ∑ i, t i * ind (X i) v) (ind T),
      W.Q_add_right _ (fun v => ∑ i, t i * ind (X i) v) (ind T),
      W.Q_comm (ind T) (fun v => ∑ i, t i * ind (X i) v)]
    ring
  have h4 : W.Q (fun v => ∑ i, t i * ind (X i) v) (ind T) =
      ∑ i, t i * W.Q (ind T) (ind (X i)) := by
    rw [hS]; exact sum_congr rfl fun i _ => by rw [Q_comm]
  rw [h3, h4]
  linarith

/-- `half_ineq` with the coefficients `a, 1, b, 1, 1, 1`. -/
private theorem half_ineq_two (hW : W.Dense) {X : Fin 6 → Finset V} {T : Finset V}
    (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (hT : ∀ i, Disjoint (X i) T)
    (he : ∀ i j, ¬ mt i j → ∀ u ∈ X i, ∀ v ∈ X j, ¬ W.G.Adj u v)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hm : a * W.mass (ind (X 0)) + W.mass (ind (X 1)) + b * W.mass (ind (X 2)) +
      W.mass (ind (X 3)) + W.mass (ind (X 4)) + W.mass (ind (X 5)) + W.mass (ind T) = 1 / 2) :
    1 / 50 < a * W.mass (ind (X 0)) * (W.mass (ind (X 1)) + W.mass (ind T)) +
      b * W.mass (ind (X 2)) * W.mass (ind (X 3)) + W.mass (ind (X 4)) * W.mass (ind (X 5)) +
      (W.Q (ind T) (ind (X 1)) + W.Q (ind T) (ind (X 2)) + W.Q (ind T) (ind (X 3)) +
        W.Q (ind T) (ind (X 4)) + W.Q (ind T) (ind (X 5))) + W.mass (ind T) ^ 2 / 4 := by
  have h := half_ineq hW hd hT he (t := ![a, 1, b, 1, 1, 1])
    (fun i => by fin_cases i <;> simp [ha0, hb0]) (fun i => by fin_cases i <;> simp [ha1, hb1])
    (by simp [Fin.sum_univ_succ]; linarith)
  have hs : ∑ i, ∑ j, (if mt i j then ((![a, 1, b, 1, 1, 1] : Fin 6 → ℝ) i * W.mass (ind (X i))) *
      ((![a, 1, b, 1, 1, 1] : Fin 6 → ℝ) j * W.mass (ind (X j))) else 0) =
      2 * (a * W.mass (ind (X 0)) * W.mass (ind (X 1)) +
        b * W.mass (ind (X 2)) * W.mass (ind (X 3)) +
        W.mass (ind (X 4)) * W.mass (ind (X 5))) := by
    simp [Fin.sum_univ_succ, mt]; ring
  have hs' : ∑ i, (![a, 1, b, 1, 1, 1] : Fin 6 → ℝ) i * W.Q (ind T) (ind (X i)) =
      a * W.Q (ind T) (ind (X 0)) + W.Q (ind T) (ind (X 1)) + b * W.Q (ind T) (ind (X 2)) +
        W.Q (ind T) (ind (X 3)) + W.Q (ind T) (ind (X 4)) + W.Q (ind T) (ind (X 5)) := by
    simp [Fin.sum_univ_succ]; ring
  rw [hs, hs'] at h
  have h1 := mul_le_mul_of_nonneg_left (W.Q_le_mul (ind_nonneg T) (ind_nonneg (X 0))) ha0
  have h2 := mul_le_of_le_one_left (W.Q_nonneg (ind_nonneg T) (ind_nonneg (X 2))) hb1
  linarith

/-- The inequality `(★)`: the half attached to the ordered edge `(x, y)` of the Petersen graph. -/
private theorem star_ineq (hW : W.Dense) {U : Fin 10 → Finset V} {S : Finset V}
    (hd : ∀ x y, x ≠ y → Disjoint (U x) (U y)) (hS : ∀ x, Disjoint (U x) S)
    (he : ∀ x y, ¬ PAdj x y → ∀ u ∈ U x, ∀ v ∈ U y, ¬ W.G.Adj u v)
    {L : ℝ} (hL : ∑ x, |W.mass (ind (U x)) - 1 / 10| + W.mass (ind S) ≤ L) (hL1 : L ≤ 1 / 1000)
    {x y : Fin 10} (hxy : PAdj x y) :
    (W.mass (ind (U y)) - 1 / 10) / 10 +
      W.mass (fun v => ind S v * max 0 (1 / 10 - five (fun u => W.nb (ind (U u)) v) x y)) <
      3 / 2 * L ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = S.filter fun v => five (fun u => W.nb (ind (U u)) v) x y ≤ 1 / 10 :=
    ⟨_, rfl⟩
  have hTS : T ⊆ S := by rw [hT]; exact filter_subset _ _
  have hτ : W.mass (ind T) ≤ W.mass (ind S) := W.mass_ind_mono hTS
  have hτ0 : 0 ≤ W.mass (ind T) := W.mass_ind_nonneg T
  -- the gain is concentrated on `T`
  have hβ : W.mass (fun v => ind S v * max 0 (1 / 10 - five (fun u => W.nb (ind (U u)) v) x y)) =
      W.mass (ind T) / 10 - (W.Q (ind T) (ind (U (sx x y 1))) + W.Q (ind T) (ind (U (sx x y 2))) +
        W.Q (ind T) (ind (U (sx x y 3))) + W.Q (ind T) (ind (U (sx x y 4))) +
        W.Q (ind T) (ind (U (sx x y 5)))) := by
    have h1 : W.mass (ind T) / 10 = W.mass (fun v => 1 / 10 * ind T v) := by
      rw [mass_smul]; ring
    rw [h1]
    simp only [Q_ind_ind, ← mass_add, ← mass_sub]
    congr 1; funext v
    by_cases hv : v ∈ S
    · by_cases hA : five (fun u => W.nb (ind (U u)) v) x y ≤ 1 / 10
      · have hvT : v ∈ T := by rw [hT]; exact mem_filter.2 ⟨hv, hA⟩
        rw [ind_of_mem hv, ind_of_mem hvT, max_eq_right (by linarith)]
        simp only [five]; ring
      · have hvT : v ∉ T := by rw [hT]; exact fun h => hA (mem_filter.1 h).2
        rw [ind_of_notMem hvT, max_eq_left (by linarith)]; ring
    · have hvT : v ∉ T := fun h => hv (hTS h)
      rw [ind_of_notMem hvT, ind_of_notMem hv]; ring
  -- the six parts
  have hdX : ∀ i j, i ≠ j → Disjoint (U (sx x y i)) (U (sx x y j)) := fun i j hij =>
    hd _ _ fun h => hij (sx_inj x y hxy i j h)
  have hTX : ∀ i, Disjoint (U (sx x y i)) T := fun i => (hS _).mono_right hTS
  have heX : ∀ i j, ¬ mt i j → ∀ u ∈ U (sx x y i), ∀ v ∈ U (sx x y j), ¬ W.G.Adj u v :=
    fun i j hij => he _ _ (sx_adj x y hxy i j hij)
  have hsum : ∑ i, |W.mass (ind (U (sx x y i))) - 1 / 10| ≤
      ∑ x, |W.mass (ind (U x)) - 1 / 10| := by
    have hinj : Function.Injective (sx x y) := fun i j h => sx_inj x y hxy i j h
    rw [← Finset.sum_image (s := univ) (g := sx x y)
      (f := fun x => |W.mass (ind (U x)) - 1 / 10|) (fun i _ j _ h => hinj h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have h := fun {a b : ℝ} => half_ineq_two hW hdX hTX heX (a := a) (b := b)
  rw [hβ]
  have hy : U y = U (sx x y 1) := rfl
  rw [hy]
  rw [Fin.sum_univ_six] at hsum
  obtain ⟨n, hn⟩ : ∃ n : Fin 6 → ℝ, ∀ i, n i = W.mass (ind (U (sx x y i))) - 1 / 10 :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ i, W.mass (ind (U (sx x y i))) = 1 / 10 + n i := fun i => by rw [hn]; ring
  simp only [← hn] at hsum
  simp only [hw] at h ⊢
  generalize W.Q (ind T) (ind (U (sx x y 1))) + W.Q (ind T) (ind (U (sx x y 2))) +
        W.Q (ind T) (ind (U (sx x y 3))) + W.Q (ind T) (ind (U (sx x y 4))) +
        W.Q (ind T) (ind (U (sx x y 5))) = J at h ⊢
  generalize W.mass (ind T) = τ at h hτ hτ0 ⊢
  have hL' : |n 0| + |n 1| + |n 2| + |n 3| + |n 4| + |n 5| + τ ≤ L := by linarith
  have a₀ := abs_le.1 (le_refl |n 0|)
  have a₁ := abs_le.1 (le_refl |n 1|)
  have a₂ := abs_le.1 (le_refl |n 2|)
  have a₃ := abs_le.1 (le_refl |n 3|)
  have a₄ := abs_le.1 (le_refl |n 4|)
  have a₅ := abs_le.1 (le_refl |n 5|)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = -(n 1 + n 2 + n 3 + n 4 + n 5 + τ) := ⟨_, rfl⟩
  have b₀ := abs_nonneg (n 0)
  have b₂ := abs_nonneg (n 2)
  rcases le_or_gt 0 φ with h0 | h0
  · have hw0 : 0 < 1 / 10 + n 0 := by linarith
    have hc : φ / (1 / 10 + n 0) * (1 / 10 + n 0) = φ := div_mul_cancel₀ _ hw0.ne'
    have h1 := h (a := φ / (1 / 10 + n 0)) (b := 1) (by positivity)
      ((div_le_one hw0).2 (by linarith)) zero_le_one le_rfl (by rw [hc]; linarith)
    rw [hc] at h1
    have h2 := star_arith₁ (n₁ := n 1) (n₂ := n 2) (n₃ := n 3) (n₄ := n 4) (n₅ := n 5) (J := J)
      (L := L) hτ0 (by linarith) hφ (by linarith)
    linarith
  · have hw2 : 0 < 1 / 10 + n 2 := by linarith
    have hc : (1 / 10 + n 2 + φ) / (1 / 10 + n 2) * (1 / 10 + n 2) = 1 / 10 + n 2 + φ :=
      div_mul_cancel₀ _ hw2.ne'
    have h1 := h (a := 0) (b := (1 / 10 + n 2 + φ) / (1 / 10 + n 2)) le_rfl zero_le_one
      (div_nonneg (by linarith) hw2.le) ((div_le_one hw2).2 (by linarith))
      (by rw [hc]; linarith)
    rw [hc] at h1
    have h2 := star_arith₂ (n₁ := n 1) (n₂ := n 2) (n₃ := n 3) (n₄ := n 4) (n₅ := n 5) (J := J)
      (L := L) hτ0 (by linarith) hφ (by linarith)
    linarith

/-! ### The end of the argument -/

/-- Each label is the second end of three ordered edges. -/
private theorem sum_PAdj (g : Fin 10 → ℝ) :
    ∑ x, ∑ y, (if PAdj x y then g y else 0) = 3 * ∑ y, g y := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h3 : ∀ y, (univ.filter fun x => PAdj x y).card = 3 := by decide +kernel
  rw [← sum_filter, sum_const, h3, nsmul_eq_mul]
  norm_num

/-- There are no parts `U`, with the adjacencies of the Petersen graph, that are nearly balanced
and nearly cover the graph. -/
private theorem no_parts (hW : W.Dense) {U : Fin 10 → Finset V} {S : Finset V}
    (hd : ∀ x y, x ≠ y → Disjoint (U x) (U y)) (hS : ∀ x, Disjoint (U x) S)
    (he : ∀ x y, ¬ PAdj x y → ∀ u ∈ U x, ∀ v ∈ U y, ¬ W.G.Adj u v)
    (h1 : ∑ x, W.mass (ind (U x)) + W.mass (ind S) = 1)
    (hL : ∑ x, |W.mass (ind (U x)) - 1 / 10| + W.mass (ind S) ≤ 7 / 10 ^ 4)
    (hb : ∀ v ∈ S, 45 / 100 ≤ ∑ x, ∑ y, if PAdj x y then
      max 0 (1 / 10 - five (fun u => W.nb (ind (U u)) v) x y) else 0) : False := by
  obtain ⟨L, hLd⟩ : ∃ L, L = ∑ x, |W.mass (ind (U x)) - 1 / 10| + W.mass (ind S) := ⟨_, rfl⟩
  have hs0 : 0 ≤ W.mass (ind S) := W.mass_ind_nonneg S
  have hL0 : 0 ≤ L := by
    rw [hLd]; exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hs0
  obtain ⟨β, hβ⟩ : ∃ β : Fin 10 → Fin 10 → ℝ, ∀ x y, β x y = W.mass (fun v => ind S v *
      max 0 (1 / 10 - five (fun u => W.nb (ind (U u)) v) x y)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 10 → ℝ, ∀ x, n x = W.mass (ind (U x)) - 1 / 10 := ⟨_, fun _ => rfl⟩
  have hβ0 : ∀ x y, 0 ≤ β x y := fun x y => by
    rw [hβ]; exact W.mass_nonneg fun v => mul_nonneg (ind_nonneg S v) (le_max_left _ _)
  have hst : ∀ x y, PAdj x y → n y / 10 + β x y < 3 / 2 * L ^ 2 := fun x y hxy => by
    rw [hn, hβ]
    exact star_ineq hW hd hS he hLd.ge (by rw [hLd]; linarith) hxy
  -- the benefit, integrated over `S`
  have hben : 45 / 100 * W.mass (ind S) ≤ ∑ x, ∑ y, if PAdj x y then β x y else 0 := by
    have e : ∑ x, ∑ y, (if PAdj x y then β x y else 0) = W.mass (fun v => ∑ x, ∑ y,
        ind S v * if PAdj x y then
          max 0 (1 / 10 - five (fun u => W.nb (ind (U u)) v) x y) else 0) := by
      rw [mass_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mass_sum]
      refine sum_congr rfl fun y _ => ?_
      split_ifs
      · exact hβ x y
      · simp [mass_const]
    rw [e, ← mass_smul]
    refine W.mass_mono fun v => ?_
    simp only [← mul_sum]
    by_cases hv : v ∈ S
    · rw [ind_of_mem hv, one_mul, mul_one]; exact hb v hv
    · rw [ind_of_notMem hv]; simp
  have hns : ∑ x, n x = -W.mass (ind S) := by
    simp only [hn, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  have hLn : L = ∑ x, |n x| + W.mass (ind S) := by simp only [hLd, hn]
  -- summing over the thirty ordered edges
  have h30 : ∑ x, ∑ y, (if PAdj x y then n y / 10 + β x y else 0) ≤
      ∑ x, ∑ y, if PAdj x y then 3 / 2 * L ^ 2 else 0 := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split_ifs with hxy
    · exact (hst x y hxy).le
    · exact le_rfl
  have e1 : ∑ x, ∑ y, (if PAdj x y then n y / 10 + β x y else 0) =
      ∑ x, ∑ y, (if PAdj x y then n y / 10 else 0) + ∑ x, ∑ y, if PAdj x y then β x y else 0 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [e1, sum_PAdj (fun y => n y / 10), sum_PAdj (fun _ => 3 / 2 * L ^ 2), ← sum_div, hns] at h30
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h30
  push_cast at h30
  -- each excess is at most `15 L²`
  have hn1 : ∀ y, |n y| ≤ 30 * L ^ 2 - n y := fun y => by
    have hex : ∀ y : Fin 10, ∃ x, PAdj x y := by decide +kernel
    obtain ⟨x, hx⟩ := hex y
    have := hst x y hx
    have := hβ0 x y
    rcases abs_cases (n y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg L]
  have hn2 : ∑ y, |n y| ≤ 300 * L ^ 2 + W.mass (ind S) := by
    have := sum_le_sum fun y (_ : y ∈ univ) => hn1 y
    rw [sum_sub_distrib, hns] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  have hL900 : L ≤ 900 * L ^ 2 := by linarith
  have hLz : L = 0 := by nlinarith
  -- all inequalities are strict
  have h9 := hst 0 9 (by decide)
  have h9' : |n 9| ≤ ∑ y, |n y| := single_le_sum (fun y _ => abs_nonneg (n y)) (mem_univ 9)
  have := hβ0 0 9
  have := neg_abs_le (n 9)
  rw [hLz] at h9 hLn
  norm_num at h9
  linarith

/-! ### The parts `U` -/

/-- There are no edges inside a neighbourhood, so the product of the traces of `v` on two sets is at
most the number of missing edges between them. -/
private theorem nb_mul_nb_le (A B : Finset V) (v : V) :
    W.nb (ind A) v * W.nb (ind B) v ≤
      W.mass (ind A) * W.mass (ind B) - W.Q (ind A) (ind B) := by
  have hA : W.N v ∩ A ⊆ A := inter_subset_right
  have hB : W.N v ∩ B ⊆ B := inter_subset_right
  have eA : ind A = fun u => ind (W.N v ∩ A) u + ind (A \ (W.N v ∩ A)) u := by
    funext u; rw [ind_sdiff hA]; ring
  have eB : ind B = fun u => ind (W.N v ∩ B) u + ind (B \ (W.N v ∩ B)) u := by
    funext u; rw [ind_sdiff hB]; ring
  have h1 : W.Q (ind A) (ind B) = W.Q (ind (W.N v ∩ A)) (ind B) +
      W.Q (ind (A \ (W.N v ∩ A))) (ind B) := by
    rw [← Q_add_left, ← eA]
  have h2 : W.Q (ind (W.N v ∩ A)) (ind B) = W.Q (ind (W.N v ∩ A)) (ind (W.N v ∩ B)) +
      W.Q (ind (W.N v ∩ A)) (ind (B \ (W.N v ∩ B))) := by
    rw [← Q_add_right, ← eB]
  have h3 : W.Q (ind (W.N v ∩ A)) (ind (W.N v ∩ B)) = 0 :=
    W.Q_ind_eq_zero fun a ha b hb hab => W.tri v a b (W.mem_N.1 (mem_inter.1 ha).1) hab
      (W.mem_N.1 (mem_inter.1 hb).1)
  have h4 := W.Q_le_mul (ind_nonneg (A \ (W.N v ∩ A))) (ind_nonneg B)
  have h5 := W.Q_le_mul (ind_nonneg (W.N v ∩ A)) (ind_nonneg (B \ (W.N v ∩ B)))
  rw [W.mass_ind_sdiff hA] at h4
  rw [W.mass_ind_sdiff hB] at h5
  rw [W.nb_ind_eq A, W.nb_ind_eq B]
  nlinarith

/-- The vertices that see more than half of each of the parts adjacent to `x`. -/
private noncomputable def Up (W : WG V) (K : Fin 10 → Finset V) (x : Fin 10) : Finset V :=
  univ.filter fun v => ∀ z, PAdj x z → W.mass (ind (K z)) / 2 < W.nb (ind (K z)) v

private theorem mem_Up {K : Fin 10 → Finset V} {x : Fin 10} {v : V} : v ∈ Up W K x ↔
    ∀ z, PAdj x z → W.mass (ind (K z)) / 2 < W.nb (ind (K z)) v := by simp [Up]

/-- Few vertices of `K x` are not in `Up W K x`. -/
private theorem mass_sdiff_Up {K : Fin 10 → Finset V}
    (ha : ∀ x, 998 / 10000 ≤ W.mass (ind (K x))) (x : Fin 10) :
    W.mass (ind (K x \ Up W K x)) ≤ ∑ z, if PAdj x z then 201 / 10 *
      (W.mass (ind (K x)) * W.mass (ind (K z)) - W.Q (ind (K x)) (ind (K z))) else 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Fin 10 → Finset V, ∀ z, B z = (K x).filter fun v =>
      W.mass (ind (K z)) / 2 ≤ W.mass (ind (K z)) - W.nb (ind (K z)) v := ⟨_, fun _ => rfl⟩
  have h1 : W.mass (ind (K x \ Up W K x)) ≤
      W.mass (fun v => ∑ z, if PAdj x z then ind (B z) v else 0) := by
    refine W.mass_mono fun v => ?_
    have h0 : ∀ z ∈ (univ : Finset (Fin 10)), 0 ≤ if PAdj x z then ind (B z) v else 0 :=
      fun z _ => by split_ifs; exacts [ind_nonneg _ v, le_rfl]
    by_cases hv : v ∈ K x \ Up W K x
    · rw [mem_sdiff, mem_Up] at hv
      obtain ⟨hv1, hv2⟩ := hv
      push Not at hv2
      obtain ⟨z, hz, hz'⟩ := hv2
      have hvB : v ∈ B z := by rw [hB]; exact mem_filter.2 ⟨hv1, by linarith⟩
      refine le_trans ?_ (single_le_sum h0 (mem_univ z))
      rw [ite_eq_left hz, ind_of_mem hvB]
      exact ind_le_one _ v
    · rw [ind_of_notMem hv]; exact sum_nonneg h0
  refine h1.trans ?_
  rw [mass_sum]
  refine sum_le_sum fun z _ => ?_
  split_ifs with hz
  · have h2 := W.markov (A := K x) (F := fun v => W.mass (ind (K z)) - W.nb (ind (K z)) v)
      (c := W.mass (ind (K z)) / 2)
      (t := W.mass (ind (K x)) * W.mass (ind (K z)) - W.Q (ind (K x)) (ind (K z)))
      (fun v _ => sub_nonneg.2 (W.nb_ind_le_mass _ v)) (by
        rw [Q_ind_ind, mul_comm, ← mass_smul, ← mass_sub]
        exact W.mass_mono fun v => by linarith)
    rw [← hB] at h2
    have h3 : W.mass (fun v => ind (B z) v) = W.mass (ind (B z)) := rfl
    have h4 := W.mass_ind_nonneg (B z)
    rw [h3]
    nlinarith [ha z]
  · simp [mass_const]

/-- Each defect is counted twice. -/
private theorem defect_le {K : Fin 10 → Finset V}
    (hM : ∑ x, ∑ y, (if PAdj x y then
      W.mass (ind (K x)) * W.mass (ind (K y)) - W.Q (ind (K x)) (ind (K y)) else 0) ≤
        7 / 10 ^ 6) {x y : Fin 10} (hxy : PAdj x y) :
    W.mass (ind (K x)) * W.mass (ind (K y)) - W.Q (ind (K x)) (ind (K y)) ≤ 35 / 10 ^ 7 := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 10 × Fin 10 → ℝ, ∀ p, f p = if PAdj p.1 p.2 then
      W.mass (ind (K p.1)) * W.mass (ind (K p.2)) - W.Q (ind (K p.1)) (ind (K p.2)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have h0 : ∀ p, 0 ≤ f p := fun p => by
    rw [hf]
    split_ifs
    · exact sub_nonneg.2 (W.Q_le_mul (ind_nonneg _) (ind_nonneg _))
    · exact le_rfl
  have hne : (x, y) ≠ (y, x) := fun h => PAdj_ne x y hxy (Prod.ext_iff.1 h).1
  have h1 : f (x, y) + f (y, x) ≤ ∑ p, f p :=
    add_le_sum (fun p _ => h0 p) (mem_univ _) (mem_univ _) hne
  rw [Fintype.sum_prod_type] at h1
  simp only [hf, hxy, PAdj_symm x y hxy, ite_true] at h1
  rw [W.Q_comm (ind (K y)) (ind (K x)), mul_comm (W.mass (ind (K y)))] at h1
  linarith

/-- The parts are disjoint. -/
private theorem disjoint_Up {K : Fin 10 → Finset V}
    (ha : ∀ x, 998 / 10000 ≤ W.mass (ind (K x)))
    (hc : ∀ v y y', PAdj y y' → W.nb (ind (K y)) v * W.nb (ind (K y')) v ≤ 35 / 10 ^ 7)
    (x y : Fin 10) (hxy : x ≠ y) : Disjoint (Up W K x) (Up W K y) := by
  rw [Finset.disjoint_left]
  intro v hx hy
  obtain ⟨z, z', hz, hz', hzz⟩ := PAdj_sep x y hxy
  have h1 := mem_Up.1 hx z hz
  have h2 := mem_Up.1 hy z' hz'
  have h3 := hc v z z' hzz
  have h4 : 499 / 10000 * (499 / 10000) ≤ W.nb (ind (K z)) v * W.nb (ind (K z')) v :=
    mul_le_mul (by linarith [ha z]) (by linarith [ha z']) (by norm_num) (W.nb_ind_nonneg _ v)
  norm_num at h3 h4
  linarith

/-- There are no edges between parts whose labels are not adjacent. -/
private theorem not_adj_Up {K : Fin 10 → Finset V} (x y : Fin 10) (hxy : ¬ PAdj x y) :
    ∀ u ∈ Up W K x, ∀ v ∈ Up W K y, ¬ W.G.Adj u v := by
  intro u hu v hv
  obtain ⟨z, hz, hz'⟩ := PAdj_common x y hxy
  have h1 := mem_Up.1 hu z hz
  have h2 := mem_Up.1 hv z hz'
  exact W.not_adj_of_nb (A := K z) (by linarith)

/-- The parts and the vertices outside them have total mass one. -/
private theorem mass_parts {U : Fin 10 → Finset V} (hd : ∀ x y, x ≠ y → Disjoint (U x) (U y)) :
    ∑ x, W.mass (ind (U x)) + W.mass (ind (univ.filter fun v => ∀ x, v ∉ U x)) = 1 := by
  rw [← mass_sum, ← mass_add, ← W.mass_const 1]
  congr 1; funext v
  by_cases h : ∃ x, v ∈ U x
  · obtain ⟨x, hx⟩ := h
    have h1 : ∑ y, ind (U y) v = 1 := by
      rw [sum_eq_single x]
      · exact ind_of_mem hx
      · exact fun y _ hy => ind_of_notMem fun hv => Finset.disjoint_left.1 (hd y x hy) hv hx
      · exact fun hn => absurd (mem_univ x) hn
    have h2 : v ∉ univ.filter fun v => ∀ x, v ∉ U x := fun hv => (mem_filter.1 hv).2 x hx
    rw [h1, ind_of_notMem h2, add_zero]
  · push Not at h
    rw [sum_eq_zero fun x _ => ind_of_notMem (h x),
      ind_of_mem (mem_filter.2 ⟨mem_univ v, h⟩), zero_add]

/-- The masses of the two differences of two sets. -/
private theorem mass_sdiff_eq {A B : Finset V} : W.mass (ind (A \ B)) =
    W.mass (ind A) - W.mass (ind B) + W.mass (ind (B \ A)) := by
  rw [← mass_sub, ← mass_add]
  congr 1; funext v
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [ind, hA, hB]

/-- The trace on `A` is at most the trace on `B` plus the mass of `A \ B`. -/
private theorem nb_le_nb_add (A B : Finset V) (v : V) :
    W.nb (ind A) v ≤ W.nb (ind B) v + W.mass (ind (A \ B)) := by
  have h1 : W.nb (ind A) v ≤ W.nb (fun u => ind B u + ind (A \ B) u) v := by
    refine W.nb_mono (fun u => ?_) v
    by_cases hA : u ∈ A <;> by_cases hB : u ∈ B <;> simp [ind, hA, hB]
  rw [nb_add] at h1
  linarith [W.nb_ind_le_mass (A \ B) v]

/-- The total mass of the differences `K x \ Up W K x`. -/
private theorem sum_sdiff_Up {K : Fin 10 → Finset V}
    (ha : ∀ x, 998 / 10000 ≤ W.mass (ind (K x)))
    (hM : ∑ x, ∑ y, (if PAdj x y then
      W.mass (ind (K x)) * W.mass (ind (K y)) - W.Q (ind (K x)) (ind (K y)) else 0) ≤
        7 / 10 ^ 6) : ∑ x, W.mass (ind (K x \ Up W K x)) ≤ 1407 / 10 ^ 7 := by
  refine (sum_le_sum fun x _ => mass_sdiff_Up ha x).trans ?_
  have e : ∑ x, ∑ z, (if PAdj x z then 201 / 10 *
      (W.mass (ind (K x)) * W.mass (ind (K z)) - W.Q (ind (K x)) (ind (K z))) else 0) =
      201 / 10 * ∑ x, ∑ z, if PAdj x z then
        W.mass (ind (K x)) * W.mass (ind (K z)) - W.Q (ind (K x)) (ind (K z)) else 0 := by
    simp only [mul_sum, mul_ite, mul_zero]
  rw [e]
  linarith

/-- Bookkeeping: the parts are nearly balanced, and nearly equal to the sets `K x`. -/
private theorem parts_arith {w a d m : Fin 10 → ℝ} {s : ℝ} (hs : 0 ≤ s) (hw : ∑ x, w x + s = 1)
    (hd0 : ∀ x, 0 ≤ d x) (hd : ∑ x, d x ≤ 1407 / 10 ^ 7) (hwa : ∀ x, 0 ≤ w x - a x + d x)
    (hm0 : ∀ x, 0 ≤ m x) (hma : ∀ x, 1 / 10 - a x ≤ m x) (hm : ∑ x, m x ≤ 2 / 10 ^ 4) :
    (∀ x, w x - a x + d x ≤ 3407 / 10 ^ 7) ∧ ∑ x, |w x - 1 / 10| + s ≤ 7 / 10 ^ 4 := by
  constructor
  · intro x
    refine (single_le_sum (fun y _ => hwa y) (mem_univ x)).trans ?_
    have h1 : ∑ x, (w x - a x + d x) ≤ ∑ x, (w x - 1 / 10 + m x + d x) :=
      sum_le_sum fun x _ => by linarith [hma x]
    refine h1.trans ?_
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; linarith
  · have h1 : ∑ x, |w x - 1 / 10| ≤ ∑ x, (w x - 1 / 10 + 2 * (m x + d x)) :=
      sum_le_sum fun x _ => by
        rcases abs_cases (w x - 1 / 10) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          linarith [hma x, hwa x, hd0 x, hm0 x]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum] at h1
    push_cast at h1; linarith

/-- A weighted triangle-free graph close to the balanced blow-up of the Petersen graph has a
fractional half spanning at most `1/50`. -/
theorem petersen_local {K : Fin 10 → Finset V} (hd : ∀ x y, x ≠ y → Disjoint (K x) (K y))
    (hle : ∀ x, W.mass (ind (K x)) ≤ 101 / 1000)
    (hA : ∑ x, max 0 (1 / 10 - W.mass (ind (K x))) ≤ 2 / 10 ^ 4)
    (hM : ∑ x, ∑ y, (if PAdj x y then
      W.mass (ind (K x)) * W.mass (ind (K y)) - W.Q (ind (K x)) (ind (K y)) else 0) ≤
        7 / 10 ^ 6) : ¬ W.Dense := by
  intro hW
  -- the disjointness of the sets `K x` is not needed
  have _ := hd
  have ha : ∀ x, 998 / 10000 ≤ W.mass (ind (K x)) := fun x => by
    have h1 : max 0 (1 / 10 - W.mass (ind (K x))) ≤ 2 / 10 ^ 4 :=
      (single_le_sum (f := fun x => max 0 (1 / 10 - W.mass (ind (K x))))
        (fun x _ => le_max_left _ _) (mem_univ x)).trans hA
    have h2 := (le_max_right 0 (1 / 10 - W.mass (ind (K x)))).trans h1
    norm_num at h2
    linarith
  have hc : ∀ v y y', PAdj y y' → W.nb (ind (K y)) v * W.nb (ind (K y')) v ≤ 35 / 10 ^ 7 :=
    fun v y y' h => (nb_mul_nb_le _ _ v).trans (defect_le hM h)
  have hUd := disjoint_Up ha hc
  have hT := mass_parts (W := W) hUd
  -- the parts `Up W K x` are nearly balanced and nearly equal to `K x`
  obtain ⟨hν, hL⟩ := parts_arith (w := fun x => W.mass (ind (Up W K x)))
    (a := fun x => W.mass (ind (K x))) (d := fun x => W.mass (ind (K x \ Up W K x)))
    (m := fun x => max 0 (1 / 10 - W.mass (ind (K x))))
    (W.mass_ind_nonneg _) hT (fun x => W.mass_ind_nonneg _) (sum_sdiff_Up ha hM)
    (fun x => by simp only [← mass_sdiff_eq]; exact W.mass_ind_nonneg _)
    (fun x => le_max_left _ _) (fun x => le_max_right _ _) hA
  simp only [← mass_sdiff_eq] at hν
  refine no_parts hW hUd (fun x => ?_) not_adj_Up hT hL fun v hv => ?_
  · rw [Finset.disjoint_left]
    exact fun v hvx hv => (mem_filter.1 hv).2 x hvx
  · have hκ : ∀ u, W.nb (ind (Up W K u)) v ≤ W.nb (ind (K u)) v + 3407 / 10 ^ 7 := fun u =>
      (nb_le_nb_add _ (K u) v).trans (by linarith [hν u])
    refine benefit (fun u => (W.nb_ind_le_mass _ v).trans (W.mass_ind_le_one _))
      (fun y y' hyy h1 h2 => ?_) fun x₀ => ?_
    · have h3 := hc v y y' hyy
      have h4 : 1 / 500 * (1 / 500) ≤ W.nb (ind (K y)) v * W.nb (ind (K y')) v := by
        have h5 := h1.trans (hκ y)
        have h6 := h2.trans (hκ y')
        norm_num at h5 h6
        exact mul_le_mul (by linarith) (by linarith) (by norm_num) (W.nb_ind_nonneg _ v)
      norm_num at h3 h4
      linarith
    · have h1 : v ∉ Up W K x₀ := (mem_filter.1 hv).2 x₀
      rw [mem_Up] at h1
      push Not at h1
      obtain ⟨z, hz, hz'⟩ := h1
      refine ⟨z, hz, (hκ z).trans ?_⟩
      have := hle z
      norm_num
      linarith

end WG

end Erdos128
