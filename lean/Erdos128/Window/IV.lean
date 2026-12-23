import Erdos128.Window.Star

/-!
# The bounds for the degrees towards the two sides (Lemma 4.3)
-/

namespace Erdos128

open Finset
open scoped Classical

/-- Greedy filling of the four regions of `I`, of masses `r₁, x, y, r₄` and costs
`0 ≤ α ≤ β ≤ α + β`, with the total mass `3/10 - σ`: the cost is at most `1/50 - σ²/2` up to a
multiple of `10⁻¹³`. -/
private theorem fill_num {r₁ x y r₄ α β σ : ℝ} (hr₁ : 0 ≤ r₁) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x ≤ 1 / 10 + 5 / 10 ^ 13) (hxy : x ≤ y + 2 / 10 ^ 13)
    (hk : 1 / 5 - 1 / 10 ^ 13 ≤ r₁ + x) (htot : 3 / 10 ≤ r₁ + x + y + r₄) (hr₄ : 0 ≤ r₄)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hs : α + β = 1 / 5 + σ) (hσ : 64 / 10 ^ 8 < σ)
    (hσ' : σ ≤ 3 / 10) :
    ∃ y₁ y₂ y₃ y₄ : ℝ, (0 ≤ y₁ ∧ y₁ ≤ r₁) ∧ (0 ≤ y₂ ∧ y₂ ≤ x) ∧ (0 ≤ y₃ ∧ y₃ ≤ y) ∧
      (0 ≤ y₄ ∧ y₄ ≤ r₄) ∧ y₁ + y₂ + y₃ + y₄ = 3 / 10 - σ ∧
      α * y₂ + β * y₃ + (α + β) * y₄ + 1 / 2 / 10 ^ 13 ≤ 1 / 50 := by
  have hσ2 : 0 ≤ (σ - 64 / 10 ^ 8) * (σ - 64 / 10 ^ 8) := mul_self_nonneg _
  have hα' : α ≤ 1 / 10 + σ / 2 := by linarith
  have hβ' : 1 / 10 + σ / 2 ≤ β := by linarith
  rcases le_or_gt (r₁ + x) (3 / 10 - σ) with h1 | h1
  · rcases le_or_gt (3 / 10 - σ - r₁ - x) y with h2 | h2
    · -- the first two regions and a part of the third
      refine ⟨r₁, x, 3 / 10 - σ - r₁ - x, 0, ⟨hr₁, le_rfl⟩, ⟨hx, le_rfl⟩, ⟨by linarith, h2⟩,
        ⟨le_rfl, hr₄⟩, by ring, ?_⟩
      have h3 : α * x ≤ α * (1 / 10 + 5 / 10 ^ 13) := mul_le_mul_of_nonneg_left hx1 hα
      have h4 : β * (3 / 10 - σ - r₁ - x) ≤ β * (1 / 10 - σ + 1 / 10 ^ 13) :=
        mul_le_mul_of_nonneg_left (by linarith) (hα.trans hαβ)
      have h5 : (1 / 10 + σ / 2) * σ ≤ β * σ := mul_le_mul_of_nonneg_right hβ' (by linarith)
      have h6 : β = 1 / 5 + σ - α := by linarith
      rw [h6] at h4 h5 ⊢
      norm_num at *
      nlinarith
    · -- the first three regions and a part of the last
      refine ⟨r₁, x, y, 3 / 10 - σ - r₁ - x - y, ⟨hr₁, le_rfl⟩, ⟨hx, le_rfl⟩, ⟨hy, le_rfl⟩,
        ⟨by linarith, by linarith⟩, by ring, ?_⟩
      have h3 : α * (x - y) ≤ α * (2 / 10 ^ 13) := mul_le_mul_of_nonneg_left (by linarith) hα
      have h4 : (1 / 5 + σ) * (3 / 10 - σ - r₁ - x) ≤ (1 / 5 + σ) * (1 / 10 - σ + 1 / 10 ^ 13) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h6 : β = 1 / 5 + σ - α := by linarith
      rw [h6]
      norm_num at *
      nlinarith
  · rcases le_or_gt (3 / 10 - σ) r₁ with h2 | h2
    · -- a part of the first region
      exact ⟨3 / 10 - σ, 0, 0, 0, ⟨by linarith, h2⟩, ⟨le_rfl, hx⟩, ⟨le_rfl, hy⟩, ⟨le_rfl, hr₄⟩,
        by ring, by norm_num⟩
    · -- the first region and a part of the second
      refine ⟨r₁, 3 / 10 - σ - r₁, 0, 0, ⟨hr₁, le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl, hy⟩,
        ⟨le_rfl, hr₄⟩, by ring, ?_⟩
      have h3 : α * (3 / 10 - σ - r₁) ≤ (1 / 10 + σ / 2) * (1 / 5 - σ + 6 / 10 ^ 13) :=
        mul_le_mul hα' (by norm_num at *; linarith) (by linarith) (by linarith)
      norm_num at *
      nlinarith

/-- A part of mass `y` of a region of mass `r`, as a multiple of the region. -/
private theorem exists_frac {r y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * r = y := by
  rcases (h0.trans h1).eq_or_lt with hr | hr
  · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
  · exact ⟨y / r, div_nonneg h0 hr.le, (div_le_one hr).2 h1, div_mul_cancel₀ _ hr.ne'⟩

/-- A set splits another one into two parts. -/
private theorem ind_inter_add_sdiff {V : Type*} (A B : Finset V) (v : V) :
    ind (A ∩ B) v + ind (A \ B) v = ind A v := by
  by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ B <;> simp [ind, h1, h2]

namespace WG

section
variable {V : Type*} [Fintype V] (W : WG V)

/-- A set splits a region into two parts. -/
private theorem mass_inter_add_sdiff (A B : Finset V) :
    W.mass (ind (A ∩ B)) + W.mass (ind (A \ B)) = W.mass (ind A) := by
  rw [← mass_add]; exact congrArg _ (funext (ind_inter_add_sdiff A B))

/-- The edges between `P` and a set almost not seen by `P`, split into two parts. -/
private theorem Q_P_le {P A T : Finset V} {c : ℝ} (hPA : ∀ y ∈ P, W.nb (ind A) y ≤ c) :
    W.Q (ind P) (ind (A ∩ T)) + W.Q (ind P) (ind (A \ T)) ≤ c * W.mass (ind P) := by
  have h1 : W.Q (ind P) (ind (A ∩ T)) + W.Q (ind P) (ind (A \ T)) = W.Q (ind P) (ind A) := by
    rw [← Q_add_right]; exact congrArg _ (funext (ind_inter_add_sdiff A T))
  rw [h1, Q_eq_mass, ← mass_smul]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ P
  · rw [ind_of_mem hv]; linarith [hPA v hv]
  · simp [ind_of_notMem hv]

end

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

/-- Under `Dense`, completing an independent set `A` in `C` to a half by a function `F` on `I`. -/
private theorem half_indep (h : W.Dense) {A : Finset V} (hA : W.IsIndep A) (hAC : A ⊆ S.C)
    {F : V → ℝ} (F0 : ∀ v, 0 ≤ F v) (F1 : ∀ v, F v ≤ 1) (hF : ∀ v, v ∉ S.I → F v = 0)
    (hm : W.mass (ind A) + W.mass F = 1 / 2) : 1 / 50 < W.Q (ind A) F := by
  have hf := h (fun v => ind A v + F v) (fun v => add_nonneg (ind_nonneg A v) (F0 v))
    (fun v => by
      by_cases hv : v ∈ S.I
      · rw [ind_of_notMem fun h' => Finset.disjoint_left.1 S.disj_IC hv (hAC h'), zero_add]
        exact F1 v
      · rw [hF v hv, add_zero]; exact ind_le_one A v)
    (by rw [mass_add, hm])
  have hFF : W.Q F F = 0 := W.Q_eq_zero fun u v huv => by
    by_cases hu : u ∈ S.I
    · by_cases hv : v ∈ S.I
      · exact absurd huv (S.indep_I u hu v hv)
      · exact Or.inr (hF v hv)
    · exact Or.inl (hF u hu)
  simp only [Q_add_left, Q_add_right] at hf
  rw [W.Q_comm F (ind A), hFF, W.Q_ind_eq_zero hA] at hf
  linarith

/-- There are no edges between `P` and `K w`. -/
private theorem cross_indep {K₀ P : Finset V} {w : V} (hw : w ∈ S.C) (hK : K₀ ⊆ S.I)
    (hK2 : W.mass (ind K₀) ≤ 1 / 5 + 1 / 10 ^ 13 - S.e) (hPC : P ⊆ S.C)
    (hPK : ∀ y ∈ P, W.nb (ind (S.I \ K₀)) y ≤ 2 / 10 ^ 13)
    (hg : W.nb (ind K₀) w ≤ W.mass (ind K₀) / 2 + 2 / 10 ^ 13) :
    ∀ u ∈ P, ∀ v ∈ S.K w, ¬ W.G.Adj u v := by
  intro u hu v hv huv
  obtain ⟨hwv, hvC⟩ := S.mem_K.1 hv
  -- `u, v` share no neighbour in `K₀`, and `w, v` share none in `I \ K₀`
  have h1 := W.nb_add_nb_le (ind_nonneg K₀) huv
  have h2 := W.nb_add_nb_le (ind_nonneg (S.I \ K₀)) hwv
  have h3 := hPK u hu
  rw [W.nb_ind_sdiff hK] at h3
  rw [W.nb_ind_sdiff hK, W.nb_ind_sdiff hK, W.mass_ind_sdiff hK, S.mass_I] at h2
  have h4 := S.b_ge u (hPC hu)
  have h5 := S.b_ge v hvC
  have h6 := S.b_ge w hw
  have h7 := S.e_pos
  norm_num at h1 h2 h3 h4 h5 h6 hg hK2
  linarith

/-- `P ∪ K w` is independent. -/
private theorem union_indep {K₀ P : Finset V} {w : V} (hw : w ∈ S.C) (hK : K₀ ⊆ S.I)
    (hK2 : W.mass (ind K₀) ≤ 1 / 5 + 1 / 10 ^ 13 - S.e) (hP : W.IsIndep P) (hPC : P ⊆ S.C)
    (hPK : ∀ y ∈ P, W.nb (ind (S.I \ K₀)) y ≤ 2 / 10 ^ 13)
    (hg : W.nb (ind K₀) w ≤ W.mass (ind K₀) / 2 + 2 / 10 ^ 13) : W.IsIndep (P ∪ S.K w) := by
  have hc := S.cross_indep hw hK hK2 hPC hPK hg
  intro u hu v hv huv
  rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
  · exact hP u hu v hv huv
  · exact hc u hu v hv huv
  · exact hc v hv u hu huv.symm
  · exact S.K_indep w u hu v hv huv

/-- The mass of a part of `I` inside the trace of `w`. -/
private theorem mass_inter_tr {A : Finset V} (hA : A ⊆ S.I) (w : V) :
    W.mass (ind (A ∩ S.tr w)) = W.nb (ind A) w := by
  rw [nb_ind_eq]; congr 2
  ext v
  rw [mem_inter, mem_inter, S.mem_tr, W.mem_N]
  exact ⟨fun hv => ⟨hv.2.1, hv.1⟩, fun hv => ⟨hv.2, hv.1, hA hv.2⟩⟩

/-- There are no edges between `K w` and the trace of `w`. -/
private theorem Q_K_tr {B : Finset V} {w : V} (hB : B ⊆ S.K w) (A : Finset V) :
    W.Q (ind B) (ind (A ∩ S.tr w)) = 0 :=
  W.Q_ind_eq_zero fun u hu v hv huv =>
    W.tri w u v (S.mem_K.1 (hB hu)).1 huv (S.mem_tr.1 (mem_inter.1 hv).2).1

/-- The cost of a half made of `P ∪ K w` and of parts of the masses `y₁, …, y₄` of the four regions
into which `K₀` and the trace of `w` divide `I`. -/
private theorem cost_lt (h : W.Dense) {K₀ P : Finset V} {w : V} (hK : K₀ ⊆ S.I) (hPC : P ⊆ S.C)
    (hPK : ∀ y ∈ P, W.nb (ind (S.I \ K₀)) y ≤ 2 / 10 ^ 13) (hA : W.IsIndep (P ∪ S.K w))
    {y₁ y₂ y₃ y₄ : ℝ}
    (h₁ : 0 ≤ y₁ ∧ y₁ ≤ W.mass (ind ((S.I \ K₀) ∩ S.tr w)))
    (h₂ : 0 ≤ y₂ ∧ y₂ ≤ W.mass (ind ((S.I \ K₀) \ S.tr w)))
    (h₃ : 0 ≤ y₃ ∧ y₃ ≤ W.mass (ind (K₀ ∩ S.tr w)))
    (h₄ : 0 ≤ y₄ ∧ y₄ ≤ W.mass (ind (K₀ \ S.tr w)))
    (hm : W.mass (ind (P ∪ S.K w)) + (y₁ + y₂ + (y₃ + y₄)) = 1 / 2) :
    1 / 50 < 2 / 10 ^ 13 * W.mass (ind P) + W.mass (ind (S.K w \ P)) * y₂ + W.mass (ind P) * y₃ +
      (W.mass (ind P) + W.mass (ind (S.K w \ P))) * y₄ := by
  obtain ⟨t₁, a₁, b₁, c₁⟩ := exists_frac h₁.1 h₁.2
  obtain ⟨t₂, a₂, b₂, c₂⟩ := exists_frac h₂.1 h₂.2
  obtain ⟨t₃, a₃, b₃, c₃⟩ := exists_frac h₃.1 h₃.2
  obtain ⟨t₄, a₄, b₄, c₄⟩ := exists_frac h₄.1 h₄.2
  have hD := S.half_indep h hA (union_subset hPC (S.K_subset w))
    (F := fun v => t₁ * ind ((S.I \ K₀) ∩ S.tr w) v + t₂ * ind ((S.I \ K₀) \ S.tr w) v +
      (t₃ * ind (K₀ ∩ S.tr w) v + t₄ * ind (K₀ \ S.tr w) v))
    (fun v => add_nonneg
      (add_nonneg (mul_nonneg a₁ (ind_nonneg _ v)) (mul_nonneg a₂ (ind_nonneg _ v)))
      (add_nonneg (mul_nonneg a₃ (ind_nonneg _ v)) (mul_nonneg a₄ (ind_nonneg _ v))))
    (fun v => by
      by_cases v1 : v ∈ S.I <;> by_cases v2 : v ∈ K₀ <;> by_cases v3 : v ∈ S.tr w <;>
        simp [ind, v1, v2, v3, b₁, b₂, b₃, b₄])
    (fun v hv => by
      have v2 : v ∉ K₀ := fun h' => hv (hK h')
      simp [ind, hv, v2])
    (by simp only [mass_add, mass_smul]; rw [c₁, c₂, c₃, c₄]; exact hm)
  -- the edges at `P ∪ K w`, counted separately at `P` and at the rest of `K w`
  have hU : ind (P ∪ S.K w) = fun v => ind P v + ind (S.K w \ P) v := by
    rw [← union_sdiff_self_eq_union]; exact funext (ind_union disjoint_sdiff)
  rw [hU] at hD
  simp only [Q_add_left, Q_add_right, Q_smul_right] at hD
  rw [S.Q_K_tr sdiff_subset, S.Q_K_tr sdiff_subset] at hD
  have e12 := W.Q_P_le (T := S.tr w) hPK
  have q1 := W.Q_nonneg (ind_nonneg P) (ind_nonneg ((S.I \ K₀) ∩ S.tr w))
  have q2 := W.Q_nonneg (ind_nonneg P) (ind_nonneg ((S.I \ K₀) \ S.tr w))
  have e1 := mul_le_of_le_one_left q1 b₁
  have e2 := mul_le_of_le_one_left q2 b₂
  have e3 := mul_le_mul_of_nonneg_left
    (W.Q_le_mul (ind_nonneg P) (ind_nonneg (K₀ ∩ S.tr w))) a₃
  have e4 := mul_le_mul_of_nonneg_left
    (W.Q_le_mul (ind_nonneg P) (ind_nonneg (K₀ \ S.tr w))) a₄
  have e5 := mul_le_mul_of_nonneg_left
    (W.Q_le_mul (ind_nonneg (S.K w \ P)) (ind_nonneg ((S.I \ K₀) \ S.tr w))) a₂
  have e6 := mul_le_mul_of_nonneg_left
    (W.Q_le_mul (ind_nonneg (S.K w \ P)) (ind_nonneg (K₀ \ S.tr w))) a₄
  rw [← c₂, ← c₃, ← c₄]
  nlinarith

/-- The common part of `iv_left` and `iv_right`: `K₀` is almost half of `I`, the vertices of `P` see
almost only `K₀`, and `w` sees at most half of `K₀`. -/
private theorem iv_core (h : W.Dense) {K₀ P : Finset V} {w : V} (hw : w ∈ S.C) (hK : K₀ ⊆ S.I)
    (hK1 : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind K₀))
    (hK2 : W.mass (ind K₀) ≤ 1 / 5 + 1 / 10 ^ 13 - S.e) (hP : W.IsIndep P) (hPC : P ⊆ S.C)
    (hPm : W.mass (ind P) ≤ 1 / 5 + 9 / 10 ^ 13)
    (hPK : ∀ y ∈ P, W.nb (ind (S.I \ K₀)) y ≤ 2 / 10 ^ 13)
    (hg : W.nb (ind K₀) w ≤ W.mass (ind K₀) / 2 + 2 / 10 ^ 13) :
    W.mass (ind (P ∪ S.K w)) ≤ 1 / 5 + 64 / 10 ^ 8 := by
  by_contra hc
  push Not at hc
  have hA := S.union_indep hw hK hK2 hP hPC hPK hg
  have hU : W.mass (ind (P ∪ S.K w)) = W.mass (ind P) + W.mass (ind (S.K w \ P)) := by
    rw [← mass_ind_union _ disjoint_sdiff, union_sdiff_self_eq_union]
  have hm : W.mass (ind (S.K w \ P)) ≤ 1 / 5 + 7 / 10 ^ 13 :=
    (W.mass_ind_mono sdiff_subset).trans (by rw [S.mass_K]; exact S.n_le h hw)
  have p0 := W.mass_ind_nonneg P
  have m0 := W.mass_ind_nonneg (S.K w \ P)
  -- the masses of the four regions
  have r3 := S.mass_inter_tr hK w
  have r1 := S.mass_inter_tr (A := S.I \ K₀) sdiff_subset w
  rw [W.nb_ind_sdiff hK] at r1
  have s12 := W.mass_inter_add_sdiff (S.I \ K₀) (S.tr w)
  rw [W.mass_ind_sdiff hK, S.mass_I] at s12
  have s34 := W.mass_inter_add_sdiff K₀ (S.tr w)
  have n1 := W.mass_ind_nonneg ((S.I \ K₀) ∩ S.tr w)
  have n2 := W.mass_ind_nonneg ((S.I \ K₀) \ S.tr w)
  have n3 := W.mass_ind_nonneg (K₀ ∩ S.tr w)
  have n4 := W.mass_ind_nonneg (K₀ \ S.tr w)
  have b1 := S.b_ge w hw
  have b2 := S.b_le w hw
  have e0 := S.e_pos
  have e1 : S.e ≤ 1 / 10 ^ 13 := S.e_le.trans (by norm_num)
  obtain ⟨y₁, y₂, y₃, y₄, h₁, h₂, h₃, h₄, hy, hcost⟩ : ∃ y₁ y₂ y₃ y₄ : ℝ,
      (0 ≤ y₁ ∧ y₁ ≤ W.mass (ind ((S.I \ K₀) ∩ S.tr w))) ∧
      (0 ≤ y₂ ∧ y₂ ≤ W.mass (ind ((S.I \ K₀) \ S.tr w))) ∧
      (0 ≤ y₃ ∧ y₃ ≤ W.mass (ind (K₀ ∩ S.tr w))) ∧
      (0 ≤ y₄ ∧ y₄ ≤ W.mass (ind (K₀ \ S.tr w))) ∧
      y₁ + y₂ + y₃ + y₄ = 1 / 2 - W.mass (ind (P ∪ S.K w)) ∧
      W.mass (ind (S.K w \ P)) * y₂ + W.mass (ind P) * y₃ +
        (W.mass (ind P) + W.mass (ind (S.K w \ P))) * y₄ + 1 / 2 / 10 ^ 13 ≤ 1 / 50 := by
    generalize W.mass (ind (P ∪ S.K w)) = q at *
    generalize W.mass (ind P) = p at *
    generalize W.mass (ind (S.K w \ P)) = m at *
    generalize W.mass (ind ((S.I \ K₀) ∩ S.tr w)) = ρ₁ at *
    generalize W.mass (ind ((S.I \ K₀) \ S.tr w)) = ρ₂ at *
    generalize W.mass (ind (K₀ ∩ S.tr w)) = ρ₃ at *
    generalize W.mass (ind (K₀ \ S.tr w)) = ρ₄ at *
    rcases le_total m p with hmp | hmp
    · obtain ⟨y₁, y₂, y₃, y₄, h₁, h₂, h₃, h₄, hy, hcost⟩ :=
        fill_num (r₁ := ρ₁) (x := ρ₂) (y := ρ₃) (r₄ := ρ₄) (α := m) (β := p) (σ := q - 1 / 5)
          n1 n2 n3 (by linarith) (by linarith) (by linarith) (by linarith) n4 m0 hmp
          (by linarith) (by linarith) (by linarith)
      exact ⟨y₁, y₂, y₃, y₄, h₁, h₂, h₃, h₄, by linarith, by linarith⟩
    · obtain ⟨y₁, y₃, y₂, y₄, h₁, h₃, h₂, h₄, hy, hcost⟩ :=
        fill_num (r₁ := ρ₁) (x := ρ₃) (y := ρ₂) (r₄ := ρ₄) (α := p) (β := m) (σ := q - 1 / 5)
          n1 n3 n2 (by linarith) (by linarith) (by linarith) (by linarith) n4 p0 hmp
          (by linarith) (by linarith) (by linarith)
      exact ⟨y₁, y₂, y₃, y₄, h₁, h₂, h₃, h₄, by linarith, by linarith⟩
  have := S.cost_lt h hK hPC hPK hA h₁ h₂ h₃ h₄ (by linarith)
  linarith

/-- If `y` is adjacent to `z`, it has no neighbours in the trace of `z`. -/
private theorem nb_tr_eq_zero' {z y : V} (hzy : W.G.Adj z y) : W.nb (ind (S.tr z)) y = 0 := by
  have h1 := W.nb_add_nb_le (ind_nonneg (S.tr z)) hzy
  have h2 : W.nb (ind (S.tr z)) z = W.mass (ind (S.tr z)) := by
    rw [nb_ind_eq]; congr 2
    exact inter_eq_right.2 inter_subset_left
  have h3 := W.nb_ind_nonneg (S.tr z) y
  linarith

/-- Lemma 4.3 (a), on the side of `z`. -/
theorem iv_left (h : W.Dense) {z w : V} (hz : z ∈ S.C) (hw : w ∈ S.C)
    (hzw : W.nb (ind (S.tr z)) w ≤ W.mass (ind (S.tr z)) / 2) :
    W.mass (ind (S.Pi z ∪ S.K w)) ≤ 1 / 5 + 64 / 10 ^ 8 :=
  S.iv_core h hw (S.tr_subset z)
    (by rw [S.mass_tr]; linarith [S.b_ge z hz, S.e_pos])
    (by rw [S.mass_tr]; exact S.b_le z hz)
    (S.Pi_indep hz) (S.Pi_subset z) (S.mass_Pi_le h hz) (fun _ hy => (mem_filter.1 hy).2)
    (hzw.trans (le_add_of_nonneg_right (by norm_num)))

/-- Lemma 4.3 (b), on the opposite side. -/
theorem iv_right (h : W.Dense) {z w : V} (hz : z ∈ S.C) (hw : w ∈ S.C)
    (hzw : W.mass (ind (S.tr z)) / 2 ≤ W.nb (ind (S.tr z)) w) :
    W.mass (ind (S.K z ∪ S.K w)) ≤ 1 / 5 + 64 / 10 ^ 8 := by
  have hI := S.mass_I
  have e0 := S.e_pos
  have z1 := S.b_ge z hz
  have z2 := S.b_le z hz
  have w2 := S.b_le w hw
  rw [S.mass_tr] at hzw
  refine S.iv_core h hw (K₀ := S.I \ S.tr z) sdiff_subset ?_ ?_ (S.K_indep z) (S.K_subset z) ?_
    (fun y hy => ?_) ?_
  · rw [W.mass_ind_sdiff (S.tr_subset z), S.mass_tr]; linarith
  · rw [W.mass_ind_sdiff (S.tr_subset z), S.mass_tr]; linarith
  · rw [S.mass_K]; exact (S.n_le h hz).trans (by norm_num)
  · rw [Finset.sdiff_sdiff_eq_self (S.tr_subset z), S.nb_tr_eq_zero' (S.mem_K.1 hy).1]
    norm_num
  · rw [W.nb_ind_sdiff (S.tr_subset z), W.mass_ind_sdiff (S.tr_subset z), S.mass_tr]
    norm_num at *
    linarith

end Setup

end WG

end Erdos128
