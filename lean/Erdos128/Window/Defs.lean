import Erdos128.Independent

/-!
# The window below `2/5`: definitions and common tools

`IsIndep` is independence, `Setup` is the output of Section 3 (an almost exact structure outside a
maximum independent set `I`), `tr z` is the trace of `z` on `I`, `K z` the neighbourhood of `z`
inside `C`, `n z` its mass and `Pi z` the side of `z`.  `PAdj` is the Petersen graph on `Fin 10`.
-/

namespace Erdos128

open Finset
open scoped Classical

/-! ### Indicators -/

section ind
variable {V : Type*}

theorem ind_mono {A B : Finset V} (h : A ⊆ B) (v : V) : ind A v ≤ ind B v := by
  by_cases hv : v ∈ A
  · rw [ind_of_mem hv, ind_of_mem (h hv)]
  · rw [ind_of_notMem hv]; exact ind_nonneg B v

theorem ind_union {A B : Finset V} (h : Disjoint A B) (v : V) :
    ind (A ∪ B) v = ind A v + ind B v := by
  by_cases hA : v ∈ A
  · have hB : v ∉ B := Finset.disjoint_left.1 h hA
    simp [ind, hA, hB]
  · by_cases hB : v ∈ B <;> simp [ind, hA, hB]

theorem ind_inter (A B : Finset V) (v : V) : ind (A ∩ B) v = ind A v * ind B v := by
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [ind, hA, hB]

theorem ind_sdiff {A B : Finset V} (h : B ⊆ A) (v : V) : ind (A \ B) v = ind A v - ind B v := by
  by_cases hB : v ∈ B
  · simp [ind, hB, h hB]
  · by_cases hA : v ∈ A <;> simp [ind, hA, hB]

end ind

namespace WG

variable {V : Type*} [Fintype V] (W : WG V)

/-- Independent sets. -/
def IsIndep (A : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ A, ¬ W.G.Adj u v

variable {W}

theorem IsIndep.mono {A B : Finset V} (h : W.IsIndep B) (hAB : A ⊆ B) : W.IsIndep A :=
  fun u hu v hv => h u (hAB hu) v (hAB hv)

variable (W)

/-! ### Mass and neighbourhoods of finite sets -/

theorem mass_ind_mono {A B : Finset V} (h : A ⊆ B) : W.mass (ind A) ≤ W.mass (ind B) :=
  W.mass_mono (ind_mono h)

theorem mass_ind_nonneg (A : Finset V) : 0 ≤ W.mass (ind A) := W.mass_nonneg (ind_nonneg A)

theorem mass_ind_union {A B : Finset V} (h : Disjoint A B) :
    W.mass (ind (A ∪ B)) = W.mass (ind A) + W.mass (ind B) := by
  rw [← mass_add]; exact congrArg _ (funext (ind_union h))

theorem mass_ind_sdiff {A B : Finset V} (h : B ⊆ A) :
    W.mass (ind (A \ B)) = W.mass (ind A) - W.mass (ind B) := by
  rw [← mass_sub]; exact congrArg _ (funext (ind_sdiff h))

theorem mass_ind_union_le (A B : Finset V) :
    W.mass (ind (A ∪ B)) ≤ W.mass (ind A) + W.mass (ind B) := by
  rw [← mass_add]
  refine W.mass_mono fun v => ?_
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [ind, hA, hB]

theorem mass_ind_univ : W.mass (ind (univ : Finset V)) = 1 := by
  rw [← W.mass_const 1]; exact congrArg _ (funext fun v => ind_of_mem (mem_univ v))

theorem nb_ind_nonneg (A : Finset V) (v : V) : 0 ≤ W.nb (ind A) v := W.nb_nonneg (ind_nonneg A) v

theorem nb_ind_mono {A B : Finset V} (h : A ⊆ B) (v : V) : W.nb (ind A) v ≤ W.nb (ind B) v :=
  W.nb_mono (ind_mono h) v

theorem nb_ind_union {A B : Finset V} (h : Disjoint A B) (v : V) :
    W.nb (ind (A ∪ B)) v = W.nb (ind A) v + W.nb (ind B) v := by
  rw [← nb_add]; exact congrArg (fun g => W.nb g v) (funext (ind_union h))

theorem nb_ind_sdiff {A B : Finset V} (h : B ⊆ A) (v : V) :
    W.nb (ind (A \ B)) v = W.nb (ind A) v - W.nb (ind B) v := by
  rw [← nb_sub]; exact congrArg (fun g => W.nb g v) (funext (ind_sdiff h))

/-- `nb (ind A) v` is the mass of `N v ∩ A`. -/
theorem nb_ind_eq (A : Finset V) (v : V) : W.nb (ind A) v = W.mass (ind (W.N v ∩ A)) := by
  rw [nb_eq_mass]; exact congrArg _ (funext fun u => (ind_inter _ _ u).symm)

theorem nb_ind_le_mass (A : Finset V) (v : V) : W.nb (ind A) v ≤ W.mass (ind A) :=
  W.nb_le_mass (ind_nonneg A) v

/-- Two vertices whose traces on `A` are together larger than `A` are not adjacent. -/
theorem not_adj_of_nb {A : Finset V} {u v : V}
    (h : W.mass (ind A) < W.nb (ind A) u + W.nb (ind A) v) : ¬ W.G.Adj u v :=
  fun huv => absurd (W.nb_add_nb_le (ind_nonneg A) huv) (not_le.2 h)

/-- No edges between the supports, hence the form vanishes. -/
theorem Q_ind_eq_zero {A B : Finset V} (h : ∀ u ∈ A, ∀ v ∈ B, ¬ W.G.Adj u v) :
    W.Q (ind A) (ind B) = 0 := by
  refine W.Q_eq_zero fun u v huv => ?_
  by_cases hu : u ∈ A
  · exact Or.inr (ind_of_notMem fun hv => h u hu v hv huv)
  · exact Or.inl (ind_of_notMem hu)

theorem Q_ind_ind (A B : Finset V) :
    W.Q (ind A) (ind B) = W.mass (fun v => ind A v * W.nb (ind B) v) := rfl

/-! ### Scaling, averaging, Markov -/

variable {W}

/-- Under `Dense`, functions of mass at least `1/2` also span more than `1/50`. -/
theorem Dense.of_mass_ge (h : W.Dense) {g : V → ℝ} (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1)
    (hm : 1 / 2 ≤ W.mass g) : 1 / 25 < W.Q g g := by
  set M := W.mass g with hM
  have hM0 : 0 < M := by linarith
  have hc0 : 0 ≤ 1 / (2 * M) := by positivity
  have hc1 : 1 / (2 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 := h (fun v => 1 / (2 * M) * g v) (fun v => mul_nonneg hc0 (h0 v))
    (fun v => (mul_le_of_le_one_left (h0 v) hc1).trans (h1 v)) (by rw [mass_smul, ← hM]; field_simp)
  rw [Q_smul_left, Q_smul_right] at h2
  have h3 : 0 ≤ W.Q g g := W.Q_nonneg h0 h0
  have h4 : 1 / (2 * M) * W.Q g g ≤ W.Q g g := mul_le_of_le_one_left h3 hc1
  have h5 : 1 / (2 * M) * (1 / (2 * M) * W.Q g g) ≤ W.Q g g :=
    (mul_le_of_le_one_left (mul_nonneg hc0 h3) hc1).trans h4
  linarith

variable (W)

/-- Weighted averaging: some point of the support of `w` does at most as well as the average. -/
theorem exists_le_of_mass_le {w F : V → ℝ} {c : ℝ} (hw : ∀ v, 0 ≤ w v) (hw0 : 0 < W.mass w)
    (hF : W.mass (fun v => w v * F v) ≤ c * W.mass w) : ∃ v, 0 < w v ∧ F v ≤ c := by
  by_contra hc
  push Not at hc
  have h1 : W.mass (fun v => w v * (c - F v)) < 0 ∨ W.mass w = 0 := by
    by_cases h0 : W.mass w = 0
    · exact Or.inr h0
    · left
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (h0 : ∑ v, W.μ v * w v ≠ 0)
      have hv' : 0 < W.μ v * w v := lt_of_le_of_ne (mul_nonneg (W.μ_nonneg v) (hw v)) (Ne.symm hv)
      have hwv : 0 < w v := lt_of_le_of_ne (hw v) fun h => hv (by rw [← h, mul_zero])
      refine sum_neg' (fun u _ => ?_) ⟨v, mem_univ v, ?_⟩
      · rcases (hw u).eq_or_lt with h | h
        · simp [← h]
        · rw [← mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (W.μ_nonneg u) (hw u))
            (by linarith [hc u h])
      · rw [← mul_assoc]; exact mul_neg_of_pos_of_neg hv' (by linarith [hc v hwv])
  rcases h1 with h1 | h1
  · have h2 : W.mass (fun v => w v * (c - F v)) = c * W.mass w - W.mass (fun v => w v * F v) := by
      rw [← mass_smul, ← mass_sub]; congr 1; funext v; ring
    linarith
  · linarith

/-- Markov's inequality on a finite set. -/
theorem markov {A : Finset V} {F : V → ℝ} {c t : ℝ} (hF : ∀ v ∈ A, 0 ≤ F v)
    (ht : W.mass (fun v => ind A v * F v) ≤ t) :
    c * W.mass (ind (A.filter fun v => c ≤ F v)) ≤ t := by
  refine le_trans ?_ ht
  rw [← mass_smul]
  refine W.mass_mono fun v => ?_
  by_cases hA : v ∈ A
  · by_cases hc : c ≤ F v
    · rw [ind_of_mem (mem_filter.2 ⟨hA, hc⟩), ind_of_mem hA]; linarith
    · have h1 : v ∉ A.filter fun v => c ≤ F v := fun h => hc (mem_filter.1 h).2
      rw [ind_of_notMem h1, ind_of_mem hA]; linarith [hF v hA]
  · have h1 : v ∉ A.filter fun v => c ≤ F v := fun h => hA (mem_filter.1 h).1
    rw [ind_of_notMem h1, ind_of_notMem hA]; simp

/-! ### The structure outside `I` -/

/-- Output of Section 3, input of Section 4: `I` is an independent set of mass `2/5 - e`, the
vertices of `C` see almost exactly half of `I`, those of `B` more than half, and `X` is small. -/
structure Setup (W : WG V) where
  I : Finset V
  C : Finset V
  B : Finset V
  X : Finset V
  e : ℝ
  e_pos : 0 < e
  e_le : e ≤ 1 / 10 ^ 20
  cover : ∀ v, v ∈ I ∨ v ∈ C ∨ v ∈ B ∨ v ∈ X
  disj_IC : Disjoint I C
  disj_IB : Disjoint I B
  disj_IX : Disjoint I X
  disj_CB : Disjoint C B
  disj_CX : Disjoint C X
  disj_BX : Disjoint B X
  indep_I : W.IsIndep I
  indep_B : W.IsIndep B
  no_BC : ∀ u ∈ B, ∀ v ∈ C, ¬ W.G.Adj u v
  mass_I : W.mass (ind I) = 2 / 5 - e
  b_ge : ∀ w ∈ C, 1 / 5 - 1 / 10 ^ 13 + e ≤ W.nb (ind I) w
  b_le : ∀ w ∈ C, W.nb (ind I) w ≤ 1 / 5 + 1 / 10 ^ 13 - e
  mass_X : W.mass (ind X) ≤ 2 / 10 ^ 7

namespace Setup

variable {W} (S : W.Setup)

/-- The trace of `z` on `I`. -/
noncomputable def tr (z : V) : Finset V := W.N z ∩ S.I

/-- The neighbourhood of `z` inside `C`. -/
noncomputable def K (z : V) : Finset V := W.N z ∩ S.C

/-- The mass of the neighbourhood of `z` inside `C`. -/
noncomputable def n (z : V) : ℝ := W.nb (ind S.C) z

/-- The side of `z`: the vertices of `C` whose trace is almost contained in the trace of `z`. -/
noncomputable def Pi (z : V) : Finset V :=
  S.C.filter fun y => W.nb (ind (S.I \ S.tr z)) y ≤ 2 / 10 ^ 13

theorem mem_tr {z i : V} : i ∈ S.tr z ↔ W.G.Adj z i ∧ i ∈ S.I := by simp [tr, WG.N]

theorem mem_K {z y : V} : y ∈ S.K z ↔ W.G.Adj z y ∧ y ∈ S.C := by simp [K, WG.N]

theorem tr_subset (z : V) : S.tr z ⊆ S.I := inter_subset_right

theorem K_subset (z : V) : S.K z ⊆ S.C := inter_subset_right

theorem Pi_subset (z : V) : S.Pi z ⊆ S.C := filter_subset _ _

theorem mass_tr (z : V) : W.mass (ind (S.tr z)) = W.nb (ind S.I) z := (W.nb_ind_eq _ _).symm

theorem mass_K (z : V) : W.mass (ind (S.K z)) = S.n z := (W.nb_ind_eq _ _).symm

theorem n_nonneg (z : V) : 0 ≤ S.n z := W.nb_ind_nonneg _ _

/-- The four parts have total mass `1`. -/
theorem mass_total : W.mass (ind S.I) + W.mass (ind S.C) + W.mass (ind S.B) +
    W.mass (ind S.X) = 1 := by
  rw [← mass_add, ← mass_add, ← mass_add, ← W.mass_const 1]
  congr 1; funext v
  have hIC : v ∈ S.I → v ∉ S.C := fun h => Finset.disjoint_left.1 S.disj_IC h
  have hIB : v ∈ S.I → v ∉ S.B := fun h => Finset.disjoint_left.1 S.disj_IB h
  have hIX : v ∈ S.I → v ∉ S.X := fun h => Finset.disjoint_left.1 S.disj_IX h
  have hCB : v ∈ S.C → v ∉ S.B := fun h => Finset.disjoint_left.1 S.disj_CB h
  have hCX : v ∈ S.C → v ∉ S.X := fun h => Finset.disjoint_left.1 S.disj_CX h
  have hBX : v ∈ S.B → v ∉ S.X := fun h => Finset.disjoint_left.1 S.disj_BX h
  simp only [ind]
  rcases S.cover v with h | h | h | h
  · simp [h, hIC h, hIB h, hIX h]
  · have h1 : v ∉ S.I := fun h' => hIC h' h
    simp [h, h1, hCB h, hCX h]
  · have h1 : v ∉ S.I := fun h' => hIB h' h
    have h2 : v ∉ S.C := fun h' => hCB h' h
    simp [h, h1, h2, hBX h]
  · have h1 : v ∉ S.I := fun h' => hIX h' h
    have h2 : v ∉ S.C := fun h' => hCX h' h
    have h3 : v ∉ S.B := fun h' => hBX h' h
    simp [h, h1, h2, h3]

/-- A splitting of `C` at `z` into two almost independent halves, as in Lemma 5.1. -/
structure Split (z : V) where
  S₁ : Finset V
  S₂ : Finset V
  disj : Disjoint S₁ S₂
  union : S₁ ∪ S₂ = S.C
  K_sub : S.K z ⊆ S₁
  Pi_sub : S.Pi z ⊆ S₂
  indep₂ : W.IsIndep S₂
  Q₁ : W.Q (ind S₁) (ind S₁) ≤ 2 * (26 / 10 ^ 11)
  low : ∀ w ∈ S₁, W.nb (ind (S.tr z)) w ≤ W.mass (ind (S.tr z)) / 2 + 4 / 10 ^ 9
  high : ∀ w ∈ S₂, W.mass (ind (S.tr z)) / 2 - 4 / 10 ^ 9 ≤ W.nb (ind (S.tr z)) w
  three₁ : S.n z + min (W.mass (ind S₁)) (3 / 10 - 1 / 10 ^ 13) ≤ 2 / 5 + 2 / 10 ^ 8
  three₂ : W.mass (ind (S.Pi z)) + min (W.mass (ind S₂)) (3 / 10 - 1 / 10 ^ 13) ≤
    2 / 5 + 2 / 10 ^ 8

end Setup

/-! ### Maximum independent sets (Section 3) -/

/-- An independent set of maximum mass `2/5 - e`. -/
structure MaxI (W : WG V) where
  I : Finset V
  e : ℝ
  e_pos : 0 < e
  e_le : e ≤ 1 / 10 ^ 12
  indep : W.IsIndep I
  maximal : ∀ A : Finset V, W.IsIndep A → W.mass (ind A) ≤ W.mass (ind I)
  mass_I : W.mass (ind I) = 2 / 5 - e

namespace MaxI

variable {W} (M : W.MaxI)

/-- `δ y = a/2 - b_y`, where `a` is the mass of `I` and `b_y` the mass of `N y ∩ I`. -/
noncomputable def δ (y : V) : ℝ := W.mass (ind M.I) / 2 - W.nb (ind M.I) y

/-- `κ = a r / 2 - 1/50` with `r = 1/2 - a`. -/
noncomputable def κ : ℝ := 3 / 20 * M.e - M.e ^ 2 / 2

end MaxI

end WG

/-! ### The Petersen graph on `Fin 10` -/

/-- The ten two-element subsets of `{0,...,4}`. -/
def pr : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Adjacency in the Petersen graph: the two pairs are disjoint. -/
def PAdj (x y : Fin 10) : Prop :=
  (pr x).1 ≠ (pr y).1 ∧ (pr x).1 ≠ (pr y).2 ∧ (pr x).2 ≠ (pr y).1 ∧ (pr x).2 ≠ (pr y).2

instance : DecidableRel PAdj := fun x y => by unfold PAdj; infer_instance

end Erdos128
