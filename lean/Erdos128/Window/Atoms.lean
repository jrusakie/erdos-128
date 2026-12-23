import Erdos128.Window.Select

/-!
# Atoms, parity, and the approximate Petersen graph (Section 8: Lemmas 8.2, 8.3, Proposition 8.1)

`exists_petersen`: if all the degrees inside `C` are at most `1/10 + 2·10⁻⁶`, the graph contains
ten disjoint sets that are almost a balanced blow-up of the Petersen graph.

* `Dense.levels`: the price of completing an independent set to a half inside `I`.
* `Tri`: three edges `r j true ~ r j false` of `C` whose traces on `I` cross (from `select`), the
  six classes `L j s` (Lemma 8.2) and the eight atoms `atom a b c` of `I`.
* `dead`: one of two opposite atoms is small (Lemma 8.3); `parity`: the small atoms form a parity
  class.
* `part`: the six classes and the four other atoms, with the labels of `pr`.
-/

namespace Erdos128

open Finset
open scoped Classical

/-- The sum of a symmetric function over the edges of the Petersen graph. -/
private theorem sum_PAdj (M : Fin 10 → Fin 10 → ℝ) (hM : ∀ x y, M x y = M y x) :
    ∑ x, ∑ y, (if PAdj x y then M x y else 0) =
      2 * ((M 0 7 + M 1 5 + M 2 4) + (M 0 8 + M 0 9 + M 1 6 + M 1 9 + M 2 6 + M 2 8) +
        (M 4 3 + M 4 9 + M 5 3 + M 5 8 + M 7 3 + M 7 6)) := by
  simp only [Fin.sum_univ_ofNat, PAdj, pr]
  simp
  rw [hM 3 4, hM 3 5, hM 3 7, hM 4 2, hM 5 1, hM 6 1, hM 6 2, hM 6 7, hM 7 0, hM 8 0, hM 8 2,
    hM 8 5, hM 9 0, hM 9 1, hM 9 4]
  ring

namespace WG

section fill
variable {V : Type*} [Fintype V] {W : WG V}

private theorem IsIndep.Q_self {A : Finset V} (hA : W.IsIndep A) : W.Q (ind A) (ind A) = 0 :=
  W.Q_ind_eq_zero hA

/-- The cost of completing an independent set `P` to a half inside another independent set. -/
private theorem Dense.cost (h : W.Dense) {I P : Finset V} (hI : W.IsIndep I) (hP : W.IsIndep P)
    (hd : Disjoint I P) {g : V → ℝ} (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ ind I v)
    (hm : W.mass g = 1 / 2 - W.mass (ind P)) :
    1 / 50 < W.mass (fun v => g v * W.nb (ind P) v) := by
  have h2 := h (fun v => ind P v + g v) (fun v => add_nonneg (ind_nonneg P v) (h0 v))
    (fun v => by
      by_cases hv : v ∈ I
      · rw [ind_of_notMem (Finset.disjoint_left.1 hd hv), zero_add]
        exact (h1 v).trans (ind_le_one I v)
      · linarith [h1 v, ind_of_notMem hv, ind_le_one P v])
    (by rw [mass_add, hm]; ring)
  have h3 : W.Q g g = 0 := by
    refine le_antisymm ?_ (W.Q_nonneg h0 h0)
    exact (W.Q_mono h0 h0 h1 h1).trans hI.Q_self.le
  rw [Q_add_left, Q_add_right, Q_add_right, hP.Q_self, h3, W.Q_comm (ind P) g] at h2
  rw [← Q_eq_mass]
  linarith

/-- Two nested sets `A` and `B` in `I`: fill `A` first, then a part of `B`. -/
private theorem Dense.fill (h : W.Dense) {I P A B : Finset V} (hI : W.IsIndep I)
    (hP : W.IsIndep P) (hd : Disjoint I P) (hA : A ⊆ I) (hB : B ⊆ I) {κ : ℝ} {F : V → ℝ}
    (hF : ∀ i ∈ I, W.nb (ind P) i ≤ κ * F i) (h1 : W.mass (ind A) ≤ 1 / 2 - W.mass (ind P))
    (h2 : 1 / 2 - W.mass (ind P) ≤ W.mass (ind B)) :
    ∃ c, (1 - c) * W.mass (ind A) + c * W.mass (ind B) = 1 / 2 - W.mass (ind P) ∧
      1 / 50 < κ * ((1 - c) * W.mass (fun i => ind A i * F i) +
        c * W.mass (fun i => ind B i * F i)) := by
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      (1 - c) * W.mass (ind A) + c * W.mass (ind B) = 1 / 2 - W.mass (ind P) := by
    rcases (h1.trans h2).eq_or_lt with h3 | h3
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have h4 : 0 < W.mass (ind B) - W.mass (ind A) := by linarith
      refine ⟨(1 / 2 - W.mass (ind P) - W.mass (ind A)) / (W.mass (ind B) - W.mass (ind A)),
        div_nonneg (by linarith) h4.le, (div_le_one h4).2 (by linarith), ?_⟩
      field_simp
      ring
  refine ⟨c, hc, ?_⟩
  have hc2 : 0 ≤ 1 - c := by linarith
  have h3 := h.cost hI hP hd (g := fun v => (1 - c) * ind A v + c * ind B v)
    (fun v => add_nonneg (mul_nonneg hc2 (ind_nonneg A v)) (mul_nonneg hc0 (ind_nonneg B v)))
    (fun v => by nlinarith [mul_le_mul_of_nonneg_left (ind_mono hA v) hc2,
      mul_le_mul_of_nonneg_left (ind_mono hB v) hc0])
    (by rw [mass_add, mass_smul, mass_smul, hc])
  refine h3.trans_le ?_
  rw [← mass_smul, ← mass_smul, ← mass_add, ← mass_smul]
  refine W.mass_mono fun i => ?_
  by_cases hi : i ∈ I
  · have h4 : 0 ≤ (1 - c) * ind A i + c * ind B i :=
      add_nonneg (mul_nonneg hc2 (ind_nonneg A i)) (mul_nonneg hc0 (ind_nonneg B i))
    calc _ ≤ ((1 - c) * ind A i + c * ind B i) * (κ * F i) :=
          mul_le_mul_of_nonneg_left (hF i hi) h4
      _ = _ := by ring
  · rw [ind_of_notMem fun h => hi (hA h), ind_of_notMem fun h => hi (hB h)]; simp

/-- Completing `P` by the points of `I` in the order in which they lie in three, two or one of the
sets `B₀`, `B₁`, `B₂`. -/
private theorem Dense.levels (h : W.Dense) {I P B₀ B₁ B₂ : Finset V} (hI : W.IsIndep I)
    (hP : W.IsIndep P) (hd : Disjoint I P) (h0 : B₀ ⊆ I) (h1 : B₁ ⊆ I) (h2 : B₂ ⊆ I) {κ : ℝ}
    (hF : ∀ i ∈ I, W.nb (ind P) i ≤ κ * (3 - ind B₀ i - ind B₁ i - ind B₂ i))
    (hP1 : W.mass (ind P) ≤ 1 / 2)
    (hv : 1 / 2 - W.mass (ind P) ≤ W.mass (ind (B₀ ∪ B₁ ∪ B₂))) :
    1 / 50 < κ * (1 / 2 - W.mass (ind P) - W.mass (ind (B₀ ∩ B₁ ∩ B₂))) ∨
    1 / 50 < κ * (2 * (1 / 2 - W.mass (ind P)) + W.mass (ind (B₀ ∪ B₁ ∪ B₂)) -
      (W.mass (ind B₀) + W.mass (ind B₁) + W.mass (ind B₂))) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (B₀ ∩ B₁) ∪ (B₀ ∩ B₂) ∪ (B₁ ∩ B₂) := ⟨_, rfl⟩
  have hL0 : B₀ ∩ B₁ ∩ B₂ ⊆ I := inter_subset_right.trans h2
  have hL1 : M ⊆ I := by
    rw [hM]
    exact union_subset (union_subset (inter_subset_left.trans h0) (inter_subset_left.trans h0))
      (inter_subset_left.trans h1)
  have hL2 : B₀ ∪ B₁ ∪ B₂ ⊆ I := union_subset (union_subset h0 h1) h2
  -- the integrals over the three level sets
  have e0 : W.mass (fun i => ind (B₀ ∩ B₁ ∩ B₂) i * (3 - ind B₀ i - ind B₁ i - ind B₂ i)) = 0 := by
    rw [← W.mass_const 0]; congr 1; funext i
    by_cases k0 : i ∈ B₀ <;> by_cases k1 : i ∈ B₁ <;> by_cases k2 : i ∈ B₂ <;>
      simp [ind, k0, k1, k2]
    norm_num
  have e1 : W.mass (fun i => ind M i * (3 - ind B₀ i - ind B₁ i - ind B₂ i)) =
      W.mass (ind M) - W.mass (ind (B₀ ∩ B₁ ∩ B₂)) := by
    rw [← mass_sub]; congr 1; funext i
    by_cases k0 : i ∈ B₀ <;> by_cases k1 : i ∈ B₁ <;> by_cases k2 : i ∈ B₂ <;>
      simp [ind, hM, k0, k1, k2] <;> norm_num
  have e2 : W.mass (fun i => ind (B₀ ∪ B₁ ∪ B₂) i * (3 - ind B₀ i - ind B₁ i - ind B₂ i)) =
      2 * W.mass (ind (B₀ ∪ B₁ ∪ B₂)) - W.mass (ind M) - W.mass (ind (B₀ ∩ B₁ ∩ B₂)) := by
    rw [← mass_smul, ← mass_sub, ← mass_sub]; congr 1; funext i
    by_cases k0 : i ∈ B₀ <;> by_cases k1 : i ∈ B₁ <;> by_cases k2 : i ∈ B₂ <;>
      simp [ind, hM, k0, k1, k2] <;> norm_num
  have e3 : W.mass (ind (B₀ ∩ B₁ ∩ B₂)) + W.mass (ind M) + W.mass (ind (B₀ ∪ B₁ ∪ B₂)) =
      W.mass (ind B₀) + W.mass (ind B₁) + W.mass (ind B₂) := by
    rw [← mass_add, ← mass_add, ← mass_add, ← mass_add]; congr 1; funext i
    by_cases k0 : i ∈ B₀ <;> by_cases k1 : i ∈ B₁ <;> by_cases k2 : i ∈ B₂ <;>
      simp [ind, hM, k0, k1, k2]
  rcases le_total (1 / 2 - W.mass (ind P)) (W.mass (ind (B₀ ∩ B₁ ∩ B₂))) with h3 | h3
  · have h5 : W.mass (ind ∅) = 0 := by simp [mass, ind]
    have h6 : W.mass (fun i => ind ∅ i * (3 - ind B₀ i - ind B₁ i - ind B₂ i)) = 0 := by
      simp [mass, ind]
    obtain ⟨c, -, h4⟩ := h.fill hI hP hd (empty_subset I) hL0 hF (by rw [h5]; linarith) h3
    rw [e0, h6] at h4
    norm_num at h4
  · rcases le_total (1 / 2 - W.mass (ind P)) (W.mass (ind M)) with h4 | h4
    · obtain ⟨c, h5, h6⟩ := h.fill hI hP hd hL0 hL1 hF h3 h4
      left
      rw [e0, e1] at h6
      calc _ < _ := h6
        _ = _ := by rw [← h5]; ring
    · obtain ⟨c, h5, h6⟩ := h.fill hI hP hd hL1 hL2 hF h4 hv
      right
      rw [e1, e2] at h6
      calc _ < _ := h6
        _ = _ := by rw [← h5, ← e3]; ring

end fill

namespace Setup

variable {V : Type*} [Fintype V] {W : WG V} (S : W.Setup)

/-! ### Traces of adjacent vertices -/

private theorem tr_disj {u v : V} (huv : W.G.Adj u v) : Disjoint (S.tr u) (S.tr v) :=
  Finset.disjoint_left.2 fun _ hi hj =>
    W.tri _ _ _ (S.mem_tr.1 hi).1.symm huv (S.mem_tr.1 hj).1.symm

private theorem tr_ge {w : V} (hw : w ∈ S.C) : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind (S.tr w)) := by
  rw [mass_tr]; linarith [S.b_ge w hw, S.e_pos]

private theorem tr_le {w : V} (hw : w ∈ S.C) : W.mass (ind (S.tr w)) ≤ 1 / 5 + 1 / 10 ^ 13 := by
  rw [mass_tr]; linarith [S.b_le w hw, S.e_pos]

/-- The traces of two adjacent vertices are disjoint. -/
private theorem split_le {A : Finset V} {u v : V} (huv : W.G.Adj u v) :
    W.mass (ind (A ∩ S.tr u)) + W.mass (ind (A ∩ S.tr v)) ≤ W.mass (ind A) := by
  rw [← W.mass_ind_union
    ((S.tr_disj huv).mono inter_subset_right inter_subset_right)]
  exact W.mass_ind_mono (union_subset inter_subset_left inter_subset_left)

/-- The traces of two adjacent vertices of `C` cover every subset of `I`, up to `2·10⁻¹³`. -/
private theorem split_ge {A : Finset V} (hA : A ⊆ S.I) {u v : V} (hu : u ∈ S.C) (hv : v ∈ S.C)
    (huv : W.G.Adj u v) :
    W.mass (ind A) - 2 / 10 ^ 13 ≤ W.mass (ind (A ∩ S.tr u)) + W.mass (ind (A ∩ S.tr v)) := by
  have hd := S.tr_disj huv
  have h1 : W.mass (ind A) ≤ W.mass (fun i => (ind (A ∩ S.tr u) i + ind (A ∩ S.tr v) i) +
      (ind S.I i - (ind (S.tr u) i + ind (S.tr v) i))) := by
    refine W.mass_mono fun i => ?_
    by_cases hi : i ∈ A
    · have hI := hA hi
      by_cases h1 : i ∈ S.tr u
      · have h2 : i ∉ S.tr v := Finset.disjoint_left.1 hd h1
        simp [ind, hi, hI, h1, h2]
      · by_cases h2 : i ∈ S.tr v <;> simp [ind, hi, hI, h1, h2]
    · by_cases h1 : i ∈ S.tr u
      · have h2 : i ∉ S.tr v := Finset.disjoint_left.1 hd h1
        simp [ind, hi, S.tr_subset u h1, h1, h2]
      · by_cases h2 : i ∈ S.tr v
        · simp [ind, hi, S.tr_subset v h2, h1, h2]
        · simpa [ind_of_notMem, hi, h1, h2] using ind_nonneg S.I i
  rw [mass_add, mass_sub, mass_add, mass_add, S.mass_I] at h1
  have h2 := S.b_ge u hu
  have h3 := S.b_ge v hv
  rw [← mass_tr] at h2 h3
  linarith [S.e_pos]

/-! ### Three crossing edges of `C` -/

/-- Three edges of `C`, written `r j true ~ r j false`, whose traces on `I` cross. -/
structure Tri where
  r : Fin 3 → Bool → V
  mem : ∀ j s, r j s ∈ S.C
  adj : ∀ j s, W.G.Adj (r j s) (r j (!s))
  lo : ∀ j k s t, j ≠ k → 3 / 40 - 4 / 10 ^ 13 ≤ W.mass (ind (S.tr (r j s) ∩ S.tr (r k t)))
  hi : ∀ j k s t, j ≠ k → W.mass (ind (S.tr (r j s) ∩ S.tr (r k t))) ≤ 1 / 8 + 4 / 10 ^ 13
  sum : ∑ j, ((1 / 10 + 2 / 10 ^ 6 - S.n (r j true)) + (1 / 10 + 2 / 10 ^ 6 - S.n (r j false))) ≤
    25 / 10 ^ 6

namespace Tri

variable {S} (T : S.Tri)

/-- Exchange the two ends of the three edges. -/
private def flip : S.Tri where
  r j s := T.r j (!s)
  mem j s := T.mem j _
  adj j s := T.adj j _
  lo j k s t h := T.lo j k _ _ h
  hi j k s t h := T.hi j k _ _ h
  sum := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) T.sum
    simp only [Bool.not_true, Bool.not_false]; ring

/-- The half of `I` seen by `r j s`. -/
noncomputable def H (j : Fin 3) (s : Bool) : Finset V := S.tr (T.r j s)

/-- The neighbourhood in `C` of the other end; its traces are almost `H j s`. -/
noncomputable def L (j : Fin 3) (s : Bool) : Finset V := S.K (T.r j (!s))

/-- The atoms of `I`. -/
noncomputable def atom (a b c : Bool) : Finset V := T.H 0 a ∩ T.H 1 b ∩ T.H 2 c

private theorem flip_atom (a b c : Bool) : T.flip.atom a b c = T.atom (!a) (!b) (!c) := rfl

private theorem H_sub (j : Fin 3) (s : Bool) : T.H j s ⊆ S.I := S.tr_subset _

private theorem H_ge (j : Fin 3) (s : Bool) : 1 / 5 - 1 / 10 ^ 13 ≤ W.mass (ind (T.H j s)) :=
  S.tr_ge (T.mem j s)

private theorem H_le (j : Fin 3) (s : Bool) : W.mass (ind (T.H j s)) ≤ 1 / 5 + 1 / 10 ^ 13 :=
  S.tr_le (T.mem j s)

private theorem H_disj (j : Fin 3) (s : Bool) : Disjoint (T.H j s) (T.H j (!s)) :=
  S.tr_disj (T.adj j s)

private theorem cut_le (A : Finset V) (j : Fin 3) (s : Bool) :
    W.mass (ind (A ∩ T.H j s)) + W.mass (ind (A ∩ T.H j (!s))) ≤ W.mass (ind A) :=
  S.split_le (T.adj j s)

private theorem cut_ge {A : Finset V} (hA : A ⊆ S.I) (j : Fin 3) (s : Bool) :
    W.mass (ind A) - 2 / 10 ^ 13 ≤ W.mass (ind (A ∩ T.H j s)) + W.mass (ind (A ∩ T.H j (!s))) :=
  S.split_ge hA (T.mem j s) (T.mem j _) (T.adj j s)

/-! ### The six classes -/

private theorem L_sub (j : Fin 3) (s : Bool) : T.L j s ⊆ S.C := S.K_subset _

/-- Lemma 8.2: the mass of a class. -/
theorem L_mass (j : Fin 3) (s : Bool) :
    W.mass (ind (T.L j s)) = S.n (T.r j (!s)) := S.mass_K _

private theorem L_adj {j : Fin 3} {s : Bool} {w : V} (hw : w ∈ T.L j s) :
    W.G.Adj w (T.r j (!s)) := (S.mem_K.1 hw).1.symm

/-- `L j s` sees nothing of `H j (!s)`. -/
private theorem not_adj {j : Fin 3} {s : Bool} {w i : V} (hw : w ∈ T.L j s)
    (hi : i ∈ T.H j (!s)) : ¬ W.G.Adj w i := fun hwi =>
  W.tri _ _ _ hwi (S.mem_tr.1 hi).1.symm (T.L_adj hw)

private theorem nb_zero {A : Finset V} {v : V} (hA : ∀ i ∈ A, ¬ W.G.Adj v i) :
    W.nb (ind A) v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [ind_of_notMem fun h => hA i h hi, mul_zero]
  · rfl

/-- The traces of the vertices of `L j s` are almost `H j s`. -/
private theorem near {j : Fin 3} {s : Bool} {w : V} (hw : w ∈ T.L j s) {A : Finset V}
    (hA : A ⊆ T.H j s) : W.mass (ind A) - 2 / 10 ^ 13 ≤ W.nb (ind A) w := by
  have hAI := hA.trans (T.H_sub j s)
  have h1 := S.split_ge hAI (T.L_sub j s hw) (T.mem j (!s)) (T.L_adj hw)
  have h2 : W.mass (ind (A ∩ S.tr (T.r j (!s)))) = 0 := by
    have : A ∩ S.tr (T.r j (!s)) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 ((T.H_disj j s).mono_left hA)
    rw [this]; simp [mass, ind]
  have h3 : A ∩ S.tr w = W.N w ∩ A := by
    ext i
    simp only [mem_inter, S.mem_tr, W.mem_N]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hAI h.2⟩⟩
  rw [h2, h3, ← W.nb_ind_eq] at h1
  linarith

/-- There are no edges between classes of different index. -/
private theorem no_edge {j k : Fin 3} (hjk : j ≠ k) {s t : Bool} {u v : V} (hu : u ∈ T.L j s)
    (hv : v ∈ T.L k t) : ¬ W.G.Adj u v := by
  have h0 := T.lo j k s t hjk
  have h1 := T.near hu (A := T.H j s ∩ T.H k t) inter_subset_left
  have h2 := T.near hv (A := T.H j s ∩ T.H k t) inter_subset_right
  refine W.not_adj_of_nb (A := T.H j s ∩ T.H k t) ?_
  simp only [H] at h1 h2 ⊢
  norm_num at h0 h1 h2 ⊢
  linarith

/-- Lemma 8.2: classes of different index are disjoint. -/
theorem L_disj_ne {j k : Fin 3} (hjk : j ≠ k) (s t : Bool) :
    Disjoint (T.L j s) (T.L k t) := by
  refine Finset.disjoint_left.2 fun w h1 h2 => ?_
  have h3 := T.lo j k s (!t) hjk
  have h4 := T.near h1 (A := T.H j s ∩ T.H k (!t)) inter_subset_left
  have h5 : W.nb (ind (T.H j s ∩ T.H k (!t))) w = 0 :=
    nb_zero fun i hi => T.not_adj h2 (mem_inter.1 hi).2
  rw [h5] at h4
  simp only [H] at h4
  norm_num at h3 h4
  linarith

/-- Lemma 8.2: opposite classes are disjoint. -/
theorem L_disj (j : Fin 3) (s : Bool) : Disjoint (T.L j s) (T.L j (!s)) := by
  refine Finset.disjoint_left.2 fun w h1 h2 => ?_
  have h3 := T.L_adj h1
  have h4 := T.L_adj h2
  exact W.tri _ _ _ h3 (T.adj j (!s)) h4

/-! ### Dead atoms -/

/-- The union of the three classes `L 0 a`, `L 1 b`, `L 2 c`. -/
private noncomputable def P (a b c : Bool) : Finset V := T.L 0 a ∪ T.L 1 b ∪ T.L 2 c

private theorem P_sub (a b c : Bool) : T.P a b c ⊆ S.C :=
  union_subset (union_subset (T.L_sub _ _) (T.L_sub _ _)) (T.L_sub _ _)

private theorem P_disj (a b c : Bool) : Disjoint (T.L 0 a ∪ T.L 1 b) (T.L 2 c) :=
  Finset.disjoint_union_left.2 ⟨T.L_disj_ne (by decide) _ _, T.L_disj_ne (by decide) _ _⟩

private theorem P_mass (a b c : Bool) : W.mass (ind (T.P a b c)) =
    W.mass (ind (T.L 0 a)) + W.mass (ind (T.L 1 b)) + W.mass (ind (T.L 2 c)) := by
  rw [P, W.mass_ind_union (T.P_disj a b c), W.mass_ind_union (T.L_disj_ne (by decide) _ _)]

private theorem P_nb (a b c : Bool) (i : V) : W.nb (ind (T.P a b c)) i =
    W.nb (ind (T.L 0 a)) i + W.nb (ind (T.L 1 b)) i + W.nb (ind (T.L 2 c)) i := by
  rw [P, W.nb_ind_union (T.P_disj a b c), W.nb_ind_union (T.L_disj_ne (by decide) _ _)]

private theorem L_indep (j : Fin 3) (s : Bool) : W.IsIndep (T.L j s) := S.K_indep _

private theorem P_indep (a b c : Bool) : W.IsIndep (T.P a b c) := by
  have key : ∀ (j k : Fin 3) (s t : Bool), j ≠ k → ∀ u ∈ T.L j s, ∀ v ∈ T.L k t,
      ¬ W.G.Adj u v := fun j k s t hjk u hu v hv => T.no_edge hjk hu hv
  intro u hu v hv
  simp only [P, mem_union] at hu hv
  rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
  · exact T.L_indep _ _ u hu v hv
  · exact key 0 1 _ _ (by decide) u hu v hv
  · exact key 0 2 _ _ (by decide) u hu v hv
  · exact key 1 0 _ _ (by decide) u hu v hv
  · exact T.L_indep _ _ u hu v hv
  · exact key 1 2 _ _ (by decide) u hu v hv
  · exact key 2 0 _ _ (by decide) u hu v hv
  · exact key 2 1 _ _ (by decide) u hu v hv
  · exact T.L_indep _ _ u hu v hv

private theorem L_le (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) (j : Fin 3) (s : Bool) :
    W.mass (ind (T.L j s)) ≤ 1 / 10 + 2 / 10 ^ 6 := by
  rw [L_mass]; exact hn _ (T.mem _ _)

private theorem L_nb (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) (j : Fin 3) (s : Bool)
    (i : V) : W.nb (ind (T.L j s)) i ≤ (1 / 10 + 2 / 10 ^ 6) * (1 - ind (T.H j (!s)) i) := by
  by_cases hi : i ∈ T.H j (!s)
  · rw [ind_of_mem hi, nb_zero fun w hw hwi => T.not_adj hw hi hwi.symm]; norm_num
  · rw [ind_of_notMem hi, sub_zero, mul_one]
    exact (W.nb_ind_le_mass _ _).trans (T.L_le hn j s)

/-- All the deficits together. -/
private theorem L_sum : 6 * (1 / 10 + 2 / 10 ^ 6) - 25 / 10 ^ 6 ≤
    W.mass (ind (T.L 0 true)) + W.mass (ind (T.L 0 false)) + (W.mass (ind (T.L 1 true)) +
      W.mass (ind (T.L 1 false))) + (W.mass (ind (T.L 2 true)) + W.mass (ind (T.L 2 false))) := by
  have h1 := T.sum
  rw [Fin.sum_univ_three] at h1
  simp only [L_mass, Bool.not_true, Bool.not_false]
  linarith

/-- Completing the independent set `P a b c` to a half inside `I`: one of two opposite atoms is
small, in terms of the deficit of `P a b c`. -/
private theorem small (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    (a b c : Bool) :
    W.mass (ind (T.atom (!a) (!b) (!c))) ≤ 3 / 10 - W.mass (ind (T.P a b c)) + 4 / 10 ^ 6 ∨
    W.mass (ind (T.atom a b c)) ≤
      2 * (3 / 10 - W.mass (ind (T.P a b c))) + 4 / 10 ^ 6 + 1 / 10 ^ 12 := by
  have hP := T.P_mass a b c
  have hsum := T.L_sum
  have hle : ∀ j s, W.mass (ind (T.L j s)) ≤ 1 / 10 + 2 / 10 ^ 6 := T.L_le hn
  have hPle : W.mass (ind (T.P a b c)) ≤ 31 / 100 := by
    rw [hP]; linarith [hle 0 a, hle 1 b, hle 2 c]
  have hPge : 3 / 10 - 25 / 10 ^ 6 ≤ W.mass (ind (T.P a b c)) := by
    rw [hP]
    have h1 := hle 0 true; have h2 := hle 0 false; have h3 := hle 1 true
    have h4 := hle 1 false; have h5 := hle 2 true; have h6 := hle 2 false
    cases a <;> cases b <;> cases c <;> linarith
  have hB0 := T.H_ge 0 (!a)
  have hB1 := T.H_ge 1 (!b)
  have hB2 := T.H_ge 2 (!c)
  have hI := S.mass_I
  have he := S.e_pos
  have hsub : T.H 0 (!a) ∪ T.H 1 (!b) ∪ T.H 2 (!c) ⊆ S.I :=
    union_subset (union_subset (T.H_sub _ _) (T.H_sub _ _)) (T.H_sub _ _)
  -- the union of the three sets is large
  have hU : 27 / 100 ≤ W.mass (ind (T.H 0 (!a) ∪ T.H 1 (!b) ∪ T.H 2 (!c))) := by
    have h1 : W.mass (ind (T.H 0 (!a))) + W.mass (ind (T.H 1 (!b))) ≤
        W.mass (ind (T.H 0 (!a) ∪ T.H 1 (!b) ∪ T.H 2 (!c))) +
          W.mass (ind (T.H 0 (!a) ∩ T.H 1 (!b))) := by
      rw [← mass_add, ← mass_add]
      refine W.mass_mono fun i => ?_
      by_cases h1 : i ∈ T.H 0 (!a) <;> by_cases h2 : i ∈ T.H 1 (!b) <;>
        by_cases h3 : i ∈ T.H 2 (!c) <;> simp [ind, h1, h2, h3]
    have h2 := T.hi 0 1 (!a) (!b) (by decide)
    simp only [H] at h1 h2 hB0 hB1 ⊢
    linarith
  -- the opposite atom misses it
  have hA : W.mass (ind (T.H 0 (!a) ∪ T.H 1 (!b) ∪ T.H 2 (!c))) + W.mass (ind (T.atom a b c)) ≤
      2 / 5 - S.e := by
    rw [← hI, ← W.mass_ind_union]
    · exact W.mass_ind_mono (union_subset hsub
        ((inter_subset_left.trans inter_subset_left).trans (T.H_sub 0 a)))
    · refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      simp only [atom, mem_inter, mem_union] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · exact Finset.disjoint_left.1 (T.H_disj 0 a) h2.1.1 h1
      · exact Finset.disjoint_left.1 (T.H_disj 1 b) h2.1.2 h1
      · exact Finset.disjoint_left.1 (T.H_disj 2 c) h2.2 h1
  have key := h.levels (κ := 1 / 10 + 2 / 10 ^ 6) S.indep_I (T.P_indep a b c)
    (S.disj_IC.mono_right (T.P_sub a b c)) (T.H_sub 0 (!a)) (T.H_sub 1 (!b)) (T.H_sub 2 (!c))
    (fun i _ => by
      rw [T.P_nb]
      have h1 := T.L_nb hn 0 a i
      have h2 := T.L_nb hn 1 b i
      have h3 := T.L_nb hn 2 c i
      linarith)
    (by linarith) (by linarith)
  rcases key with key | key
  · left
    change _ < _ * (_ - _ - W.mass (ind (T.atom (!a) (!b) (!c)))) at key
    linarith
  · right
    linarith

/-- Lemma 8.3: one of two opposite atoms is dead. -/
theorem dead (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    (a b c : Bool) :
    W.mass (ind (T.atom a b c)) ≤ 171 / 10 ^ 7 ∨
    W.mass (ind (T.atom (!a) (!b) (!c))) ≤ 171 / 10 ^ 7 := by
  have h1 := T.small h hn a b c
  have h2 := T.small h hn (!a) (!b) (!c)
  simp only [Bool.not_not] at h2
  have h3 : 3 / 5 - 13 / 10 ^ 6 ≤ W.mass (ind (T.P a b c)) +
      W.mass (ind (T.P (!a) (!b) (!c))) := by
    have h4 := T.L_sum
    rw [P_mass, P_mass]
    cases a <;> cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
  rcases le_total (W.mass (ind (T.P a b c))) (W.mass (ind (T.P (!a) (!b) (!c)))) with h5 | h5
  · rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
  · rcases h1 with h1 | h1
    · right; linarith
    · left; linarith

/-! ### Marginals of the atoms -/

private theorem atom_perm₁ (a b c : Bool) :
    T.H 0 a ∩ T.H 2 c ∩ T.H 1 b = T.atom a b c := by
  ext i; simp only [atom, mem_inter]; tauto

private theorem atom_perm₀ (a b c : Bool) :
    T.H 1 b ∩ T.H 2 c ∩ T.H 0 a = T.atom a b c := by
  ext i; simp only [atom, mem_inter]; tauto

/-- Two atoms that differ in one coordinate. -/
private theorem pair₂ (a b c : Bool) :
    W.mass (ind (T.H 0 a ∩ T.H 1 b)) - 2 / 10 ^ 13 ≤
      W.mass (ind (T.atom a b c)) + W.mass (ind (T.atom a b (!c))) ∧
    W.mass (ind (T.atom a b c)) + W.mass (ind (T.atom a b (!c))) ≤
      W.mass (ind (T.H 0 a ∩ T.H 1 b)) :=
  ⟨T.cut_ge (inter_subset_left.trans (T.H_sub 0 a)) 2 c, T.cut_le _ 2 c⟩

private theorem pair₁ (a b c : Bool) :
    W.mass (ind (T.H 0 a ∩ T.H 2 c)) - 2 / 10 ^ 13 ≤
      W.mass (ind (T.atom a b c)) + W.mass (ind (T.atom a (!b) c)) ∧
    W.mass (ind (T.atom a b c)) + W.mass (ind (T.atom a (!b) c)) ≤
      W.mass (ind (T.H 0 a ∩ T.H 2 c)) := by
  rw [← T.atom_perm₁, ← T.atom_perm₁]
  exact ⟨T.cut_ge (inter_subset_left.trans (T.H_sub 0 a)) 1 b, T.cut_le _ 1 b⟩

private theorem pair₀ (a b c : Bool) :
    W.mass (ind (T.H 1 b ∩ T.H 2 c)) - 2 / 10 ^ 13 ≤
      W.mass (ind (T.atom a b c)) + W.mass (ind (T.atom (!a) b c)) ∧
    W.mass (ind (T.atom a b c)) + W.mass (ind (T.atom (!a) b c)) ≤
      W.mass (ind (T.H 1 b ∩ T.H 2 c)) := by
  rw [← T.atom_perm₀, ← T.atom_perm₀]
  exact ⟨T.cut_ge (inter_subset_left.trans (T.H_sub 1 b)) 0 a, T.cut_le _ 0 a⟩

/-- The four atoms on one side of an edge. -/
private theorem quad₀ (a : Bool) :
    1 / 5 - 7 / 10 ^ 13 ≤ W.mass (ind (T.atom a true true)) + W.mass (ind (T.atom a true false)) +
      W.mass (ind (T.atom a false true)) + W.mass (ind (T.atom a false false)) ∧
    W.mass (ind (T.atom a true true)) + W.mass (ind (T.atom a true false)) +
      W.mass (ind (T.atom a false true)) + W.mass (ind (T.atom a false false)) ≤
        1 / 5 + 1 / 10 ^ 13 := by
  have h1 := T.pair₂ a true true
  have h2 := T.pair₂ a false true
  have h3 := T.cut_ge (T.H_sub 0 a) 1 true
  have h4 := T.cut_le (T.H 0 a) 1 true
  have h5 := T.H_ge 0 a
  have h6 := T.H_le 0 a
  simp only [Bool.not_true] at h1 h2 h3 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem quad₁ (b : Bool) :
    1 / 5 - 7 / 10 ^ 13 ≤ W.mass (ind (T.atom true b true)) + W.mass (ind (T.atom true b false)) +
      W.mass (ind (T.atom false b true)) + W.mass (ind (T.atom false b false)) ∧
    W.mass (ind (T.atom true b true)) + W.mass (ind (T.atom true b false)) +
      W.mass (ind (T.atom false b true)) + W.mass (ind (T.atom false b false)) ≤
        1 / 5 + 1 / 10 ^ 13 := by
  have h1 := T.pair₀ true b true
  have h2 := T.pair₀ true b false
  have h3 := T.cut_ge (T.H_sub 1 b) 2 true
  have h4 := T.cut_le (T.H 1 b) 2 true
  have h5 := T.H_ge 1 b
  have h6 := T.H_le 1 b
  simp only [Bool.not_true] at h1 h2 h3 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem quad₂ (c : Bool) :
    1 / 5 - 7 / 10 ^ 13 ≤ W.mass (ind (T.atom true true c)) + W.mass (ind (T.atom true false c)) +
      W.mass (ind (T.atom false true c)) + W.mass (ind (T.atom false false c)) ∧
    W.mass (ind (T.atom true true c)) + W.mass (ind (T.atom true false c)) +
      W.mass (ind (T.atom false true c)) + W.mass (ind (T.atom false false c)) ≤
        1 / 5 + 1 / 10 ^ 13 := by
  have h1 := T.pair₀ true true c
  have h2 := T.pair₀ true false c
  have h3 := T.cut_ge (T.H_sub 2 c) 1 true
  have h4 := T.cut_le (T.H 2 c) 1 true
  have h5 := T.H_ge 2 c
  have h6 := T.H_le 2 c
  rw [inter_comm (T.H 2 c), inter_comm (T.H 2 c)] at h3 h4
  simp only [Bool.not_true] at h1 h2 h3 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Parity -/

private theorem adj₂ (a b : Bool) :
    7 / 100 ≤ W.mass (ind (T.atom a b true)) + W.mass (ind (T.atom a b false)) := by
  have h1 := (T.pair₂ a b true).1
  have h2 := T.lo 0 1 a b (by decide)
  simp only [Bool.not_true, H] at h1
  linarith

private theorem adj₁ (a c : Bool) :
    7 / 100 ≤ W.mass (ind (T.atom a true c)) + W.mass (ind (T.atom a false c)) := by
  have h1 := (T.pair₁ a true c).1
  have h2 := T.lo 0 2 a c (by decide)
  simp only [Bool.not_true, H] at h1
  linarith

private theorem adj₀ (b c : Bool) :
    7 / 100 ≤ W.mass (ind (T.atom true b c)) + W.mass (ind (T.atom false b c)) := by
  have h1 := (T.pair₀ true b c).1
  have h2 := T.lo 1 2 b c (by decide)
  simp only [Bool.not_true, H] at h1
  linarith

/-- The atoms with an odd number of `false` are dead. -/
private def Odd : Prop :=
  W.mass (ind (T.atom false false false)) ≤ 171 / 10 ^ 7 ∧
  W.mass (ind (T.atom false true true)) ≤ 171 / 10 ^ 7 ∧
  W.mass (ind (T.atom true false true)) ≤ 171 / 10 ^ 7 ∧
  W.mass (ind (T.atom true true false)) ≤ 171 / 10 ^ 7

include T in
/-- Two dead atoms never differ in one coordinate only; hence the dead atoms form a parity class,
and after exchanging the ends of the edges it is the odd one. -/
private theorem parity (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    ∃ T' : S.Tri, T'.Odd := by
  have b1 := T.adj₀ true true
  have b2 := T.adj₀ true false
  have b3 := T.adj₀ false true
  have b4 := T.adj₀ false false
  have c1 := T.adj₁ true true
  have c2 := T.adj₁ true false
  have c3 := T.adj₁ false true
  have c4 := T.adj₁ false false
  have d1 := T.adj₂ true true
  have d2 := T.adj₂ true false
  have d3 := T.adj₂ false true
  have d4 := T.adj₂ false false
  have a1 := T.dead h hn false false false
  have a2 := T.dead h hn false true true
  have a3 := T.dead h hn true false true
  have a4 := T.dead h hn true true false
  simp only [Bool.not_true, Bool.not_false] at a1 a2 a3 a4
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;>
    rcases a4 with a4 | a4
  · exact ⟨T, a1, a2, a3, a4⟩
  iterate 14 (· exfalso; linarith)
  · refine ⟨T.flip, ?_⟩
    simp only [Odd, flip_atom, Bool.not_true, Bool.not_false]
    exact ⟨a1, a2, a3, a4⟩

/-- The masses of the other four atoms. -/
private theorem alive (hT : T.Odd) : ∀ x ∈ [T.atom true true true, T.atom true false false,
    T.atom false true false, T.atom false false true],
    1 / 10 - 343 / 10 ^ 7 ≤ W.mass (ind x) ∧ W.mass (ind x) ≤ 101 / 1000 := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  have n1 := W.mass_ind_nonneg (T.atom false false false)
  have n2 := W.mass_ind_nonneg (T.atom false true true)
  have n3 := W.mass_ind_nonneg (T.atom true false true)
  have n4 := W.mass_ind_nonneg (T.atom true true false)
  have a1 := T.quad₀ true
  have a2 := T.quad₀ false
  have b1 := T.quad₁ true
  have b2 := T.quad₁ false
  have c1 := T.quad₂ true
  have c2 := T.quad₂ false
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> constructor <;>
    linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2, c1.1, c1.2, c2.1, c2.2]

/-! ### Missing edges -/

/-- Missing edges between two sets, from a bound at every vertex of the first one. -/
private theorem miss_le {A B : Finset V} {F : V → ℝ}
    (hF : ∀ w ∈ A, W.mass (ind B) - W.nb (ind B) w ≤ F w) :
    W.mass (ind A) * W.mass (ind B) - W.Q (ind A) (ind B) ≤ W.mass (fun w => ind A w * F w) := by
  rw [mul_comm, ← mass_smul, Q_ind_ind, ← mass_sub]
  refine W.mass_mono fun w => ?_
  by_cases hw : w ∈ A
  · rw [ind_of_mem hw]; linarith [hF w hw]
  · rw [ind_of_notMem hw]; simp

/-- Missing edges between a class and an atom on its side. -/
private theorem miss_atom {j : Fin 3} {s : Bool} {A : Finset V} (hA : A ⊆ T.H j s) :
    W.mass (ind (T.L j s)) * W.mass (ind A) - W.Q (ind (T.L j s)) (ind A) ≤ 1 / 10 ^ 12 := by
  have h1 := miss_le (W := W) (A := T.L j s) (B := A) (F := fun _ => 2 / 10 ^ 13)
    (fun w hw => by linarith [T.near hw hA])
  have h2 : W.mass (fun w => ind (T.L j s) w * (2 / 10 ^ 13)) =
      2 / 10 ^ 13 * W.mass (ind (T.L j s)) := by
    rw [← mass_smul]; congr 1; funext w; ring
  rw [h2] at h1
  linarith [W.mass_ind_le_one (T.L j s)]

/-- Missing edges between the two classes of index `j`. -/
private theorem miss_class (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6)
    (j : Fin 3) : W.mass (ind (T.L j false)) * W.mass (ind (T.L j true)) -
      W.Q (ind (T.L j false)) (ind (T.L j true)) ≤
      W.mass (fun w => ind (T.L j false) w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) +
        23 / 10 ^ 7 * W.mass (ind (T.L j false)) := by
  have hz := T.mem j true
  have hy : T.r j false ∈ S.K (T.r j true) := S.mem_K.2 ⟨T.adj j true, T.mem j false⟩
  have h1 := miss_le (W := W) (A := T.L j false) (B := T.L j true)
    (F := fun w => (1 / 10 + 2 / 10 ^ 6 - S.n w) + 23 / 10 ^ 7) (fun w hw => by
      have h2 : S.K w ⊆ S.Pi (T.r j true) := S.K_subset_Pi hz hw
      have h3 : T.L j true ⊆ S.Pi (T.r j true) := S.K_subset_Pi hz hy
      have h4 := S.mass_Pi_le_tenth h hn hz
      have h5 : T.L j true \ (W.N w ∩ T.L j true) ⊆ S.Pi (T.r j true) \ S.K w := by
        intro u hu
        simp only [mem_sdiff, mem_inter, not_and] at hu ⊢
        exact ⟨h3 hu.1, fun h6 => hu.2 (W.mem_N.2 (S.mem_K.1 h6).1) hu.1⟩
      have h6 := W.mass_ind_mono h5
      rw [W.mass_ind_sdiff inter_subset_right, W.mass_ind_sdiff h2, S.mass_K,
        ← W.nb_ind_eq] at h6
      linarith)
  refine h1.trans (le_of_eq ?_)
  rw [← mass_smul, ← mass_add]; congr 1; funext w; ring

/-- Lemma 8.2: missing edges between opposite classes, all together. -/
theorem miss_classes (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    (W.mass (ind (T.L 0 false)) * W.mass (ind (T.L 0 true)) -
      W.Q (ind (T.L 0 false)) (ind (T.L 0 true))) +
    (W.mass (ind (T.L 1 false)) * W.mass (ind (T.L 1 true)) -
      W.Q (ind (T.L 1 false)) (ind (T.L 1 true))) +
    (W.mass (ind (T.L 2 false)) * W.mass (ind (T.L 2 true)) -
      W.Q (ind (T.L 2 false)) (ind (T.L 2 true))) ≤ 2 / 10 ^ 6 := by
  have h0 := T.miss_class h hn 0
  have h1 := T.miss_class h hn 1
  have h2 := T.miss_class h hn 2
  have k0 := T.L_le hn 0 false
  have k1 := T.L_le hn 1 false
  have k2 := T.L_le hn 2 false
  have h3 : W.mass (fun w => ind (T.L 0 false) w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) +
      W.mass (fun w => ind (T.L 1 false) w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) +
      W.mass (fun w => ind (T.L 2 false) w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) ≤
      W.mass (fun w => ind S.C w * (1 / 10 + 2 / 10 ^ 6 - S.n w)) := by
    rw [← mass_add, ← mass_add]
    refine W.mass_mono fun w => ?_
    have h4 := ind_mono (T.P_sub false false false) w
    rw [P, ind_union (T.P_disj _ _ _), ind_union (T.L_disj_ne (by decide) _ _)] at h4
    by_cases hw : w ∈ S.C
    · have h5 : 0 ≤ 1 / 10 + 2 / 10 ^ 6 - S.n w := by linarith [hn w hw]
      nlinarith [mul_le_mul_of_nonneg_right h4 h5]
    · rw [ind_of_notMem hw, ind_of_notMem fun h' => hw (T.L_sub _ _ h'),
        ind_of_notMem fun h' => hw (T.L_sub _ _ h'), ind_of_notMem fun h' => hw (T.L_sub _ _ h')]
      simp
  have h4 := S.deficit h hn
  linarith

end Tri

/-! ### Construction of the three edges -/

private theorem mass_inter_tr {j k : V} : W.mass (ind (S.tr j ∩ S.tr k)) =
    W.nb (ind (S.tr j)) k := by
  rw [W.nb_ind_eq]; congr 2; ext i
  simp only [mem_inter, S.mem_tr, W.mem_N]; tauto

/-- The selection of `Select.lean`, with all the marginals of the traces. -/
private theorem exists_tri (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    Nonempty S.Tri := by
  obtain ⟨z, y, hz, hy, hm, hs⟩ := S.select h hn
  have hyC : ∀ j, y j ∈ S.C := fun j => (S.mem_K.1 (hy j)).2
  have hzy : ∀ j, W.G.Adj (z j) (y j) := fun j => (S.mem_K.1 (hy j)).1
  have zz : ∀ j k, j ≠ k → 3 / 40 ≤ W.mass (ind (S.tr (z j) ∩ S.tr (z k))) ∧
      W.mass (ind (S.tr (z j) ∩ S.tr (z k))) ≤ 1 / 8 := fun j k hjk => by
    have h1 := abs_le.1 (hm j k hjk)
    rw [mass_inter_tr]
    constructor <;> linarith [h1.1, h1.2]
  have zy : ∀ j k, j ≠ k → 3 / 40 - 3 / 10 ^ 13 ≤ W.mass (ind (S.tr (z j) ∩ S.tr (y k))) ∧
      W.mass (ind (S.tr (z j) ∩ S.tr (y k))) ≤ 1 / 8 + 1 / 10 ^ 13 := fun j k hjk => by
    have h1 := zz j k hjk
    have h2 := S.split_ge (S.tr_subset (z j)) (hz k) (hyC k) (hzy k)
    have h3 := S.split_le (A := S.tr (z j)) (hzy k)
    have h4 := S.tr_ge (hz j)
    have h5 := S.tr_le (hz j)
    constructor <;> linarith [h1.1, h1.2]
  have yy : ∀ j k, j ≠ k → 3 / 40 - 4 / 10 ^ 13 ≤ W.mass (ind (S.tr (y j) ∩ S.tr (y k))) ∧
      W.mass (ind (S.tr (y j) ∩ S.tr (y k))) ≤ 1 / 8 + 4 / 10 ^ 13 := fun j k hjk => by
    have h1 := zy k j hjk.symm
    rw [inter_comm] at h1
    have h2 := S.split_ge (S.tr_subset (y j)) (hz k) (hyC k) (hzy k)
    have h3 := S.split_le (A := S.tr (y j)) (hzy k)
    have h4 := S.tr_ge (hyC j)
    have h5 := S.tr_le (hyC j)
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨⟨fun j s => if s then z j else y j, fun j s => ?_, fun j s => ?_,
    fun j k s t hjk => ?_, fun j k s t hjk => ?_, ?_⟩⟩
  · cases s
    · simpa using hyC j
    · simpa using hz j
  · cases s
    · simpa using (hzy j).symm
    · simpa using hzy j
  · have h1 := zy k j hjk.symm
    rw [inter_comm] at h1
    cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · exact (yy j k hjk).1
    · linarith [h1.1]
    · linarith [(zy j k hjk).1]
    · linarith [(zz j k hjk).1]
  · have h1 := zy k j hjk.symm
    rw [inter_comm] at h1
    cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · exact (yy j k hjk).2
    · linarith [h1.2]
    · linarith [(zy j k hjk).2]
    · linarith [(zz j k hjk).2]
  · simpa using hs

/-! ### The ten parts -/

namespace Tri

variable {S} (T : S.Tri)

private theorem H_disj_ne (j : Fin 3) {s t : Bool} (hst : s ≠ t) :
    Disjoint (T.H j s) (T.H j t) := by
  have : t = !s := by cases s <;> cases t <;> simp_all
  rw [this]; exact T.H_disj j s

private theorem atom_disj {a b c a' b' c' : Bool} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    Disjoint (T.atom a b c) (T.atom a' b' c') := by
  refine Finset.disjoint_left.2 fun i h1 h2 => ?_
  simp only [atom, mem_inter] at h1 h2
  rcases h with h | h | h
  · exact Finset.disjoint_left.1 (T.H_disj_ne 0 h) h1.1.1 h2.1.1
  · exact Finset.disjoint_left.1 (T.H_disj_ne 1 h) h1.1.2 h2.1.2
  · exact Finset.disjoint_left.1 (T.H_disj_ne 2 h) h1.2 h2.2

private theorem atom_sub₀ (a b c : Bool) : T.atom a b c ⊆ T.H 0 a :=
  inter_subset_left.trans inter_subset_left

private theorem atom_sub₁ (a b c : Bool) : T.atom a b c ⊆ T.H 1 b :=
  inter_subset_left.trans inter_subset_right

private theorem atom_sub₂ (a b c : Bool) : T.atom a b c ⊆ T.H 2 c := inter_subset_right

private theorem L_atom_disj (j : Fin 3) (s a b c : Bool) : Disjoint (T.L j s) (T.atom a b c) :=
  (S.disj_IC.symm.mono_left (T.L_sub j s)).mono_right ((T.atom_sub₀ a b c).trans (T.H_sub 0 a))

/-- The classes and the atoms as one family. -/
private noncomputable def piece : (Fin 3 × Bool) ⊕ (Bool × Bool × Bool) → Finset V
  | .inl p => T.L p.1 p.2
  | .inr q => T.atom q.1 q.2.1 q.2.2

private theorem piece_disj : ∀ p q, p ≠ q → Disjoint (T.piece p) (T.piece q)
  | .inl (j, s), .inl (k, t), h => by
    by_cases hjk : j = k
    · subst hjk
      have : t = !s := by cases s <;> cases t <;> simp_all
      rw [this]; exact T.L_disj j s
    · exact T.L_disj_ne hjk s t
  | .inl _, .inr _, _ => T.L_atom_disj _ _ _ _ _
  | .inr _, .inl _, _ => (T.L_atom_disj _ _ _ _ _).symm
  | .inr (a, b, c), .inr (a', b', c'), h => T.atom_disj (by
    by_contra hc
    push Not at hc
    dsimp only at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact h rfl)

/-- The labels of `pr`: the atoms are the pairs containing `4`. -/
private def code : Fin 10 → (Fin 3 × Bool) ⊕ (Bool × Bool × Bool) :=
  ![.inl (0, false), .inl (1, false), .inl (2, false), .inr (true, true, true), .inl (2, true),
    .inl (1, true), .inr (true, false, false), .inl (0, true), .inr (false, true, false),
    .inr (false, false, true)]

private theorem code_inj : ∀ x y, x ≠ y → code x ≠ code y := by decide

/-- The six classes and the four live atoms. -/
private noncomputable def part (x : Fin 10) : Finset V := T.piece (code x)

private theorem part_disj (x y : Fin 10) (hxy : x ≠ y) : Disjoint (T.part x) (T.part y) :=
  T.piece_disj _ _ (code_inj x y hxy)

private theorem part_le (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) (hT : T.Odd) (x : Fin 10) :
    W.mass (ind (T.part x)) ≤ 101 / 1000 := by
  have hL : ∀ j s, W.mass (ind (T.L j s)) ≤ 101 / 1000 := fun j s =>
    (T.L_le hn j s).trans (by norm_num)
  have hA := T.alive hT
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨a1, a2, a3, a4⟩ := hA
  fin_cases x
  exacts [hL 0 false, hL 1 false, hL 2 false, a1.2, hL 2 true, hL 1 true, a2.2, hL 0 true,
    a3.2, a4.2]

private theorem part_sum (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) (hT : T.Odd) :
    ∑ x, max 0 (1 / 10 - W.mass (ind (T.part x))) ≤ 2 / 10 ^ 4 := by
  have hL : ∀ j s, max 0 (1 / 10 - W.mass (ind (T.L j s))) ≤
      1 / 10 + 2 / 10 ^ 6 - W.mass (ind (T.L j s)) := fun j s =>
    max_le (by linarith [T.L_le hn j s]) (by linarith)
  have hA := T.alive hT
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have hB : ∀ m : ℝ, 1 / 10 - 343 / 10 ^ 7 ≤ m → max 0 (1 / 10 - m) ≤ 343 / 10 ^ 7 := fun m hm =>
    max_le (by norm_num) (by linarith)
  have h1 := T.L_sum
  simp only [Fin.sum_univ_ofNat]
  change max 0 (1 / 10 - W.mass (ind (T.L 0 false))) + max 0 (1 / 10 - W.mass (ind (T.L 1 false))) +
    max 0 (1 / 10 - W.mass (ind (T.L 2 false))) +
    max 0 (1 / 10 - W.mass (ind (T.atom true true true))) +
    max 0 (1 / 10 - W.mass (ind (T.L 2 true))) + max 0 (1 / 10 - W.mass (ind (T.L 1 true))) +
    max 0 (1 / 10 - W.mass (ind (T.atom true false false))) +
    max 0 (1 / 10 - W.mass (ind (T.L 0 true))) +
    max 0 (1 / 10 - W.mass (ind (T.atom false true false))) +
    max 0 (1 / 10 - W.mass (ind (T.atom false false true))) ≤ _
  linarith [hL 0 false, hL 0 true, hL 1 false, hL 1 true, hL 2 false, hL 2 true, hB _ a1.1,
    hB _ a2.1, hB _ a3.1, hB _ a4.1]

private theorem part_miss (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    ∑ x, ∑ y, (if PAdj x y then W.mass (ind (T.part x)) * W.mass (ind (T.part y)) -
      W.Q (ind (T.part x)) (ind (T.part y)) else 0) ≤ 7 / 10 ^ 6 := by
  rw [sum_PAdj (fun x y => W.mass (ind (T.part x)) * W.mass (ind (T.part y)) -
    W.Q (ind (T.part x)) (ind (T.part y))) fun x y => by rw [mul_comm, W.Q_comm]]
  have c := T.miss_classes h hn
  have e08 := T.miss_atom (T.atom_sub₀ false true false)
  have e09 := T.miss_atom (T.atom_sub₀ false false true)
  have e16 := T.miss_atom (T.atom_sub₁ true false false)
  have e19 := T.miss_atom (T.atom_sub₁ false false true)
  have e26 := T.miss_atom (T.atom_sub₂ true false false)
  have e28 := T.miss_atom (T.atom_sub₂ false true false)
  have e43 := T.miss_atom (T.atom_sub₂ true true true)
  have e49 := T.miss_atom (T.atom_sub₂ false false true)
  have e53 := T.miss_atom (T.atom_sub₁ true true true)
  have e58 := T.miss_atom (T.atom_sub₁ false true false)
  have e73 := T.miss_atom (T.atom_sub₀ true true true)
  have e76 := T.miss_atom (T.atom_sub₀ true false false)
  have p0 : T.part 0 = T.L 0 false := rfl
  have p1 : T.part 1 = T.L 1 false := rfl
  have p2 : T.part 2 = T.L 2 false := rfl
  have p3 : T.part 3 = T.atom true true true := rfl
  have p4 : T.part 4 = T.L 2 true := rfl
  have p5 : T.part 5 = T.L 1 true := rfl
  have p6 : T.part 6 = T.atom true false false := rfl
  have p7 : T.part 7 = T.L 0 true := rfl
  have p8 : T.part 8 = T.atom false true false := rfl
  have p9 : T.part 9 = T.atom false false true := rfl
  simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
  linarith

end Tri

theorem exists_petersen (h : W.Dense) (hn : ∀ w ∈ S.C, S.n w ≤ 1 / 10 + 2 / 10 ^ 6) :
    ∃ K : Fin 10 → Finset V, (∀ x y, x ≠ y → Disjoint (K x) (K y)) ∧
      (∀ x, W.mass (ind (K x)) ≤ 101 / 1000) ∧
      ∑ x, max 0 (1 / 10 - W.mass (ind (K x))) ≤ 2 / 10 ^ 4 ∧
      ∑ x, ∑ y, (if PAdj x y then
        W.mass (ind (K x)) * W.mass (ind (K y)) - W.Q (ind (K x)) (ind (K y)) else 0) ≤
          7 / 10 ^ 6 := by
  obtain ⟨T₀⟩ := S.exists_tri h hn
  obtain ⟨T, hT⟩ := T₀.parity h hn
  exact ⟨T.part, T.part_disj, T.part_le hn hT, T.part_sum hn hT, T.part_miss h hn⟩

end Setup

end WG

end Erdos128
