import Erdos128.Vega.Half
import Erdos128.Vega.Root

/-!
# Soundness of the certificate checker
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- The thirteen variables are class masses. -/
private theorem mass_nonneg (h : ∀ i, 0 ≤ mass v i) : ∀ i, 0 ≤ v i := by
  intro i
  match i with
  | 0 => exact h 0
  | 1 => exact h 1
  | 2 => exact h 2
  | 3 => exact h 3
  | 4 => exact h 4
  | 5 => exact h 6
  | 6 => exact h 7
  | 7 => exact h 8
  | 8 => exact h 9
  | 9 => exact h 10
  | 10 => exact h 11
  | 11 => exact h 12
  | 12 => exact h 13

private theorem and_left {a b : Bool} (h : and a b = true) : a = true :=
  (Bool.and_eq_true_iff.1 h).1

private theorem and_right {a b : Bool} (h : and a b = true) : b = true :=
  (Bool.and_eq_true_iff.1 h).2

private theorem phi_lt (c : ℕ) : Chk.phi c < 2 ^ 33 := Nat.mod_lt _ (Nat.two_pow_pos 33)

section

attribute [local irreducible] Chk.w0 Chk.w1 Chk.w2 Chk.w3 Chk.w4 Chk.w5 Chk.w6 Chk.w7 Chk.w8 Chk.w9
  Chk.w10 Chk.w11 Chk.w12 Chk.w13 Chk.clsOK Chk.cls Chk.sumOK Chk.sum14 Chk.halfRow Chk.pushR
  Chk.push Chk.expand Chk.one Chk.rotOK Chk.rotRow Chk.leafOK Chk.phi Chk.lowOK

/-- The checker accepts only certificates of contradictions. -/
theorem chk_sound (h : P2 (mass v) e) (t : Tr) : ∀ T n R m : ℕ, TabT v T n → TabR v e R m →
    Chk.chk t T n R m = true → False := by
  have hv := mass_nonneg h.w0
  induction t with
  | leaf g r q =>
    intro T n R m hT hR hc
    exact leaf_sound hv h.e0 h.w1 hT hR hc
  | split c l r ihl ihr =>
    intro T n R m hT hR hc
    rcases le_total 0 (cval v c) with h0 | h0
    · exact ihl _ _ _ _ (hT.push c h0) hR (and_left hc)
    · exact ihr _ _ _ _ (hT.push_neg c h0) hR (and_right hc)
  | rule hd c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 b0 b1 b2 b3 b4 b5 tau t ih =>
    intro T n R m hT hR hc
    have a0 := and_left hc
    have a1 := and_right a0
    have a2 := and_right a1
    have a3 := and_right a2
    have a4 := and_right a3
    have a5 := and_right a4
    have a6 := and_right a5
    have a7 := and_right a6
    have a8 := and_right a7
    have a9 := and_right a8
    have a10 := and_right a9
    have a11 := and_right a10
    have a12 := and_right a11
    have a13 := and_right a12
    have a14 := and_right a13
    have l0 := and_left a14
    have l1 := and_right l0
    have l2 := and_right l1
    have l3 := and_right l2
    have l4 := and_right l3
    obtain ⟨x, hx, hN⟩ := rule_sound h hT (Chk.phi hd) (Nat.shiftRight hd 33) tau (phi_lt hd)
      ![c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]
      ![b0, b1, b2, b3, b4, b5, 0, 0, 0, 0, 0, 0, 0, 0] (fun i => by
        match i with
        | 0 => exact and_left a0
        | 1 => exact and_left a1
        | 2 => exact and_left a2
        | 3 => exact and_left a3
        | 4 => exact and_left a4
        | 5 => exact and_left a5
        | 6 => exact and_left a6
        | 7 => exact and_left a7
        | 8 => exact and_left a8
        | 9 => exact and_left a9
        | 10 => exact and_left a10
        | 11 => exact and_left a11
        | 12 => exact and_left a12
        | 13 => exact and_left a13) (fun i => by
        match i with
        | 0 => exact and_left l0
        | 1 => exact and_left l1
        | 2 => exact and_left l2
        | 3 => exact and_left l3
        | 4 => exact and_left l4
        | 5 => exact and_right l4
        | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => exact low_zero _ _ _) (and_right a14)
    exact ih _ _ _ _ hT (hR.push hv h.e0 hN hx) (and_right hc)
  | rot l K c t ih =>
    intro T n R m hT hR hc
    obtain ⟨x, hx, hN⟩ := rot_sound h hT (and_left hc)
    exact ih _ _ _ _ hT (hR.push hv h.e0 hN hx) (and_right hc)

/-- Appending forms which are nonnegative at `v` to the table of linear forms. -/
private theorem pushes_sound (cs : List ℕ) : ∀ T n : ℕ, TabT v T n → (∀ c ∈ cs, 0 ≤ cval v c) →
    TabT v (Chk.pushes cs T n) (n + cs.length) := by
  induction cs with
  | nil => exact fun T n hT _ => hT
  | cons c cs ih =>
    intro T n hT hc
    have := ih _ _ (hT.push c (hc c List.mem_cons_self))
      fun d hd => hc d (List.mem_cons_of_mem _ hd)
    rw [List.length_cons, Nat.add_comm cs.length, ← Nat.add_assoc]
    exact this

end

/-- No solution of the system satisfies the linear inequalities with the given codes. -/
def Bad (path : List ℕ) : Prop :=
  ∀ v e, P2 (mass v) e → (∀ c ∈ path, 0 ≤ cval v c) → False

theorem run_sound {path : List ℕ} {t : Tr} (h : Chk.run path t = true) : Bad path := by
  intro v e hP hc
  exact chk_sound hP t _ _ _ _ (pushes_sound path _ _ (root_T hP) hc) (root_R hP) h

/-- `c'` is the code of the negative of the form with code `c`. -/
def negCode (c c' : ℕ) : Bool :=
  (List.range 13).all fun i => c >>> (12 * i) % 4096 + c' >>> (12 * i) % 4096 == 4096

theorem cval_neg {c c' : ℕ} (h : negCode c c' = true) (v : Fin 13 → ℝ) : cval v c' = -cval v c := by
  rw [cval, cval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := List.all_eq_true.1 h i (List.mem_range.2 i.isLt)
  have hr : ((c >>> (12 * (i : ℕ)) % 4096 : ℕ) : ℝ) + (c' >>> (12 * (i : ℕ)) % 4096 : ℕ) =
      4096 := by exact_mod_cast beq_iff_eq.1 hi
  linear_combination (-v i) * hr

theorem Bad.split {path : List ℕ} (c c' : ℕ) (h : negCode c c' = true) (h1 : Bad (path ++ [c]))
    (h2 : Bad (path ++ [c'])) : Bad path := by
  intro v e hP hc
  rcases le_total 0 (cval v c) with h0 | h0
  · refine h1 v e hP fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact hc d hd
    · rwa [List.mem_singleton.1 hd]
  · refine h2 v e hP fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact hc d hd
    · rw [List.mem_singleton.1 hd, cval_neg h]
      exact neg_nonneg.2 h0

/-- The masses of the fourteen classes determine the thirteen variables. -/
theorem P2.exists_mass {w : Fin 14 → ℝ} (h : P2 w e) : ∃ v, mass v = w := by
  refine ⟨![w 0, w 1, w 2, w 3, w 4, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13], ?_⟩
  have h5 : w 0 + w 1 + w 2 - w 3 - w 4 = w 5 := by linarith [h.bal]
  funext i
  match i with
  | 5 => exact h5
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl

end Erdos128.Vega
