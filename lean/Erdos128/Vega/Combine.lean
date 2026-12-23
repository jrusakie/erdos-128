import Erdos128.Vega.Table

/-!
# Nonnegative combinations of the entries of the tables

The combinations formed by the checker are nonnegative; hence a certified leaf is impossible.
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- The common loop of `Chk.comb` and `Chk.rows`: if `A - E k` satisfies `Q b` for all `k`, where
`Q B N` is closed under nonnegative combinations, then so does `Y * A - P` with the bound `Y * b`;
each of the `n` remaining items adds less than `2 ^ w` to `Y`. -/
private theorem loop_sound {Q : ℤ → ℤ → Prop} (mono : ∀ {B C N}, Q B N → B ≤ C → Q C N)
    (add : ∀ {B C N M}, Q B N → Q C M → Q (B + C) (N + M))
    (smul : ∀ (y : ℕ) {B N}, Q B N → Q (y * B) (y * N)) {b : ℤ} (hb : 0 ≤ b) (A : ℕ) (E : ℕ → ℕ)
    (hE : ∀ k, Q b (Int.subNatNat A (E k))) (w s n : ℕ) :
    ∀ (c P Y K : ℕ), Y ≤ K * 2 ^ w → Q (Y * b) (Int.subNatNat (Nat.mul Y A) P) →
      Q ((K + n : ℕ) * 2 ^ w * b)
        (Nat.rec (motive := fun _ => Nat → Nat → Nat → Int)
          (fun _ P Y => Int.subNatNat (Nat.mul Y A) P)
          (fun _ ih c P Y => ih (Nat.shiftRight c s)
            (Nat.add P (Nat.mul (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)) (E (Nat.mod c 256))))
            (Nat.add Y (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)))) n c P Y) := by
  induction n with
  | zero =>
    intro c P Y K hY h
    exact mono h (mul_le_mul_of_nonneg_right (by exact_mod_cast hY) hb)
  | succ n ih =>
    intro c P Y K hY h
    have hy := (Nat.mod_lt (Nat.shiftRight c 8) (Nat.two_pow_pos w)).le
    have h' := add h (smul (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)) (hE (Nat.mod c 256)))
    rw [show K + (n + 1) = K + 1 + n by omega]
    refine ih _ _ _ (K + 1) (by rw [add_mul, one_mul]; exact Nat.add_le_add hY hy) ?_
    generalize Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w) = y at h' ⊢
    convert h' using 1
    · rw [Nat.add_eq]; push_cast; ring
    · simp only [Int.subNatNat_eq_coe, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem comb_sound {T n : ℕ} (h : TabT v T n) (w k c : ℕ) :
    ∃ x, 0 ≤ x ∧ Lin v (k * 2 ^ w * 2048) (Chk.comb T w k c) x := by
  have := loop_sound (Q := fun B N => ∃ x, 0 ≤ x ∧ Lin v B N x)
    (fun ⟨x, hx, h⟩ hB => ⟨x, hx, h.mono hB⟩)
    (fun ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => ⟨x + y, add_nonneg hx hy, h.add h'⟩)
    (fun y _ _ ⟨x, hx, h⟩ => ⟨(y : ℤ) * x, by positivity, by simpa using h.smul (y : ℤ)⟩)
    (b := 2048) (by norm_num) (Nat.mul 2048 Chk.one) (Chk.entry T) h.2 w (Nat.add 8 w) k c 0 0 0
    (Nat.zero_le _) ⟨0, le_rfl, by simpa [Int.subNatNat_eq_coe] using Lin.zero⟩
  rw [Nat.zero_add] at this
  exact this

theorem rows_sound {R m : ℕ} (h : TabR v e R m) {w : ℕ} (hw : w ≤ 43) (k c : ℕ) :
    ∃ x, 0 ≤ x ∧ Quad v e (k * 2 ^ 85) (Chk.rows R w k c) x := by
  have := loop_sound (Q := fun B N => ∃ x, 0 ≤ x ∧ Quad v e B N x)
    (fun ⟨x, hx, h⟩ hB => ⟨x, hx, h.mono hB⟩)
    (fun ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => ⟨x + y, add_nonneg hx hy, h.add h'⟩)
    (fun y _ _ ⟨x, hx, h⟩ => ⟨(y : ℤ) * x, by positivity, by simpa using h.smul (y : ℤ)⟩)
    (b := 2 ^ 42) (by positivity) (Nat.mul (Nat.pow 2 42) Chk.allR) (Chk.entryR R) h.2 w (Nat.add 8 w) k c
    0 0 0 (Nat.zero_le _) ⟨0, le_rfl, by simpa [Int.subNatNat_eq_coe] using Quad.zero⟩
  obtain ⟨x, hx, h'⟩ := this
  refine ⟨x, hx, h'.mono ?_⟩
  rw [Nat.zero_add, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

/-- The common loop of `Chk.groups` and `Chk.squares`: a sum of `n` terms with the bound `b`. -/
private theorem sum_sound {b : ℤ} (f : ℕ → ℤ) (g : ℕ → ℕ)
    (hf : ∀ c, ∃ x, 0 ≤ x ∧ Quad v e b (f c) x) (n : ℕ) :
    ∀ (c : ℕ) (a B : ℤ), (∃ x, 0 ≤ x ∧ Quad v e B a x) → ∃ x, 0 ≤ x ∧ Quad v e (B + n * b)
      (Nat.rec (motive := fun _ => Nat → Int → Int) (fun _ a => a)
        (fun _ ih c a => ih (g c) (Int.add a (f c))) n c a) x := by
  induction n with
  | zero => intro c a B h; simpa using h
  | succ n ih =>
    rintro c a B ⟨x, hx, h⟩
    obtain ⟨y, hy, h'⟩ := hf c
    have := ih (g c) (Int.add a (f c)) (B + b) ⟨x + y, add_nonneg hx hy, h.add h'⟩
    rwa [show B + ((n + 1 : ℕ) : ℤ) * b = B + b + n * b by push_cast; ring]

theorem groups_sound {T n : ℕ} (h : TabT v T n) {w : ℕ} (hw : w ≤ 43) (k c : ℕ) :
    ∃ x, 0 ≤ x ∧ Quad v e (k * 2 ^ 72) (Chk.groups T w k c) x := by
  have hp : (2 : ℤ) ^ w ≤ 2 ^ 43 := pow_le_pow_right₀ (by norm_num) hw
  have := sum_sound (v := v) (e := e) (b := 2 ^ 72)
    (fun c => Int.mul (Chk.form T (Nat.mod c 256))
      (Chk.comb T w (Nat.mod (Nat.shiftRight c 8) 64) (Nat.shiftRight c 14)))
    (fun c => Nat.shiftRight c
      (Nat.add 14 (Nat.mul (Nat.add 8 w) (Nat.mod (Nat.shiftRight c 8) 64))))
    (fun c => ?_) k c (Int.ofNat 0) 0 ⟨0, le_rfl, Quad.zero⟩
  · rw [zero_add] at this
    exact this
  · obtain ⟨x, hx, h1⟩ := h.2 (Nat.mod c 256)
    have hm : Nat.mod (Nat.shiftRight c 8) 64 < 64 := Nat.mod_lt _ (by norm_num)
    generalize Nat.mod (Nat.shiftRight c 8) 64 = m at hm
    obtain ⟨y, hy, h2⟩ := comb_sound h w m (Nat.shiftRight c 14)
    refine ⟨x * y, mul_nonneg hx hy, (h1.mul h2).mono ?_⟩
    have hm' : (m : ℤ) ≤ 63 := by omega
    nlinarith [mul_le_mul hm' hp (by positivity) (by norm_num)]

/-- all coefficients of `Chk.one` are equal to one -/
private theorem one_eq : Chk.one = ∑ i : Fin 13, 2 ^ (96 * rul i) := by
  rw [Chk.one, expand_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [show 8191 >>> (1 * (i : ℕ)) % 2 ^ 1 = 1 by revert i; decide, one_mul]

/-- the linear form whose square is formed by `Chk.squares` -/
private theorem square_lin (c : ℕ) :
    ∃ x, Lin v 1024 (Int.subNatNat (Chk.expand 11 c) (Nat.mul 1024 Chk.one)) x := by
  refine ⟨_, fun i => ((c >>> (11 * (i : ℕ)) % 2 ^ 11 : ℕ) : ℤ) - 1024, fun i => ?_, ?_, rfl⟩
  · dsimp only
    rw [abs_le]
    omega
  · rw [Int.subNatNat_eq_coe, Nat.mul_eq, one_eq, expand_eq]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm

theorem squares_sound {w : ℕ} (hw : w ≤ 43) (k c : ℕ) :
    ∃ x, 0 ≤ x ∧ Quad v e (k * 2 ^ 64) (Chk.squares w k c) x := by
  have := sum_sound (v := v) (e := e) (b := 2 ^ 64)
    (fun c => Int.mul (Int.ofNat (Nat.mod c (Nat.pow 2 w))) ((fun q => Int.mul q q)
      (Int.subNatNat (Chk.expand 11 (Nat.shiftRight c w)) (Nat.mul 1024 Chk.one))))
    (fun c => Nat.shiftRight c (Nat.add 143 w))
    (fun c => ?_) k c (Int.ofNat 0) 0 ⟨0, le_rfl, Quad.zero⟩
  · rw [zero_add] at this
    exact this
  · obtain ⟨x, h⟩ := square_lin (v := v) (Nat.shiftRight c w)
    have hy : Nat.mod c (Nat.pow 2 w) < 2 ^ 43 :=
      (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le (Nat.pow_le_pow_right (by norm_num) hw)
    generalize Nat.mod c (Nat.pow 2 w) = y at hy
    refine ⟨((y : ℤ) : ℝ) * (x * x), mul_nonneg (by positivity) (mul_self_nonneg x),
      ((h.mul h).smul (y : ℤ)).mono ?_⟩
    rw [Nat.abs_cast]
    omega

theorem leaf_sound (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) (hs : ∑ i, mass v i = 1)
    {T n R m : ℕ} (hT : TabT v T n) (hR : TabR v e R m) {g r q : ℕ}
    (h : Chk.leafOK T R g r q = true) : False := by
  obtain ⟨hw, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hg, hw⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hr, hq⟩ := Bool.and_eq_true_iff.mp hw
  have lt (a : ℕ) : Chk.num a < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨x, hx, h1⟩ := groups_sound (e := e) hT (Nat.le_of_ble_eq_true hg) (Chk.num g)
    (Nat.shiftRight g 12)
  obtain ⟨y, hy, h2⟩ := rows_sound hR (Nat.le_of_ble_eq_true hr) (Chk.num r) (Nat.shiftRight r 12)
  obtain ⟨z, hz, h3⟩ := squares_sound (v := v) (e := e) (Nat.le_of_ble_eq_true hq) (Chk.num q)
    (Nat.shiftRight q 12)
  have h0 : Quad v e (2 * (2 * 2)) Chk.sq _ := Lin.tot.mul Lin.tot
  have := Quad.nonneg hv he (h0.add (h1.add (h2.add h3))).neg
    (by have := lt g; have := lt r; have := lt q; omega) h
  rw [hs] at this
  linarith

end Erdos128.Vega
