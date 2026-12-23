import Erdos128.Vega.Combine

/-!
# Affine halves and the rotation inequality in the checker
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- the edge mass allowed for the undecided pair `t` of a half with masses `m`, where `m i` is at
most `φ i` times and at least `α i` times the class mass `w i` -/
noncomputable def pairMass (w : Fin 14 → ℝ) (e : Fin 6 → ℝ) (md : ℕ) (φ α m : Fin 14 → ℝ)
    (t : Fin 6) : ℝ :=
  if (md >>> (t : ℕ)) % 2 = 1 then m (unk t).1 * m (unk t).2 +
    α (unk t).1 * α (unk t).2 * (e t - w (unk t).1 * w (unk t).2)
  else φ (unk t).1 * φ (unk t).2 * e t

/-- The condition on halves for masses `α i * w i ≤ m i ≤ φ i * w i`, with common scale `S`. -/
theorem half_real {w : Fin 14 → ℝ} (h : P2 w e) (md : ℕ) {S : ℝ} {φ α m : Fin 14 → ℝ}
    (hφ0 : ∀ i, 0 ≤ φ i) (hφ : ∀ i, φ i ≤ S) (hm0 : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ φ i * w i)
    (hα0 : ∀ i, 0 ≤ α i) (hα : ∀ i, α i * w i ≤ m i) (hs : S ≤ 2 * ∑ i, m i) :
    0 ≤ 25 * (K0 m + ∑ t, pairMass w e md φ α m t) - 2 * (∑ i, m i) ^ 2 := by
  have hS0 : 0 ≤ S := (hφ0 0).trans (hφ 0)
  rcases hS0.eq_or_lt with rfl | hS
  · have hφ' : ∀ i, φ i = 0 := fun i => le_antisymm (hφ i) (hφ0 i)
    have hm' : ∀ i, m i = 0 := fun i => le_antisymm (by simpa [hφ' i] using hm i) (hm0 i)
    have hα' : ∀ i, α i * w i = 0 := fun i =>
      le_antisymm ((hα i).trans_eq (hm' i)) (mul_nonneg (hα0 i) (h.w0 i))
    have hP : ∀ t, 0 ≤ pairMass w e md φ α m t := fun t => by
      unfold pairMass
      split_ifs
      · have h1 := mul_nonneg (mul_nonneg (hα0 (unk t).1) (hα0 (unk t).2)) (h.e0 t)
        have h2 : α (unk t).1 * w (unk t).1 * (α (unk t).2 * w (unk t).2) = 0 := by
          rw [hα', zero_mul]
        rw [hm', hm']
        linarith
      · rw [hφ', hφ']
        simp
    have hK : K0 m = 0 := by simp [K0, known, hm']
    have hM : ∑ i, m i = 0 := by simp [hm']
    have := sum_nonneg fun t (_ : t ∈ univ) => hP t
    rw [hK, hM]
    linarith
  have hw := h.w0
  have hle : ∀ i, m i ≤ S * w i := fun i =>
    (hm i).trans (mul_le_mul_of_nonneg_right (hφ i) (hw i))
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 14 → ℝ, ∀ i, θ i = m i / (S * w i) := ⟨_, fun _ => rfl⟩
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => hθ i ▸ div_nonneg (hm0 i) (mul_nonneg hS0 (hw i))
  have hθm : ∀ i, S * (θ i * w i) = m i := fun i => by
    rcases (hw i).eq_or_lt with hi | hi
    · have := hle i
      rw [← hi] at this ⊢
      linarith [hm0 i]
    · rw [hθ i]
      field_simp
  have hθφ : ∀ i, S * θ i ≤ φ i := fun i => by
    rcases (hw i).eq_or_lt with hi | hi
    · rw [hθ i, ← hi]
      simpa using hφ0 i
    · refine le_of_mul_le_mul_right ?_ hi
      linarith [hm i, hθm i]
  have hθ1 : ∀ i, θ i ≤ 1 := fun i =>
    le_of_mul_le_mul_left (by linarith [hθφ i, hφ i] : S * θ i ≤ S * 1) hS
  have hsum : S * ∑ i, θ i * w i = ∑ i, m i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => hθm i
  have hK : S ^ 2 * K0 (fun i => θ i * w i) = K0 m := by
    simp only [K0, known, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← hθm]
    ring
  have hαθ : ∀ i, 0 < w i → α i ≤ S * θ i := fun i hi => by
    refine le_of_mul_le_mul_right ?_ hi
    linarith [hα i, hθm i]
  have hP : S ^ 2 * ∑ t, θ (unk t).1 * θ (unk t).2 * e t ≤ ∑ t, pairMass w e md φ α m t := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    unfold pairMass
    split_ifs
    · have hu := h.eU t
      rcases (hw (unk t).1).eq_or_lt with h1 | h1
      · rw [← h1, zero_mul] at hu ⊢
        rw [le_antisymm hu (h.e0 t), ← hθm (unk t).1, ← h1]
        simp
      rcases (hw (unk t).2).eq_or_lt with h2 | h2
      · rw [← h2, mul_zero] at hu ⊢
        rw [le_antisymm hu (h.e0 t), ← hθm (unk t).2, ← h2]
        simp
      have h3 := mul_le_mul (hαθ _ h1) (hαθ _ h2) (hα0 _) (mul_nonneg hS0 (hθ0 _))
      have h4 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hu)
      rw [← hθm (unk t).1, ← hθm (unk t).2]
      linarith
    · have := mul_le_mul (hθφ (unk t).1) (hθφ (unk t).2) (mul_nonneg hS0 (hθ0 _)) (hφ0 _)
      linarith [mul_le_mul_of_nonneg_right this (h.e0 t)]
  have hhalf := h.half θ hθ0 hθ1 (le_of_mul_le_mul_left (by linarith) hS)
  have := mul_le_mul_of_nonneg_left hhalf (sq_nonneg S)
  rw [← hsum]
  linarith [mul_pow S (∑ i, θ i * w i) 2]

theorem ge0_sound (hv : ∀ i, 0 ≤ v i) {T n : ℕ} (hT : TabT v T n) {B N : ℤ} {x : ℝ}
    (hN : Lin v B N x) (hB : B ≤ 2 ^ 70) {c : ℕ} (h : Chk.ge0 T N c = true) : 0 ≤ x := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hD : 1 ≤ c % 2 ^ 24 := Nat.le_of_ble_eq_true h1
  have hD' : c % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
  obtain ⟨y, hy, hL⟩ := comb_sound hT ((c >>> 24) % 64) ((c >>> 30) % 32) (c >>> 35)
  have hk : (c >>> 30) % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  have hw : 2 ^ ((c >>> 24) % 64) ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
  have hb : (((c >>> 30) % 32 : ℕ) : ℤ) * 2 ^ ((c >>> 24) % 64) * 2048 ≤ 31 * 2 ^ 63 * 2048 := by
    exact_mod_cast Nat.mul_le_mul_right 2048 (Nat.mul_le_mul hk hw)
  have hx := (((hN.mono hB).smul ((c % 2 ^ 24 : ℕ) : ℤ)).sub (hL.mono hb)).nonneg hv ?_ h2
  · rw [Int.cast_natCast] at hx
    have hD0 : (0 : ℝ) < (c % 2 ^ 24 : ℕ) := by exact_mod_cast hD
    exact nonneg_of_mul_nonneg_right (by linarith) hD0
  · rw [Nat.abs_cast]
    have : ((c % 2 ^ 24 : ℕ) : ℤ) < 2 ^ 24 := by exact_mod_cast hD'
    linarith

/-- The factor `phi` has `33` bits. -/
private theorem phi_lt (c : ℕ) : (Chk.phi c : ℤ) < 2 ^ 33 := by
  exact_mod_cast Nat.mod_lt c (by norm_num : 2 ^ 33 > 0)

theorem cls_sound (hv : ∀ i, 0 ≤ v i) {T n : ℕ} (hT : TabT v T n) {S : ℕ} {W : ℤ} {y : ℝ}
    (hW : Lin v 1 W y) (hy : 0 ≤ y) {c : ℕ} (h : Chk.clsOK T S W c = true) :
    Chk.phi c ≤ S ∧ ∃ m, Lin v (2 ^ 40) (Chk.cls T W c) m ∧ 0 ≤ m ∧ m ≤ Chk.phi c * y := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Nat.le_of_ble_eq_true h1, ?_⟩
  have hφ := phi_lt c
  have hWφ := hW.smul (Chk.phi c : ℤ)
  rw [Nat.abs_cast, mul_one, Int.cast_natCast] at hWφ
  obtain hc | ⟨k, hc⟩ : Chk.cnt c = 0 ∨ ∃ k, Chk.cnt c = k + 1 :=
    (Chk.cnt c).eq_zero_or_eq_succ_pred.imp_right fun h => ⟨_, h⟩
  · have hM : Chk.cls T W c = (Chk.phi c : ℤ) * W := by
      unfold Chk.cls
      rw [hc]
      rfl
    rw [hM]
    exact ⟨_, hWφ.mono (by linarith), mul_nonneg (Nat.cast_nonneg _) hy, le_rfl⟩
  · have hM : Chk.cls T W c = Chk.comb T 36 (Chk.cnt c) (c >>> 38) := by
      unfold Chk.cls
      generalize Chk.comb T 36 (Chk.cnt c) (Nat.shiftRight c 38) = z
      rw [hc]
    rw [hc] at h2
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨m, hm, hL⟩ := comb_sound hT 36 (Chk.cnt c) (c >>> 38)
    rw [← hM] at hL
    have hk : (Chk.cnt c : ℤ) < 32 := by exact_mod_cast Nat.mod_lt _ (by norm_num : 32 > 0)
    have hL' := hL.tight (by linarith) h3
    refine ⟨m, hL', hm, sub_nonneg.mp ?_⟩
    exact ge0_sound hv hT (hWφ.sub hL') (by linarith) h4

theorem low_sound (hv : ∀ i, 0 ≤ v i) {T n : ℕ} (hT : TabT v T n) {W M : ℤ} {y m : ℝ}
    (hW : Lin v 1 W y) (hM : Lin v (2 ^ 40) M m) (hm : 0 ≤ m) {b : ℕ}
    (h : Chk.lowOK T W M b = true) : (Chk.phi b : ℝ) * y ≤ m := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    simpa using hm
  · have hW' := hW.smul (Chk.phi b : ℤ)
    rw [Nat.abs_cast, mul_one, Int.cast_natCast] at hW'
    exact sub_nonneg.mp (ge0_sound hv hT (hM.sub hW') (by linarith [phi_lt b]) h)

/-- The code `0` stands for the lower factor `0`. -/
theorem low_zero (T : ℕ) (W M : ℤ) : Chk.lowOK T W M 0 = true := rfl

/-- The packed edge mass of an undecided pair. -/
private theorem pair_sound (md : ℕ) (t : Fin 6) (a b a' b' : ℕ) {W W' M N : ℤ} {w w' m n : ℝ}
    (hW : Lin v 1 W w) (hW' : Lin v 1 W' w') (hM : Lin v (2 ^ 40) M m) (hN : Lin v (2 ^ 40) N n) :
    Quad v e (2 ^ 82) (Chk.pair md t (96 * epos t) a b a' b' W W' M N)
      (if (md >>> (t : ℕ)) % 2 = 1 then m * n + (Chk.phi a' : ℝ) * Chk.phi b' * (e t - w * w')
        else (Chk.phi a : ℝ) * Chk.phi b * e t) := by
  unfold Chk.pair
  split_ifs with h
  · rw [show Nat.beq (Nat.mod (Nat.shiftRight md t) 2) 1 = true from Nat.beq_eq.mpr h]
    have hq := ((Quad.edge (v := v) (e := e) t).sub (hW.mul hW')).smul
      ((Chk.phi a' * Chk.phi b' : ℕ) : ℤ)
    have hs : (Int.ofNat (Nat.pow 2 (96 * epos t)) : ℤ) = 2 ^ (96 * epos t) :=
      Nat.cast_pow 2 _
    have hb : 2 * (2 ^ 40 * 2 ^ 40) + |((Chk.phi a' * Chk.phi b' : ℕ) : ℤ)| * (1 + 2 * (1 * 1)) ≤
        2 ^ 82 := by
      rw [Nat.abs_cast, Nat.cast_mul]
      have := mul_le_mul (phi_lt a').le (phi_lt b').le (Int.natCast_nonneg _) (by norm_num)
      linarith
    have := ((hM.mul hN).add hq).mono hb
    rw [← hs] at this
    push_cast at this
    exact this
  · rw [show Nat.beq (Nat.mod (Nat.shiftRight md t) 2) 1 = false from
      Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h')]
    have hq := (Quad.edge (v := v) (e := e) t).smul ((Chk.phi a * Chk.phi b : ℕ) : ℤ)
    have hs : (Int.ofNat (Nat.shiftLeft (Nat.mul (Chk.phi a) (Chk.phi b)) (96 * epos t)) : ℤ) =
        ((Chk.phi a * Chk.phi b : ℕ) : ℤ) * 2 ^ (96 * epos t) := by
      change (((Chk.phi a * Chk.phi b) <<< (96 * epos t) : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq]
      push_cast
      rfl
    have hb : |((Chk.phi a * Chk.phi b : ℕ) : ℤ)| * 1 ≤ 2 ^ 82 := by
      rw [Nat.abs_cast, mul_one, Nat.cast_mul]
      have := mul_le_mul (phi_lt a).le (phi_lt b).le (Int.natCast_nonneg _) (by norm_num)
      linarith
    have := hq.mono hb
    rw [← hs] at this
    simpa using this

/-- The packed total mass of a half. -/
private theorem sum14_sound {M : Fin 14 → ℤ} {m : Fin 14 → ℝ}
    (hM : ∀ i, Lin v (2 ^ 40) (M i) (m i)) :
    Lin v (2 ^ 44) (Chk.sum14 (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) (M 7) (M 8) (M 9) (M 10)
      (M 11) (M 12) (M 13)) (∑ i, m i) := by
  have h := (hM 0).add <| (hM 1).add <| (hM 2).add <| (hM 3).add <| (hM 4).add <| (hM 5).add <|
    (hM 6).add <| (hM 7).add <| (hM 8).add <| (hM 9).add <| (hM 10).add <| (hM 11).add <|
    (hM 12).add (hM 13)
  refine (congrArg (Lin v (2 ^ 44) _) ?_).mp (h.mono (by norm_num))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp

section

attribute [local irreducible] Chk.w0 Chk.w1 Chk.w2 Chk.w3 Chk.w4 Chk.w5 Chk.w6 Chk.w7 Chk.w8 Chk.w9
  Chk.w10 Chk.w11 Chk.w12 Chk.w13

theorem halfRow_sound (md : ℕ) (c b : Fin 14 → ℕ) (M : Fin 14 → ℤ) (m : Fin 14 → ℝ)
    (hM : ∀ i, Lin v (2 ^ 40) (M i) (m i)) :
    Quad v e (2 ^ 92)
      (Chk.halfRow md (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
        (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) (M 7) (M 8) (M 9) (M 10) (M 11) (M 12) (M 13))
      (25 * (K0 m + ∑ t, pairMass (mass v) e md (fun i => (Chk.phi (c i) : ℝ))
          (fun i => (Chk.phi (b i) : ℝ)) m t) -
        2 * (∑ i, m i) ^ 2) := by
  have a (i j : Fin 14) : Lin v (2 ^ 41) (M i + M j) (m i + m j) :=
    ((hM i).add (hM j)).mono (by norm_num)
  have q (i j k : Fin 14) : Lin v (3 * 2 ^ 40) (M i + (M j + M k)) (m i + (m j + m k)) :=
    ((hM i).add (a j k)).mono (by norm_num)
  have q' : Lin v (2 ^ 42) (M 9 + (M 10 + (M 11 + M 12))) (m 9 + (m 10 + (m 11 + m 12))) :=
    ((hM 9).add (q 10 11 12)).mono (by norm_num)
  have hK := ((hM 0).mul (e := e) (q 4 6 9)).add <| ((hM 1).mul (q 5 7 10)).add <|
    ((hM 2).mul (q 3 8 11)).add <| ((hM 3).mul (a 6 9)).add <| ((hM 4).mul (a 7 10)).add <|
    ((hM 5).mul (a 8 11)).add <| ((hM 6).mul (q 10 11 12)).add <|
    ((hM 7).mul (q 9 11 12)).add <| ((hM 8).mul (q 9 10 12)).add <| (hM 13).mul q'
  have p (t : Fin 6) (i j : Fin 14) := pair_sound (e := e) md t (c i) (c j) (b i) (b j)
    (Lin.pw i) (Lin.pw j) (hM i) (hM j)
  have hP := (p 0 0 1).add <| (p 1 1 2).add <| (p 2 2 0).add <| (p 3 3 4).add <|
    (p 4 4 5).add (p 5 5 3)
  have hs := sum14_sound hM
  have h := (((hK.add hP).smul 25).sub ((hs.mul hs).smul 2)).mono (C := 2 ^ 92) (by norm_num)
  refine (congrArg (Quad v e (2 ^ 92) _) ?_).mp h
  simp only [K0, known, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_six, pairMass]
  simp only [show unk 0 = (0, 1) from rfl, show unk 1 = (1, 2) from rfl,
    show unk 2 = (2, 0) from rfl, show unk 3 = (3, 4) from rfl, show unk 4 = (4, 5) from rfl,
    show unk 5 = (5, 3) from rfl]
  push_cast
  ring

/-- The new row of a certified affine half is nonnegative. -/
theorem rule_sound (h : P2 (mass v) e) {T n : ℕ} (hT : TabT v T n) (S md tau : ℕ) (hS : S < 2 ^ 33)
    (c b : Fin 14 → ℕ) (hc : ∀ i, Chk.clsOK T S (pw i) (c i) = true)
    (hb : ∀ i, Chk.lowOK T (pw i) (Chk.cls T (pw i) (c i)) (b i) = true)
    (hs : Chk.sumOK T S tau (Chk.sum14 (Chk.cls T (pw 0) (c 0)) (Chk.cls T (pw 1) (c 1))
      (Chk.cls T (pw 2) (c 2)) (Chk.cls T (pw 3) (c 3)) (Chk.cls T (pw 4) (c 4))
      (Chk.cls T (pw 5) (c 5)) (Chk.cls T (pw 6) (c 6)) (Chk.cls T (pw 7) (c 7))
      (Chk.cls T (pw 8) (c 8)) (Chk.cls T (pw 9) (c 9)) (Chk.cls T (pw 10) (c 10))
      (Chk.cls T (pw 11) (c 11)) (Chk.cls T (pw 12) (c 12)) (Chk.cls T (pw 13) (c 13))) = true) :
    ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92)
      (Chk.halfRow md (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
        (Chk.cls T (pw 0) (c 0)) (Chk.cls T (pw 1) (c 1)) (Chk.cls T (pw 2) (c 2)) (Chk.cls T (pw 3) (c 3))
        (Chk.cls T (pw 4) (c 4)) (Chk.cls T (pw 5) (c 5)) (Chk.cls T (pw 6) (c 6))
        (Chk.cls T (pw 7) (c 7)) (Chk.cls T (pw 8) (c 8)) (Chk.cls T (pw 9) (c 9))
        (Chk.cls T (pw 10) (c 10)) (Chk.cls T (pw 11) (c 11)) (Chk.cls T (pw 12) (c 12))
        (Chk.cls T (pw 13) (c 13))) x := by
  have hw := h.w0
  have hv : ∀ i, 0 ≤ v i := fun i => by
    fin_cases i
    exacts [hw 0, hw 1, hw 2, hw 3, hw 4, hw 6, hw 7, hw 8, hw 9, hw 10, hw 11, hw 12, hw 13]
  choose hφ m hL hm0 hm using fun i => cls_sound hv hT (Lin.pw i) (hw i) (hc i)
  refine ⟨_, ?_, halfRow_sound md c b _ m hL⟩
  refine half_real h md (S := S) (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_le.mpr (hφ i))
    hm0 hm (fun i => Nat.cast_nonneg _)
    (fun i => low_sound hv hT (Lin.pw i) (hL i) (hm0 i) (hb i)) ?_
  have hx := ge0_sound hv hT (((sum14_sound hL).smul 2).sub (Lin.tot.smul (S : ℤ))) ?_ hs
  · rw [h.w1] at hx
    push_cast at hx
    linarith
  · have : (S : ℤ) < 2 ^ 33 := by exact_mod_cast hS
    rw [Nat.abs_cast]
    norm_num
    linarith

end

end Erdos128.Vega
