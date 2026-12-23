/-!
# The certificate checker

A linear form in the thirteen class masses `v 0, …, v 12` and a quadratic form in these masses and
in the six undecided edge masses are packed into one integer: the coefficient of `v i` is the digit
number `rul i` in base `X = 2 ^ 96`, the coefficient of `v i * v j` is the digit `rul i + rul j`, and
the coefficient of `e t` is the digit `epos t`.  As `rul` is a Golomb ruler, a product of two packed
linear forms is the packed product.

The checker keeps two tables.  Entry `k` of the table `T` (`n` entries of `107` digits) is the packed
form `2048 * (v 0 + ⋯ + v 12) - F` of a linear form `F` which is nonnegative at the current node.
Entry `k` of the table `R` (`m` entries of `213` digits) is `2 ^ 42 * (sum of all monomials) - Q` for
a quadratic form `Q` which is nonnegative at the current node.

This file has only definitions; they use the operations on `Nat` which the kernel evaluates fast.
The soundness of the checker is proved in `Erdos128.Vega.Sound`.
-/

namespace Erdos128.Vega

/-- Certificates.  `split c l r`: the form with code `c` is nonnegative (`l`) or nonpositive (`r`).
`rule …`: adds the quadratic form given by an affine half.  `rot …`: adds the rotation inequality.
`leaf g r q`: a nonnegative combination of products, quadratic forms and squares is negative. -/
inductive Tr where
  | leaf (g r q : Nat)
  | split (c : Nat) (l r : Tr)
  | rule (hd c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 b0 b1 b2 b3 b4 b5 tau : Nat) (t : Tr)
  | rot (l K c : Nat) (t : Tr)

namespace Chk

/-! ### Constants -/

/-- `∑ p < 213, X ^ p` -/
def allR : Nat := Nat.div (Nat.sub (Nat.pow 2 20448) 1) (Nat.sub (Nat.pow 2 96) 1)
/-- the sign bits of all digits -/
def hi : Nat := Nat.mul allR (Nat.pow 2 95)
/-- the lowest `46` bits of all digits -/
def low : Nat := Nat.mul allR (Nat.sub (Nat.pow 2 46) 1)
def mskT : Nat := Nat.sub (Nat.pow 2 10272) 1
def mskR : Nat := Nat.sub (Nat.pow 2 20448) 1

/-- Spreads thirteen fields of `w` bits to the digits `rul i`. -/
def expand (w c : Nat) : Nat :=
  let f := fun i r => Nat.shiftLeft (Nat.mod (Nat.shiftRight c (Nat.mul w i)) (Nat.pow 2 w)) r
  Nat.add (f 0 0) (Nat.add (f 1 192) (Nat.add (f 2 480) (Nat.add (f 3 2400) (Nat.add (f 4 3552)
    (Nat.add (f 5 4128) (Nat.add (f 6 5664) (Nat.add (f 7 6720) (Nat.add (f 8 8160)
    (Nat.add (f 9 8544) (Nat.add (f 10 9408) (Nat.add (f 11 9504) (f 12 10176))))))))))))

/-- the packed form `v 0 + ⋯ + v 12` -/
def one : Nat := expand 1 8191

/-! ### The class masses -/

/-- the packed class masses -/
def w0 : Int := Int.ofNat 1
def w1 : Int := Int.ofNat (Nat.pow 2 192)
def w2 : Int := Int.ofNat (Nat.pow 2 480)
def w3 : Int := Int.ofNat (Nat.pow 2 2400)
def w4 : Int := Int.ofNat (Nat.pow 2 3552)
def w5 : Int := Int.subNatNat (Nat.add 1 (Nat.add (Nat.pow 2 192) (Nat.pow 2 480)))
  (Nat.add (Nat.pow 2 2400) (Nat.pow 2 3552))
def w6 : Int := Int.ofNat (Nat.pow 2 4128)
def w7 : Int := Int.ofNat (Nat.pow 2 5664)
def w8 : Int := Int.ofNat (Nat.pow 2 6720)
def w9 : Int := Int.ofNat (Nat.pow 2 8160)
def w10 : Int := Int.ofNat (Nat.pow 2 8544)
def w11 : Int := Int.ofNat (Nat.pow 2 9408)
def w12 : Int := Int.ofNat (Nat.pow 2 9504)
def w13 : Int := Int.ofNat (Nat.pow 2 10176)
/-- the packed total mass -/
def tot : Int := Int.add (Int.ofNat one) w5
/-- the square of the total mass -/
def sq : Int := Int.mul tot tot

/-! ### Signs of the digits -/

noncomputable def nonneg (N : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Nat.beq (Nat.land n hi) 0) (fun _ => false) N

/-! ### Tables -/

noncomputable def entry (T k : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 10272 k)) mskT
noncomputable def entryR (R k : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul 20448 k)) mskR
/-- the `k`-th linear form -/
noncomputable def form (T k : Nat) : Int := Int.subNatNat (Nat.mul 2048 one) (entry T k)
/-- the `k`-th quadratic form -/
noncomputable def formR (R k : Nat) : Int := Int.subNatNat (Nat.mul (Nat.pow 2 42) allR) (entryR R k)
def push (T n E : Nat) : Nat := Nat.add T (Nat.shiftLeft E (Nat.mul 10272 n))
/-- appends the quadratic form `N / 2 ^ 50`, rounded up -/
def pushR (R m : Nat) (N : Int) : Nat :=
  Nat.add R (Nat.shiftLeft (Nat.land (Nat.shiftRight (Int.toNat (Int.sub
    (Int.ofNat (Nat.mul (Nat.pow 2 92) allR)) N)) 50) low) (Nat.mul 20448 m))

/-! ### Nonnegative combinations -/

/-- `∑ y * form T j` for the `n` items `(j, y)` of `c`, which have `8` and `w` bits -/
noncomputable def comb (T w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Int)
    (fun _ P Y => Int.subNatNat (Nat.mul Y (Nat.mul 2048 one)) P)
    (fun _ ih c P Y => ih (Nat.shiftRight c (Nat.add 8 w))
      (Nat.add P (Nat.mul (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)) (entry T (Nat.mod c 256))))
      (Nat.add Y (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)))) n c 0 0

/-- `∑ form T i * comb T w …` for `n` groups `i` (`8` bits), number of items (`6` bits), items -/
noncomputable def groups (T w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int → Int) (fun _ a => a)
    (fun _ ih c a => ih (Nat.shiftRight c (Nat.add 14 (Nat.mul (Nat.add 8 w) (Nat.mod (Nat.shiftRight c 8) 64))))
      (Int.add a (Int.mul (form T (Nat.mod c 256))
        (comb T w (Nat.mod (Nat.shiftRight c 8) 64) (Nat.shiftRight c 14))))) n c (Int.ofNat 0)

/-- `∑ y * formR R k` for the `n` items `(k, y)` of `c`, which have `8` and `w` bits -/
noncomputable def rows (R w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Int)
    (fun _ P Y => Int.subNatNat (Nat.mul Y (Nat.mul (Nat.pow 2 42) allR)) P)
    (fun _ ih c P Y => ih (Nat.shiftRight c (Nat.add 8 w))
      (Nat.add P (Nat.mul (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)) (entryR R (Nat.mod c 256))))
      (Nat.add Y (Nat.mod (Nat.shiftRight c 8) (Nat.pow 2 w)))) n c 0 0

/-- `∑ y * q ^ 2` for `n` items `y` (`w` bits), `q` (`13` fields of `11` bits with offset `1024`) -/
noncomputable def squares (w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int → Int) (fun _ a => a)
    (fun _ ih c a => ih (Nat.shiftRight c (Nat.add 143 w))
      (Int.add a (Int.mul (Int.ofNat (Nat.mod c (Nat.pow 2 w)))
        ((fun q => Int.mul q q) (Int.subNatNat (expand 11 (Nat.shiftRight c w)) (Nat.mul 1024 one))))))
    n c (Int.ofNat 0)

/-- the header of a list of items: number of items and width of the multipliers (`6` bits each) -/
def num (c : Nat) : Nat := Nat.mod c 64
def wid (c : Nat) : Nat := Nat.mod (Nat.shiftRight c 6) 64

noncomputable def leafOK (T R g r q : Nat) : Bool :=
  and (and (Nat.ble (wid g) 43) (and (Nat.ble (wid r) 43) (Nat.ble (wid q) 43)))
    (nonneg (Int.neg (Int.add sq (Int.add (groups T (wid g) (num g) (Nat.shiftRight g 12))
      (Int.add (rows R (wid r) (num r) (Nat.shiftRight r 12))
        (squares (wid q) (num q) (Nat.shiftRight q 12)))))))

/-! ### Affine halves -/

/-- `D * N` is at least a nonnegative combination of the forms in `T`; the code `c` has the fields `D`
(`24` bits), width (`6` bits), number of items (`5` bits), items -/
noncomputable def ge0 (T : Nat) (N : Int) (c : Nat) : Bool :=
  and (Nat.ble 1 (Nat.mod c (Nat.pow 2 24)))
    (nonneg (Int.sub (Int.mul (Int.ofNat (Nat.mod c (Nat.pow 2 24))) N)
      (comb T (Nat.mod (Nat.shiftRight c 24) 64) (Nat.mod (Nat.shiftRight c 30) 32)
        (Nat.shiftRight c 35))))

def phi (c : Nat) : Nat := Nat.mod c (Nat.pow 2 33)
def cnt (c : Nat) : Nat := Nat.mod (Nat.shiftRight c 33) 32

/-- The mass `M` taken from a class with packed mass `W`, times `S`. -/
noncomputable def cls (T : Nat) (W : Int) (c : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.mul (Int.ofNat (phi c)) W)
    (fun _ _ => comb T 36 (cnt c) (Nat.shiftRight c 38)) (cnt c)

/-- all digits of `N` have absolute value at most `2 ^ 40` -/
noncomputable def tight (N : Int) : Bool :=
  and (nonneg (Int.add (Int.ofNat (Nat.mul (Nat.pow 2 40) one)) N))
    (nonneg (Int.sub (Int.ofNat (Nat.mul (Nat.pow 2 40) one)) N))

/-- `0 ≤ M ≤ phi * W` and `phi ≤ S` -/
noncomputable def clsOK (T S : Nat) (W : Int) (c : Nat) : Bool :=
  and (Nat.ble (phi c) S)
    (Nat.rec (motive := fun _ => Bool) true
      (fun _ _ => and (tight (cls T W c))
        (ge0 T (Int.sub (Int.mul (Int.ofNat (phi c)) W) (cls T W c))
          (Nat.shiftRight c (Nat.add 38 (Nat.mul 44 (cnt c)))))) (cnt c))

/-- `a * W ≤ M` for the first field `a` of `b` -/
noncomputable def lowOK (T : Nat) (W M : Int) (b : Nat) : Bool :=
  or (Nat.beq (phi b) 0)
    (ge0 T (Int.sub M (Int.mul (Int.ofNat (phi b)) W)) (Nat.shiftRight b 33))

/-- the packed edge mass of the pair `t`: `phi * phi' * e t`, or
`M * M' + a * a' * (e t - W * W')`, where `a * W ≤ M` and `a' * W' ≤ M'` -/
noncomputable def pair (md t pos c c' b b' : Nat) (W W' M M' : Int) : Int :=
  Bool.rec (motive := fun _ => Int) (Int.ofNat (Nat.shiftLeft (Nat.mul (phi c) (phi c')) pos))
    (Int.add (Int.mul M M') (Int.mul (Int.ofNat (Nat.mul (phi b) (phi b')))
      (Int.sub (Int.ofNat (Nat.pow 2 pos)) (Int.mul W W'))))
    (Nat.beq (Nat.mod (Nat.shiftRight md t) 2) 1)

/-- the edge mass between the classes for the known pairs -/
def kn (M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 : Int) : Int :=
  Int.add (Int.mul M0 (Int.add M4 (Int.add M6 M9)))
  (Int.add (Int.mul M1 (Int.add M5 (Int.add M7 M10)))
  (Int.add (Int.mul M2 (Int.add M3 (Int.add M8 M11)))
  (Int.add (Int.mul M3 (Int.add M6 M9))
  (Int.add (Int.mul M4 (Int.add M7 M10))
  (Int.add (Int.mul M5 (Int.add M8 M11))
  (Int.add (Int.mul M6 (Int.add M10 (Int.add M11 M12)))
  (Int.add (Int.mul M7 (Int.add M9 (Int.add M11 M12)))
  (Int.add (Int.mul M8 (Int.add M9 (Int.add M10 M12)))
    (Int.mul M13 (Int.add M9 (Int.add M10 (Int.add M11 M12))))))))))))

def sum14 (M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 : Int) : Int :=
  Int.add M0 (Int.add M1 (Int.add M2 (Int.add M3 (Int.add M4 (Int.add M5 (Int.add M6 (Int.add M7
    (Int.add M8 (Int.add M9 (Int.add M10 (Int.add M11 (Int.add M12 M13))))))))))))

/-- `25 * (edge mass) - 2 * (mass) ^ 2`, times `S ^ 2` -/
noncomputable def halfRow (md c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5 : Nat)
    (M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 : Int) : Int :=
  Int.sub (Int.mul (Int.ofNat 25)
    (Int.add (kn M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13)
      (Int.add (pair md 0 96 c0 c1 b0 b1 w0 w1 M0 M1)
      (Int.add (pair md 1 288 c1 c2 b1 b2 w1 w2 M1 M2)
      (Int.add (pair md 2 576 c2 c0 b2 b0 w2 w0 M2 M0)
      (Int.add (pair md 3 768 c3 c4 b3 b4 w3 w4 M3 M4)
      (Int.add (pair md 4 864 c4 c5 b4 b5 w4 w5 M4 M5)
        (pair md 5 1056 c5 c3 b5 b3 w5 w3 M5 M3))))))))
    (Int.mul (Int.ofNat 2)
      ((fun s => Int.mul s s) (sum14 M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13)))

/-- the total of the masses is at least `S / 2` -/
noncomputable def sumOK (T S tau : Nat) (M : Int) : Bool :=
  ge0 T (Int.sub (Int.mul (Int.ofNat 2) M) (Int.mul (Int.ofNat S) tot)) tau

/-! ### Rotation -/

/-- the masses of `x` and of `y` -/
def xx : Int := Int.add w6 (Int.add w7 w8)
def yy : Int := Int.add w9 (Int.add w10 w11)
def cc : Int := Int.add w12 w13
def gg : Int := Int.add (Int.mul w12 xx) (Int.mul w13 yy)
def pq : Int := Int.mul w12 w13
def dd : Int := Int.add (Int.add (Int.mul w6 w7) (Int.add (Int.mul w7 w8) (Int.mul w8 w6)))
  (Int.add (Int.mul w9 w10) (Int.add (Int.mul w10 w11) (Int.mul w11 w9)))
/-- the sum of the six undecided edge masses -/
def ee : Int := Int.ofNat (Nat.add (Nat.pow 2 96) (Nat.add (Nat.pow 2 288) (Nat.add (Nat.pow 2 576)
  (Nat.add (Nat.pow 2 768) (Nat.add (Nat.pow 2 864) (Nat.pow 2 1056))))))
def k0 : Int := Int.add (kn w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13) ee

/-- the condition `gg + pq ≤ 2 (l / 1000) (1 / 5 - l / 1000)`, times `10 ^ 6` -/
def rotCond (l : Nat) : Int :=
  Int.sub (Int.mul (Int.ofNat (Nat.mul (Nat.mul 2 l) (Nat.sub 200 l))) sq)
    (Int.mul (Int.ofNat 1000000) (Int.add gg pq))

noncomputable def rotOK (T l K c : Nat) : Bool :=
  and (and (and (Nat.ble 100 l) (Nat.ble l 199)) (Nat.ble (wid c) 43))
    (and (and (Nat.ble 1 K) (Nat.ble K (Nat.pow 2 32)))
      (nonneg (Int.sub (Int.mul (Int.ofNat K) (rotCond l))
        (groups T (wid c) (num c) (Nat.shiftRight c 12)))))

/-- the rotation inequality, times `10 * l * 16 * 2 ^ 50` -/
def rotRow (l : Nat) : Int :=
  Int.mul (Int.ofNat (Nat.pow 2 54)) (Int.sub
    (Int.add (Int.mul (Int.ofNat (Nat.mul 10 l)) k0)
    (Int.add (Int.mul (Int.ofNat (Nat.mul 5 l)) (Int.add (Int.mul cc cc) dd))
    (Int.add (Int.mul (Int.ofNat 5000) gg)
      (Int.mul (Int.ofNat (Nat.sub 10000 (Nat.mul 10 l))) pq))))
    (Int.add (Int.mul (Int.ofNat (Nat.mul 2 l)) sq)
      (Int.mul (Int.ofNat (Nat.mul 3 l)) (Int.mul cc tot))))

/-! ### The checker -/

/-- `T`: table of linear forms, `n`: its length, `R`: table of quadratic forms, `m`: its length -/
noncomputable def chk (t : Tr) : Nat → Nat → Nat → Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun g r q T _ R _ => leafOK T R g r q)
    (fun c _ _ ihl ihr T n R m =>
      and (ihl (push T n (expand 12 c)) (Nat.succ n) R m)
        (ihr (push T n (Nat.sub (Nat.mul 4096 one) (expand 12 c))) (Nat.succ n) R m))
    (fun hd c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 b0 b1 b2 b3 b4 b5 tau _ ih T n R m =>
      (fun S M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 =>
        and (and (clsOK T S w0 c0) (and (clsOK T S w1 c1) (and (clsOK T S w2 c2)
          (and (clsOK T S w3 c3) (and (clsOK T S w4 c4) (and (clsOK T S w5 c5)
          (and (clsOK T S w6 c6) (and (clsOK T S w7 c7) (and (clsOK T S w8 c8)
          (and (clsOK T S w9 c9) (and (clsOK T S w10 c10) (and (clsOK T S w11 c11)
          (and (clsOK T S w12 c12) (and (clsOK T S w13 c13)
          (and (and (lowOK T w0 M0 b0) (and (lowOK T w1 M1 b1) (and (lowOK T w2 M2 b2)
            (and (lowOK T w3 M3 b3) (and (lowOK T w4 M4 b4) (lowOK T w5 M5 b5))))))
            (sumOK T S tau (sum14 M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13)))))))))))))))))
          (ih T n (pushR R m (halfRow (Nat.shiftRight hd 33) c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5
            M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13)) (Nat.succ m)))
        (phi hd) (cls T w0 c0) (cls T w1 c1) (cls T w2 c2) (cls T w3 c3) (cls T w4 c4)
        (cls T w5 c5) (cls T w6 c6) (cls T w7 c7) (cls T w8 c8) (cls T w9 c9) (cls T w10 c10)
        (cls T w11 c11) (cls T w12 c12) (cls T w13 c13))
    (fun l K c _ ih T n R m =>
      and (rotOK T l K c) (ih T n (pushR R m (rotRow l)) (Nat.succ m))) t

/-! ### The tables at the root -/

/-- codes (`13` fields of `12` bits, offset `2048`, sign changed) of the forms which are nonnegative
everywhere: class masses, total mass, independent sets, normalisation -/
def base : List Nat := 
  [0x800800800800800800800800800800800800700, 0x800800800800800800800800800800800700800,
   0x800800800800800800800800800800700800800, 0x800800800800800800800800800700800800800,
   0x800800800800800800800800700800800800800, 0x800800800800800800800800900900700700700,
   0x800800800800800800800700800800800800800, 0x800800800800800800700800800800800800800,
   0x800800800800800700800800800800800800800, 0x800800800800700800800800800800800800800,
   0x800800800700800800800800800800800800800, 0x800800700800800800800800800800800800800,
   0x800700800800800800800800800800800800800, 0x700800800800800800800800800800800800800,
   0x700700700700700700700700800800600600600, 0x7807807807808c07807808c0940800700840700,
   0x7807807807808c07807808c0940800840700700, 0x7807807807808c07807808c06c06c0980840840,
   0x7807807808c07807808c0780800940700700840, 0x7807807808c07807808c07806c06c0840840980,
   0x7807807808c07807808c07806c06c0980840840, 0x7807808c07807808c0780780800940700700840,
   0x7807808c07807808c0780780800940700840700, 0x7807808c07807808c0780780940800700840700,
   0x7808c07807808c0780780780940800840700700, 0x7808c07808c07807807807806c06c0840840980,
   0x7808c07808c08c07807807806c06c0980840840, 0x7808c08c0780780780780780800940700840700,
   0x7808c08c07808c0780780780940800700840700, 0x7808c08c08c0780780780780800940700700840,
   0x7808c08c08c08c0780780780800800700700700, 0x8c07807807807807807808c0940800840700700,
   0x8c07807807807807808c07806c06c0840840980, 0x8c07807807807807808c08c06c06c0980840840,
   0x8c07807807807808c0780780800940700840700, 0x8c07807807807808c07808c0940800700840700,
   0x8c07807807807808c08c0780800940700700840, 0x8c07807807807808c08c08c0800800700700700,
   0x800800800900700800900700800800800800800, 0x800800900700800900700800800800800800800,
   0x900700800800800800800800800800800800800]

/-- appends the forms with the given codes -/
noncomputable def pushes (cs : List Nat) (T n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun T _ => T)
    (fun c _ ih T n => ih (push T n (expand 12 c)) (Nat.succ n)) cs T n

/-- the quadratic forms which are nonnegative everywhere, times `2 ^ 50` -/
def baseRows : List Int :=
  let e := fun t => Int.ofNat (Nat.pow 2 t)
  let u := fun a b t => Int.sub (Int.mul a b) (e t)
  let t := fun p a b c => Int.sub (Int.mul p p) (Int.mul (Int.ofNat 4) (Int.add (e a) (Int.add (e b) (e c))))
  let d := fun a s p q => Int.sub (Int.mul a (Int.sub (Int.mul (Int.ofNat 2) tot) (Int.mul (Int.ofNat 5) s)))
    (Int.mul (Int.ofNat 5) (Int.add (e p) (e q)))
  let a := Int.add w0 (Int.add w1 w2)
  let b := Int.add w3 (Int.add w4 w5)
  let z := fun k N => Int.mul (Int.ofNat (Nat.pow 2 k)) N
  [z 66 (u w0 w1 96), z 66 (u w1 w2 288), z 66 (u w2 w0 576),
   z 66 (u w3 w4 768), z 66 (u w4 w5 864), z 66 (u w5 w3 1056),
   z 64 (t a 96 288 576), z 64 (t b 768 864 1056),
   z 64 (d w0 (Int.add w4 (Int.add w6 w9)) 96 576), z 64 (d w1 (Int.add w5 (Int.add w7 w10)) 96 288),
   z 64 (d w2 (Int.add w3 (Int.add w8 w11)) 288 576), z 64 (d w3 (Int.add w2 (Int.add w6 w9)) 768 1056),
   z 64 (d w4 (Int.add w0 (Int.add w7 w10)) 768 864), z 64 (d w5 (Int.add w1 (Int.add w8 w11)) 864 1056),
   z 58 (Int.sub (Int.mul (Int.ofNat 99) sq) (Int.mul (Int.ofNat 500) k0)),
   z 59 (Int.sub (Int.add (Int.mul (Int.ofNat 20) k0) (Int.add (Int.mul (Int.ofNat 10) (Int.add (Int.mul cc cc) dd))
      (Int.add (Int.mul (Int.ofNat 165) gg) (Int.mul (Int.ofNat 180) pq))))
      (Int.add (Int.mul (Int.ofNat 4) sq) (Int.mul (Int.ofNat 6) (Int.mul cc tot))))]

noncomputable def pushesR (rs : List Int) (R m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun R _ => R)
    (fun r _ ih R m => ih (pushR R m r) (Nat.succ m)) rs R m

/-- the certificate `t` excludes the points at which the forms with codes `path` are nonnegative -/
noncomputable def run (path : List Nat) (t : Tr) : Bool :=
  chk t (pushes path (pushes base 0 0) 41) (Nat.add 41 (List.length path)) (pushesR baseRows 0 0) 16

end Chk
end Erdos128.Vega
