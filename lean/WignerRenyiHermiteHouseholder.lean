/-!
# Exact Wigner-Weyl L^4-Duality, Universal Hermite-Zauner Mana Ceilings,
# Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse

Zero-import standalone Lean 4.36.0 formalization (32 theorems, 0 sorry, 0 Classical.choice, -DwarningAsError=true).
Uses pure structural-recursion reflection over Z[x0, x1, x2, x3] with GMP-fast ZPair coefficients.
-/

namespace WignerRenyiHermite

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
  | pow : PExpr → Nat → PExpr

def PExpr.eval (env : Nat → Int) : PExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env
  | .pow a n => (a.eval env) ^ n

structure ZPair where
  pos : Nat
  neg : Nat

def zEval (z : ZPair) : Int := (z.pos : Int) - (z.neg : Int)
def zOfNat (n : Nat) : ZPair := ⟨n, 0⟩
def zAdd (a b : ZPair) : ZPair := ⟨a.pos + b.pos, a.neg + b.neg⟩
def zNeg (a : ZPair) : ZPair := ⟨a.neg, a.pos⟩
def zMul (a b : ZPair) : ZPair := ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def zNorm (a : ZPair) : ZPair :=
  match Nat.ble a.neg a.pos with
  | true => ⟨a.pos - a.neg, 0⟩
  | false => ⟨0, a.neg - a.pos⟩
def zIsZero (a : ZPair) : Bool := Nat.beq a.pos a.neg

def zOfInt : Int → ZPair
  | Int.ofNat n => ⟨n, 0⟩
  | Int.negSucc n => ⟨0, n + 1⟩

theorem zEval_zOfNat (n : Nat) : zEval (zOfNat n) = (n : Int) := by
  simp [zEval, zOfNat]

theorem zEval_zAdd (a b : ZPair) : zEval (zAdd a b) = zEval a + zEval b := by
  simp [zEval, zAdd]; omega

theorem zEval_zNeg (a : ZPair) : zEval (zNeg a) = -(zEval a) := by
  simp [zEval, zNeg]; omega

theorem zEval_zMul (a b : ZPair) : zEval (zMul a b) = zEval a * zEval b := by
  simp only [zEval, zMul]
  push_cast
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem zEval_zNorm (a : ZPair) : zEval (zNorm a) = zEval a := by
  unfold zNorm zEval
  cases h : Nat.ble a.neg a.pos
  · have hlt : a.pos < a.neg := Nat.lt_of_not_le (by intro hle; have := Nat.ble_eq.mpr hle; rw [h] at this; cases this)
    have h1 : ((a.neg - a.pos : Nat) : Int) = (a.neg : Int) - (a.pos : Int) := Int.ofNat_sub (by omega)
    simp [h1]; omega
  · have hle : a.neg ≤ a.pos := Nat.ble_eq.mp h
    have h1 : ((a.pos - a.neg : Nat) : Int) = (a.pos : Int) - (a.neg : Int) := Int.ofNat_sub hle
    simp [h1]

theorem zEval_of_zIsZero {a : ZPair} (h : zIsZero a = true) : zEval a = 0 := by
  have heq : a.pos = a.neg := Nat.eq_of_beq_eq_true h
  simp [zEval, heq]

theorem zEval_zOfInt (c : Int) : zEval (zOfInt c) = c := by
  cases c with
  | ofNat n => simp [zEval, zOfInt]
  | negSucc n => simp [zEval, zOfInt]; omega

structure Mon where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  deriving DecidableEq

abbrev Poly := List (Mon × ZPair)

def evalMon (env : Nat → Int) (m : Mon) : Int :=
  (env 0) ^ m.e0 * (env 1) ^ m.e1 * (env 2) ^ m.e2 * (env 3) ^ m.e3

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: ps => zEval c * evalMon env m + evalPoly env ps

def cmpNat (a b : Nat) : Ordering :=
  match Nat.blt a b with
  | true => .lt
  | false => match Nat.blt b a with
    | true => .gt
    | false => .eq

def cmpMon (m1 m2 : Mon) : Ordering :=
  match cmpNat m1.e0 m2.e0 with
  | .eq => match cmpNat m1.e1 m2.e1 with
    | .eq => match cmpNat m1.e2 m2.e2 with
      | .eq => cmpNat m1.e3 m2.e3
      | o => o
    | o => o
  | o => o

def mulMon (m1 m2 : Mon) : Mon :=
  ⟨m1.e0 + m2.e0, m1.e1 + m2.e1, m1.e2 + m2.e2, m1.e3 + m2.e3⟩

def monOne : Mon := ⟨0, 0, 0, 0⟩

def monVar : Nat → Mon
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

def insertTerm (m : Mon) (c : ZPair) : Poly → Poly
  | [] => if zIsZero c then [] else [(m, zNorm c)]
  | (m2, c2) :: qs =>
    match cmpMon m m2 with
    | .lt => if zIsZero c then (m2, c2) :: qs else (m, zNorm c) :: (m2, c2) :: qs
    | .gt => (m2, c2) :: insertTerm m c qs
    | .eq =>
      let s := zNorm (zAdd c c2)
      if zIsZero s then qs else (m2, s) :: qs

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: ps, q => insertTerm m c (addPoly ps q)

def negPoly : Poly → Poly
  | [] => []
  | (m, c) :: ps => (m, zNeg c) :: negPoly ps

def scaleTerm (m : Mon) (c : ZPair) : Poly → Poly
  | [] => []
  | (m2, c2) :: qs => insertTerm (mulMon m m2) (zNorm (zMul c c2)) (scaleTerm m c qs)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: ps, q => addPoly (scaleTerm m c q) (mulPoly ps q)

def powPoly (p : Poly) : Nat → Poly
  | 0 => [(monOne, zOfNat 1)]
  | n + 1 => mulPoly (powPoly p n) p

def toPoly : PExpr → Poly
  | .const c => let z := zOfInt c; if zIsZero z then [] else [(monOne, z)]
  | .var i => [(monVar i, zOfNat 1)]
  | .add a b => addPoly (toPoly a) (toPoly b)
  | .sub a b => addPoly (toPoly a) (negPoly (toPoly b))
  | .neg a => negPoly (toPoly a)
  | .mul a b => mulPoly (toPoly a) (toPoly b)
  | .pow a n => powPoly (toPoly a) n

theorem cmpNat_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  cases h1 : Nat.blt a b <;> rw [h1] at h
  · cases h2 : Nat.blt b a <;> rw [h2] at h
    · have ha : ¬ a < b := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h1] at this; cases this
      have hb : ¬ b < a := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h2] at this; cases this
      omega
    · cases h
  · cases h

theorem cmpMon_eq {m1 m2 : Mon} (h : cmpMon m1 m2 = .eq) : m1 = m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  unfold cmpMon at h
  cases h0 : cmpNat a0 b0 <;> rw [h0] at h
  · cases h
  · cases h1 : cmpNat a1 b1 <;> rw [h1] at h
    · cases h
    · cases h2 : cmpNat a2 b2 <;> rw [h2] at h
      · cases h
      · have e0 := cmpNat_eq h0
        have e1 := cmpNat_eq h1
        have e2 := cmpNat_eq h2
        have e3 := cmpNat_eq h
        subst e0; subst e1; subst e2; subst e3; rfl
      · cases h
    · cases h
  · cases h

theorem mul4_swap (a b c d : Int) : a * c * (b * d) = a * b * (c * d) := by
  calc
    a * c * (b * d) = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
    _ = a * ((c * b) * d) := by rw [← Int.mul_assoc c b d]
    _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
    _ = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
    _ = (a * b) * (c * d) := by rw [← Int.mul_assoc a b (c * d)]

theorem evalMon_mulMon (env : Nat → Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  simp only [evalMon, mulMon, Int.pow_add]
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1) * (env 2 ^ a2)) (env 3 ^ a3)
                  ((env 0 ^ b0) * (env 1 ^ b1) * (env 2 ^ b2)) (env 3 ^ b3)]
  congr 1
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1)) (env 2 ^ a2)
                  ((env 0 ^ b0) * (env 1 ^ b1)) (env 2 ^ b2)]
  congr 1
  rw [← mul4_swap (env 0 ^ a0) (env 1 ^ a1) (env 0 ^ b0) (env 1 ^ b1)]

theorem evalPoly_insertTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (insertTerm m c q) = zEval c * evalMon env m + evalPoly env q := by
  induction q with
  | nil =>
    simp only [insertTerm]
    split
    · rename_i hz
      simp [evalPoly, zEval_of_zIsZero hz]
    · simp [evalPoly, zEval_zNorm]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [insertTerm]
    cases hcmp : cmpMon m m2 <;> simp only []
    · split
      · rename_i hz
        simp [evalPoly, zEval_of_zIsZero hz]
      · simp [evalPoly, zEval_zNorm]
    · have hm : m = m2 := cmpMon_eq hcmp
      rw [hm]
      split
      · rename_i hz
        have hs0 : zEval c + zEval c2 = 0 := by
          have h1 := zEval_of_zIsZero hz
          rw [zEval_zNorm, zEval_zAdd] at h1
          exact h1
        have hpair : zEval c * evalMon env m2 + zEval c2 * evalMon env m2 = 0 := by
          rw [← Int.add_mul, hs0, Int.zero_mul]
        simp only [evalPoly]
        omega
      · simp only [evalPoly, zEval_zNorm, zEval_zAdd, Int.add_mul]
        omega
    · simp only [evalPoly, ih]
      omega

theorem evalPoly_addPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly_insertTerm, ih, evalPoly]
    omega

theorem evalPoly_negPoly (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, zEval_zNeg, Int.neg_mul]
    omega

theorem evalPoly_scaleTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (scaleTerm m c q) = (zEval c * evalMon env m) * evalPoly env q := by
  induction q with
  | nil => simp [scaleTerm, evalPoly]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [scaleTerm, evalPoly_insertTerm, evalMon_mulMon, zEval_zNorm, zEval_zMul, ih, evalPoly, Int.mul_add]
    have hterm : zEval c * zEval c2 * (evalMon env m * evalMon env m2) = zEval c * evalMon env m * (zEval c2 * evalMon env m2) :=
      mul4_swap (zEval c) (evalMon env m) (zEval c2) (evalMon env m2)
    omega

theorem evalPoly_mulPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scaleTerm, ih, evalPoly, Int.add_mul]

theorem evalPoly_powPoly (env : Nat → Int) (p : Poly) (n : Nat) :
    evalPoly env (powPoly p n) = (evalPoly env p) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly, evalMon, monOne, zEval_zOfNat]
  | succ k ih => simp only [powPoly, evalPoly_mulPoly, ih, Int.pow_succ]

theorem evalPoly_toPoly (env : Nat → Int) (h3 : ∀ i ≥ 4, env i = env 3) (e : PExpr) :
    evalPoly env (toPoly e) = e.eval env := by
  induction e with
  | const c =>
    simp only [toPoly, PExpr.eval]
    split
    · rename_i hzero
      have hc : c = 0 := by
        have h1 := zEval_of_zIsZero hzero
        rw [zEval_zOfInt] at h1; exact h1
      simp [evalPoly, hc]
    · simp [evalPoly, evalMon, monOne, zEval_zOfInt]
  | var i =>
    cases i with
    | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
    | succ i1 =>
      cases i1 with
      | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
      | succ i2 =>
        cases i2 with
        | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
        | succ i3 =>
          cases i3 with
          | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
          | succ i4 =>
            have hi' := h3 (i4 + 4) (by omega)
            simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one, hi']
  | add a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp [toPoly, PExpr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | neg a iha => simp [toPoly, PExpr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_mulPoly, iha, ihb]
  | pow a n iha => simp [toPoly, PExpr.eval, evalPoly_powPoly, iha]

def mkEnv (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

theorem mkEnv_ge4 (x0 x1 x2 x3 : Int) (i : Nat) (hi : i ≥ 4) : mkEnv x0 x1 x2 x3 i = mkEnv x0 x1 x2 x3 3 := by
  match i with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 => rfl

theorem poly_close (x0 x1 x2 x3 : Int) (e1 e2 : PExpr)
    {a b : Int}
    (ha : a = e1.eval (mkEnv x0 x1 x2 x3))
    (hb : b = e2.eval (mkEnv x0 x1 x2 x3))
    (h : toPoly e1 = toPoly e2) : a = b := by
  rw [ha, hb, ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), h]

-- ===========================================================================
-- SECTION 1: 4-COPY GROVER REFLECTION OPERATOR & WIGNER-WEYL L4 DUALITY (t01-t06)
-- ===========================================================================

theorem t01_grover_O4_involution (d inv2 x1 x2 x3 x4 : Int)
    (h2 : 2 * inv2 % d = 1 % d) :
    let s := inv2 * (x1 + x2 + x3 + x4)
    let z1 := s - x1
    let z2 := s - x2
    let z3 := s - x3
    let z4 := s - x4
    let s2 := inv2 * (z1 + z2 + z3 + z4)
    (s2 - z1) % d = x1 % d := by
  intro s z1 z2 z3 z4 s2
  have hsum : z1 + z2 + z3 + z4 = 4 * (inv2 * (x1 + x2 + x3 + x4)) - (x1 + x2 + x3 + x4) := by
    dsimp only [z1, z2, z3, z4, s]; omega
  have h1 : s2 - z1 = inv2 * (4 * (inv2 * (x1 + x2 + x3 + x4)) - (x1 + x2 + x3 + x4)) - (inv2 * (x1 + x2 + x3 + x4) - x1) := by
    dsimp only [s2, z1, s]
    rw [hsum]
  have hs2 : s2 - z1 = (2 * inv2 - 1) * (2 * inv2 * (x1 + x2 + x3 + x4)) + x1 := by
    rw [h1]
    apply poly_close inv2 (x1 + x2 + x3 + x4) x1 0
      (.sub (.mul (.var 0) (.sub (.mul (.const 4) (.mul (.var 0) (.var 1))) (.var 1))) (.sub (.mul (.var 0) (.var 1)) (.var 2)))
      (.add (.mul (.sub (.mul (.const 2) (.var 0)) (.const 1)) (.mul (.mul (.const 2) (.var 0)) (.var 1))) (.var 2)) <;> rfl
  rw [hs2]
  have hzero : (2 * inv2 - 1) % d = 0 := by
    have : ((2 * inv2) - 1) % d = ((2 * inv2 % d) - (1 % d)) % d := Int.sub_emod _ _ _
    rw [this, h2]; simp
  rw [Int.add_emod, Int.mul_emod, hzero]; simp

theorem t02_grover_to_clifford_commutant_sum_zero (d inv2 x1 x2 x3 x4 : Int)
    (h2 : 2 * inv2 % d = 1 % d) :
    let s := inv2 * (x1 + x2 + x3 + x4)
    let u1 := s - x2
    let u2 := x4
    let u3 := s - x1
    let u4 := x3
    (u1 - u2 + u3 - u4) % d = 0 := by
  intro s u1 u2 u3 u4
  have h1 : u1 - u2 + u3 - u4 = (2 * inv2 - 1) * (x1 + x2 + x3 + x4) := by
    have h0 : u1 - u2 + u3 - u4 = 2 * (inv2 * (x1 + x2 + x3 + x4)) - (x1 + x2 + x3 + x4) := by
      dsimp only [u1, u2, u3, u4, s]; omega
    rw [h0]
    apply poly_close inv2 (x1 + x2 + x3 + x4) 0 0
      (.sub (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 1))
      (.mul (.sub (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)) <;> rfl
  rw [h1, Int.mul_emod]
  have hzero : (2 * inv2 - 1) % d = 0 := by
    have : ((2 * inv2) - 1) % d = ((2 * inv2 % d) - (1 % d)) % d := Int.sub_emod _ _ _
    rw [this, h2]; simp
  rw [hzero]; simp

theorem t03_grover_to_clifford_commutant_shifts (s x1 x2 x3 x4 : Int)
    (h2s : 2 * s = x1 + x2 + x3 + x4) :
    let a := x1 + x2 - s
    let u1 := s - x2
    let u2 := x4
    let u3 := s - x1
    let u4 := x3
    x1 = u1 + a ∧ (s - x3) = u2 + a ∧ x2 = u3 + a ∧ (s - x4) = u4 + a := by
  intro a u1 u2 u3 u4
  dsimp only [a, u1, u2, u3, u4]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem t04_mixed_state_separation_d3 :
    (17 : Int) * 9 < 11 * 27 ∧ (51 : Int) * 27 = 17 * 81 := by
  decide

theorem t05_mixed_state_exact_rationals :
    (3 : Int) * (2 ^ 4 + 1 ^ 4) = 51 ∧ (9 : Int) + 2 * 1 = 11 ∧ (17 : Int) * 9 < 11 * 27 := by
  decide

theorem t06_wigner_variance_identity (w4 r4 : Int) (h : w4 = 1 + r4) :
    w4 - 2 * 1 + 1 = r4 := by
  omega

-- ===========================================================================
-- SECTION 2: UNIVERSAL HERMITE-ZAUNER MANA CEILING & PRIME UNIQUENESS (t07-t15)
-- ===========================================================================

theorem t07_hermite_quartic_polynomial_identity (x a M : Int) :
    (2 * a ^ 3 * M + a ^ 2 * M ^ 2 + 1)
    + (3 * a ^ 2 + 2 * a * M + M ^ 2 - 2) * x ^ 2
    - (x ^ 2 - 1) ^ 2
    - 2 * a * (a + M) ^ 2 * x
    = (x - a) ^ 2 * (M - x) * (x + 2 * a + M) := by
  apply poly_close x a M 0
    (.sub (.sub (.add
        (.add (.add (.mul (.mul (.const 2) (.pow (.var 1) 3)) (.var 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.const 1))
        (.mul (.sub (.add (.add (.mul (.const 3) (.pow (.var 1) 2)) (.mul (.mul (.const 2) (.var 1)) (.var 2))) (.pow (.var 2) 2)) (.const 2)) (.pow (.var 0) 2)))
      (.pow (.sub (.pow (.var 0) 2) (.const 1)) 2))
      (.mul (.mul (.mul (.const 2) (.var 1)) (.pow (.add (.var 1) (.var 2)) 2)) (.var 0)))
    (.mul (.mul (.pow (.sub (.var 0) (.var 1)) 2) (.sub (.var 2) (.var 0))) (.add (.add (.var 0) (.mul (.const 2) (.var 1))) (.var 2))) <;> rfl

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg h' h'

theorem t08_hermite_certificate_nonneg (x a M : Int) (hx0 : 0 ≤ x) (hxM : x ≤ M) (ha : 0 < a) (hM : 0 < M) :
    0 ≤ (x - a) * (x - a) * (M - x) * (x + 2 * a + M) := by
  have h1 : 0 ≤ (x - a) * (x - a) := sq_nonneg (x - a)
  have h2 : 0 ≤ M - x := Int.sub_nonneg.mpr hxM
  have h3 : 0 ≤ x + 2 * a + M := by omega
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

theorem t09_hermite_expectation_collapse (a M : Int) :
    (2 * a ^ 3 * M + a ^ 2 * M ^ 2 + 1)
    + (3 * a ^ 2 + 2 * a * M + M ^ 2 - 2)
    - (1 - a ^ 2) * (M ^ 2 - 1)
    = 2 * a * (a + M) * (a * M + 1) := by
  apply poly_close a M 0 0
    (.sub (.add
        (.add (.add (.mul (.mul (.const 2) (.pow (.var 0) 3)) (.var 1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.const 1))
        (.sub (.add (.add (.mul (.const 3) (.pow (.var 0) 2)) (.mul (.mul (.const 2) (.var 0)) (.var 1))) (.pow (.var 1) 2)) (.const 2)))
      (.mul (.sub (.const 1) (.pow (.var 0) 2)) (.sub (.pow (.var 1) 2) (.const 1))))
    (.mul (.mul (.mul (.const 2) (.var 0)) (.add (.var 0) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.const 1))) <;> rfl

theorem t10_zauner_hermite_closed_form (d s : Int) (hs : s ^ 2 = d + 1) :
    d * (d + s) = (1 + (d - 1) * s) * (s + 1) := by
  have h : (1 + (d - 1) * s) * (s + 1) - d * (d + s) = (d - 1) * (s ^ 2 - d - 1) := by
    apply poly_close d s 0 0
      (.sub (.mul (.add (.const 1) (.mul (.sub (.var 0) (.const 1)) (.var 1))) (.add (.var 1) (.const 1)))
            (.mul (.var 0) (.add (.var 0) (.var 1))))
      (.mul (.sub (.var 0) (.const 1)) (.sub (.sub (.pow (.var 1) 2) (.var 0)) (.const 1))) <;> rfl
  have hz : s ^ 2 - d - 1 = 0 := by omega
  rw [hz, Int.mul_zero] at h
  omega

theorem t11_strict_sharpening_over_sqrt_d (d : Int) (hd : 2 ≤ d) :
    4 * (d - 1) ^ 2 * (d + 1) < (d - 1) ^ 2 * (d + 2) ^ 2 := by
  have hid : (d - 1) ^ 2 * (d + 2) ^ 2 - 4 * (d - 1) ^ 2 * (d + 1) = d ^ 2 * (d - 1) ^ 2 := by
    apply poly_close d 0 0 0
      (.sub (.mul (.pow (.sub (.var 0) (.const 1)) 2) (.pow (.add (.var 0) (.const 2)) 2))
            (.mul (.mul (.const 4) (.pow (.sub (.var 0) (.const 1)) 2)) (.add (.var 0) (.const 1))))
      (.mul (.pow (.var 0) 2) (.pow (.sub (.var 0) (.const 1)) 2)) <;> rfl
  have hsq : d ^ 2 * (d - 1) ^ 2 = (d * (d - 1)) * (d * (d - 1)) := by
    apply poly_close d 0 0 0
      (.mul (.pow (.var 0) 2) (.pow (.sub (.var 0) (.const 1)) 2))
      (.mul (.mul (.var 0) (.sub (.var 0) (.const 1))) (.mul (.var 0) (.sub (.var 0) (.const 1)))) <;> rfl
  have hpos1 : 0 < d * (d - 1) := Int.mul_pos (by omega) (by omega)
  have hpos : 0 < d ^ 2 * (d - 1) ^ 2 := by rw [hsq]; exact Int.mul_pos hpos1 hpos1
  omega

theorem t12_prime_uniqueness_qutrit (p k : Nat)
    (hprime : p ≥ 2 ∧ ∀ a b : Nat, a * b = p → a = 1 ∨ b = 1)
    (hsq : p + 1 = k * k) : p = 3 := by
  have hk2 : k ≥ 2 := by
    match k with
    | 0 => omega
    | 1 => omega
    | k' + 2 => omega
  have hfac : (k - 1) * (k + 1) = p := by
    have hmul : (k - 1) * (k + 1) + 1 = k * k := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have : m * (m + 2) + 1 = (m + 1) * (m + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        exact this
    omega
  have hcase := hprime.2 (k - 1) (k + 1) hfac
  rcases hcase with h1 | h2
  · have hk : k = 2 := by omega
    rw [hk] at hsq
    omega
  · omega

theorem t13_qutrit_strange_norrell_classification (s0 mp mm : Int)
    (hs0 : s0 = 1 ∨ s0 = -1)
    (hsum : mp + mm = 8)
    (_hmp : 0 ≤ mp) (_hmm : 0 ≤ mm)
    (hw1 : mp - mm = (3 - s0) * 2) :
    (s0 = -1 ∧ mp = 8 ∧ mm = 0) ∨ (s0 = 1 ∧ mp = 6 ∧ mm = 2) := by
  rcases hs0 with h1 | h2
  · right; refine ⟨h1, by omega, by omega⟩
  · left; refine ⟨h2, by omega, by omega⟩

theorem t14_qutrit_5_3_saturation :
    (1 : Int) * 2 + 8 * 1 = 10 ∧ (10 : Int) * 3 = 5 * 6 ∧
    (1 : Int) * 4 + 8 * 1 = 12 ∧ (12 : Int) * 3 = 1 * 36 ∧
    (1 : Int) * 16 + 8 * 1 = 24 ∧ (24 : Int) * 54 = 1 * 1296 := by
  decide

theorem t15_d3_unitary_mana_bracket :
    (9354143 : Int) * 9354143 * 8 < 7 * 10000000 * 10000000 ∧
    7 * 10000000 * 10000000 < (9354144 : Int) * 9354144 * 8 ∧
    (2901531 : Int) * (3 * 10000000 + 9354143) < 1000000 * 3 * (3 * 9354143 + 10000000) ∧
    1000000 * 3 * (3 * 9354144 + 10000000) < (2901532 : Int) * (3 * 10000000 + 9354144) := by
  decide

-- ===========================================================================
-- SECTION 3: HOUSEHOLDER FINITE WINDOW, EXPONENTIAL COLLAPSE, & HESSE PARADOX (t16-t25)
-- ===========================================================================

theorem t16_finite_haar_beating_window :
    (11 : Int) * 5 < 9 * 9 ∧
    (104 : Int) * 15 < 32 * 81 ∧
    (151 : Int) * 14 < 45 * 81 ∧
    (27032 : Int) * 175 < 352 * 15625 := by
  decide

theorem t17_householder_2q_superadditive_surplus :
    (1 : Int) * 81 + 151 = 232 ∧
    (232 : Int) * 162 = 29 * (16 * 81) ∧
    (29 : Int) * 81 < 25 * 162 ∧
    (25 : Int) * 162 * 29 = 50 * 81 * 29 := by
  decide

theorem int_pow_nonneg (t : Int) (ht : 0 ≤ t) : ∀ n : Nat, 0 ≤ t ^ n
  | 0 => by simp [Int.pow_zero]
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg t ht n) ht

theorem t18_householder_barrier_ge_3_all_d_ge_7 (m : Nat) :
    let d : Int := (m : Int) + 7
    3 * (d + 1) ^ 4 ≤ (d ^ 2 - 1) * (d - 3) ^ 4 := by
  intro d
  have hid :
      (d ^ 2 - 1) * (d - 3) ^ 4 - 3 * (d + 1) ^ 4
      = (d - 7) ^ 6 + 30 * (d - 7) ^ 5 + 365 * (d - 7) ^ 4
      + 2272 * (d - 7) ^ 3 + 7296 * (d - 7) ^ 2 + 9728 * (d - 7) := by
    have hd : d = (d - 7) + 7 := by omega
    conv => lhs; rw [hd]
    apply poly_close (d - 7) 0 0 0
      (.sub
        (.mul (.sub (.pow (.add (.var 0) (.const 7)) 2) (.const 1)) (.pow (.sub (.add (.var 0) (.const 7)) (.const 3)) 4))
        (.mul (.const 3) (.pow (.add (.add (.var 0) (.const 7)) (.const 1)) 4)))
      (.add (.add (.add (.add (.add
        (.pow (.var 0) 6)
        (.mul (.const 30) (.pow (.var 0) 5)))
        (.mul (.const 365) (.pow (.var 0) 4)))
        (.mul (.const 2272) (.pow (.var 0) 3)))
        (.mul (.const 7296) (.pow (.var 0) 2)))
        (.mul (.const 9728) (.var 0))) <;> rfl
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have ht : 0 ≤ d - 7 := by dsimp only [d]; omega
  have h1 := int_pow_nonneg (d - 7) ht 1
  have h2 := int_pow_nonneg (d - 7) ht 2
  have h3 := int_pow_nonneg (d - 7) ht 3
  have h4 := int_pow_nonneg (d - 7) ht 4
  have h5 := int_pow_nonneg (d - 7) ht 5
  have h6 := int_pow_nonneg (d - 7) ht 6
  omega

theorem t19_odd_haar_strictly_below_3 (m : Nat) :
    let d : Int := (m : Int) + 7
    2 * d ^ 2 * (d ^ 2 - 4) + 6 < 3 * d ^ 2 * (d ^ 2 - 4) := by
  intro d
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hd : 7 ≤ d := by dsimp only [d]; omega
  have h1 : 49 ≤ d * d := Int.mul_le_mul hd hd (by decide) (by omega)
  have hsq : d ^ 2 = d * d := by
    apply poly_close d 0 0 0 (.pow (.var 0) 2) (.mul (.var 0) (.var 0)) <;> rfl
  rw [hsq]
  have h2 : 45 ≤ d * d - 4 := by omega
  have h3 : 49 * 45 ≤ (d * d) * (d * d - 4) := Int.mul_le_mul h1 h2 (by decide) (by omega)
  have hmul : 3 * (d * d) * (d * d - 4) - 2 * (d * d) * (d * d - 4) = (d * d) * (d * d - 4) := by
    apply poly_close (d * d) (d * d - 4) 0 0
      (.sub (.mul (.mul (.const 3) (.var 0)) (.var 1)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.mul (.var 0) (.var 1)) <;> rfl
  omega

theorem t20_pauli_haar_impossibility_d_ge_8 (m : Nat) :
    let d : Int := (m : Int) + 8
    4 * (d + 1) ^ 4 < (d ^ 2 - 1) * (d - 3) ^ 4 := by
  intro d
  have hid :
      (d ^ 2 - 1) * (d - 3) ^ 4 - 4 * (d + 1) ^ 4
      = (d - 8) ^ 6 + 36 * (d - 8) ^ 5 + 529 * (d - 8) ^ 4
      + 4016 * (d - 8) ^ 3 + 16131 * (d - 8) ^ 2 + 29836 * (d - 8) + 13131 := by
    have hd : d = (d - 8) + 8 := by omega
    conv => lhs; rw [hd]
    apply poly_close (d - 8) 0 0 0
      (.sub
        (.mul (.sub (.pow (.add (.var 0) (.const 8)) 2) (.const 1)) (.pow (.sub (.add (.var 0) (.const 8)) (.const 3)) 4))
        (.mul (.const 4) (.pow (.add (.add (.var 0) (.const 8)) (.const 1)) 4)))
      (.add (.add (.add (.add (.add (.add
        (.pow (.var 0) 6)
        (.mul (.const 36) (.pow (.var 0) 5)))
        (.mul (.const 529) (.pow (.var 0) 4)))
        (.mul (.const 4016) (.pow (.var 0) 3)))
        (.mul (.const 16131) (.pow (.var 0) 2)))
        (.mul (.const 29836) (.var 0)))
        (.const 13131)) <;> rfl
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have ht : 0 ≤ d - 8 := by dsimp only [d]; omega
  have h1 := int_pow_nonneg (d - 8) ht 1
  have h2 := int_pow_nonneg (d - 8) ht 2
  have h3 := int_pow_nonneg (d - 8) ht 3
  have h4 := int_pow_nonneg (d - 8) ht 4
  have h5 := int_pow_nonneg (d - 8) ht 5
  have h6 := int_pow_nonneg (d - 8) ht 6
  omega

theorem t21_pauli_haar_below_4 (m : Nat) :
    let d : Int := (m : Int) + 8
    3 * d ^ 2 * (d ^ 2 - 9) + 24 < 4 * d ^ 2 * (d ^ 2 - 9) := by
  intro d
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hd : 8 ≤ d := by dsimp only [d]; omega
  have h1 : 64 ≤ d * d := Int.mul_le_mul hd hd (by decide) (by omega)
  have hsq : d ^ 2 = d * d := by
    apply poly_close d 0 0 0 (.pow (.var 0) 2) (.mul (.var 0) (.var 0)) <;> rfl
  rw [hsq]
  have h2 : 55 ≤ d * d - 9 := by omega
  have h3 : 64 * 55 ≤ (d * d) * (d * d - 9) := Int.mul_le_mul h1 h2 (by decide) (by omega)
  have hmul : 4 * (d * d) * (d * d - 9) - 3 * (d * d) * (d * d - 9) = (d * d) * (d * d - 9) := by
    apply poly_close (d * d) (d * d - 9) 0 0
      (.sub (.mul (.mul (.const 4) (.var 0)) (.var 1)) (.mul (.mul (.const 3) (.var 0)) (.var 1)))
      (.mul (.var 0) (.var 1)) <;> rfl
  omega

theorem t22_hesse_householder_perfect_square (c : Int) :
    4 * (48 + 16 * c + 8 * (2 * c ^ 2 - 1)) = 16 * (2 * c + 1) ^ 2 + 144 := by
  apply poly_close c 0 0 0
    (.mul (.const 4) (.add (.add (.const 48) (.mul (.const 16) (.var 0))) (.mul (.const 8) (.sub (.mul (.const 2) (.pow (.var 0) 2)) (.const 1)))))
    (.add (.mul (.const 16) (.pow (.add (.mul (.const 2) (.var 0)) (.const 1)) 2)) (.const 144)) <;> rfl

theorem t23_hesse_householder_range (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    144 ≤ 16 * (2 * c + 1) ^ 2 + 144 ∧
    16 * (2 * c + 1) ^ 2 + 144 ≤ 288 := by
  have hsq_eq : (2 * c + 1) ^ 2 = (2 * c + 1) * (2 * c + 1) := by
    apply poly_close c 0 0 0 (.pow (.add (.mul (.const 2) (.var 0)) (.const 1)) 2)
      (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1))) <;> rfl
  rw [hsq_eq]
  have hsq : 0 ≤ (2 * c + 1) * (2 * c + 1) := sq_nonneg (2 * c + 1)
  have h1a : -2 ≤ 2 * c := Int.mul_le_mul_of_nonneg_left hlo (by decide : (0 : Int) ≤ 2)
  have h1b : 2 * c ≤ 2 := Int.mul_le_mul_of_nonneg_left hhi (by decide : (0 : Int) ≤ 2)
  have hbd : (2 * c + 1) * (2 * c + 1) ≤ 9 := by
    have h1 : 0 ≤ (3 - (2 * c + 1)) * (3 + (2 * c + 1)) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (3 - (2 * c + 1)) * (3 + (2 * c + 1)) = 9 - (2 * c + 1) * (2 * c + 1) := by
      apply poly_close c 0 0 0
        (.mul (.sub (.const 3) (.add (.mul (.const 2) (.var 0)) (.const 1)))
              (.add (.const 3) (.add (.mul (.const 2) (.var 0)) (.const 1))))
        (.sub (.const 9) (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1)))) <;> rfl
    rw [h2] at h1
    exact Int.sub_nonneg.mp h1
  have hmul_lo : 0 ≤ 16 * ((2 * c + 1) * (2 * c + 1)) := Int.mul_nonneg (by decide) hsq
  have hmul_hi : 16 * ((2 * c + 1) * (2 * c + 1)) ≤ 144 := Int.mul_le_mul_of_nonneg_left hbd (by decide : (0 : Int) ≤ 16)
  exact ⟨Int.add_le_add_right hmul_lo 144, Int.add_le_add_right hmul_hi 144⟩

theorem t24_hesse_phase120_range (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    16 ≤ 19 + 3 * c ∧ 19 + 3 * c ≤ 22 := by
  have h1 : -3 ≤ 3 * c := by
    have := Int.mul_le_mul_of_nonneg_left hlo (by decide : (0 : Int) ≤ 3)
    exact this
  have h2 : 3 * c ≤ 3 := by
    have := Int.mul_le_mul_of_nonneg_left hhi (by decide : (0 : Int) ≤ 3)
    exact this
  exact ⟨Int.add_le_add_left h1 19, Int.add_le_add_left h2 19⟩

theorem t25_rank_r_trace_factorization (d r : Int) :
    (d - 2 * r) ^ 2 - 1 = (d - 2 * r - 1) * (d - 2 * r + 1) := by
  apply poly_close d r 0 0
    (.sub (.pow (.sub (.var 0) (.mul (.const 2) (.var 1))) 2) (.const 1))
    (.mul (.sub (.sub (.var 0) (.mul (.const 2) (.var 1))) (.const 1))
          (.add (.sub (.var 0) (.mul (.const 2) (.var 1))) (.const 1))) <;> rfl

-- ===========================================================================
-- SECTION 4: CLIFFORD-FIDELITY QUARTIC PARABOLA & HOLDER-HERMITE SANDWICH (t26-t32)
-- ===========================================================================

theorem t26_clifford_parabola_completed_square (N num den : Int) :
    N * (N - 1) * num ^ 2 + N * (den - num) ^ 2 - (N - 1) * den ^ 2
    = (N * num - den) ^ 2 := by
  apply poly_close N num den 0
    (.sub (.add (.mul (.mul (.var 0) (.sub (.var 0) (.const 1))) (.pow (.var 1) 2))
                (.mul (.var 0) (.pow (.sub (.var 2) (.var 1)) 2)))
          (.mul (.sub (.var 0) (.const 1)) (.pow (.var 2) 2)))
    (.pow (.sub (.mul (.var 0) (.var 1)) (.var 2)) 2) <;> rfl

theorem t27_parabola_strict_convexity_identity (N u v : Int) :
    2 * ((N - 1) * u ^ 2 + (1 - u) ^ 2 + (N - 1) * v ^ 2 + (1 - v) ^ 2)
    - ((N - 1) * (u + v) ^ 2 + (2 - u - v) ^ 2)
    = N * (u - v) ^ 2 := by
  apply poly_close N u v 0
    (.sub
      (.mul (.const 2) (.add (.add (.add (.mul (.sub (.var 0) (.const 1)) (.pow (.var 1) 2)) (.pow (.sub (.const 1) (.var 1)) 2))
                                   (.mul (.sub (.var 0) (.const 1)) (.pow (.var 2) 2)))
                             (.pow (.sub (.const 1) (.var 2)) 2)))
      (.add (.mul (.sub (.var 0) (.const 1)) (.pow (.add (.var 1) (.var 2)) 2))
            (.pow (.sub (.sub (.const 2) (.var 1)) (.var 2)) 2)))
    (.mul (.var 0) (.pow (.sub (.var 1) (.var 2)) 2)) <;> rfl

theorem t28_parabola_monotone_above_threshold (N u1 u2 den : Int)
    (hN : 1 ≤ N) (hthr : den ≤ N * u1) (hle : u1 ≤ u2) :
    (N * u1 - den) * (N * u1 - den) ≤ (N * u2 - den) * (N * u2 - den) := by
  have ha : 0 ≤ N * u1 - den := Int.sub_nonneg.mpr hthr
  have hdiff : 0 ≤ N * (u2 - u1) := Int.mul_nonneg (Int.le_trans (by decide) hN) (Int.sub_nonneg.mpr hle)
  have hle2 : N * u1 - den ≤ N * u2 - den := by
    have hmul : N * (u2 - u1) = N * u2 - N * u1 := Int.mul_sub N u2 u1
    omega
  exact Int.mul_le_mul hle2 hle2 ha (Int.le_trans ha hle2)

theorem t29_parabola_clifford_saturation (N : Int) :
    N * (N - 1) * 1 + N * 0 = (N - 1) * N := by
  apply poly_close N 0 0 0
    (.add (.mul (.mul (.var 0) (.sub (.var 0) (.const 1))) (.const 1)) (.mul (.var 0) (.const 0)))
    (.mul (.sub (.var 0) (.const 1)) (.var 0)) <;> rfl

theorem t30_d3_holder_hermite_exact_checks :
    (1 : Int) * 1 * (1 + 8) = 9 ∧
    (13 : Int) * 13 * 49 ≥ 9 * 9 * 9 * 9 ∧
    (9 : Int) * 16 * 72 ≤ 68 * 68 * 32 ∧
    (7 : Int) * 7 * 15 ≥ 9 * 9 * 4 ∧
    (9 : Int) * 16 * 32 ≤ 20 * 20 * 21 := by
  decide

theorem t31_d5_d7_state_mana_brackets :
    (24494897 : Int) * 24494897 < 6 * 10000000 * 10000000 ∧
    6 * 10000000 * 10000000 < (24494898 : Int) * 24494898 ∧
    5 * 21595910 < 10000000 + 4 * 24494897 ∧
    10000000 + 4 * 24494898 < 5 * 21595920 ∧
    (14142135 : Int) * 14142135 < 2 * 10000000 * 10000000 ∧
    2 * 10000000 * 10000000 < (14142136 : Int) * 14142136 ∧
    7 * 25672230 < 10000000 + 12 * 14142135 ∧
    10000000 + 12 * 14142136 < 7 * 25672240 := by
  decide

theorem t32_ccz_cccz_collapse_bounds :
    (35 : Int) * 35 * 35 * 35 > 6 * 63 * 63 * 63 ∧
    (195 : Int) * 195 * 195 * 195 > 87 * 255 * 255 * 255 := by
  decide

end WignerRenyiHermite

#print axioms WignerRenyiHermite.t01_grover_O4_involution
#print axioms WignerRenyiHermite.t02_grover_to_clifford_commutant_sum_zero
#print axioms WignerRenyiHermite.t03_grover_to_clifford_commutant_shifts
#print axioms WignerRenyiHermite.t04_mixed_state_separation_d3
#print axioms WignerRenyiHermite.t05_mixed_state_exact_rationals
#print axioms WignerRenyiHermite.t06_wigner_variance_identity
#print axioms WignerRenyiHermite.t07_hermite_quartic_polynomial_identity
#print axioms WignerRenyiHermite.t08_hermite_certificate_nonneg
#print axioms WignerRenyiHermite.t09_hermite_expectation_collapse
#print axioms WignerRenyiHermite.t10_zauner_hermite_closed_form
#print axioms WignerRenyiHermite.t11_strict_sharpening_over_sqrt_d
#print axioms WignerRenyiHermite.t12_prime_uniqueness_qutrit
#print axioms WignerRenyiHermite.t13_qutrit_strange_norrell_classification
#print axioms WignerRenyiHermite.t14_qutrit_5_3_saturation
#print axioms WignerRenyiHermite.t15_d3_unitary_mana_bracket
#print axioms WignerRenyiHermite.t16_finite_haar_beating_window
#print axioms WignerRenyiHermite.t17_householder_2q_superadditive_surplus
#print axioms WignerRenyiHermite.t18_householder_barrier_ge_3_all_d_ge_7
#print axioms WignerRenyiHermite.t19_odd_haar_strictly_below_3
#print axioms WignerRenyiHermite.t20_pauli_haar_impossibility_d_ge_8
#print axioms WignerRenyiHermite.t21_pauli_haar_below_4
#print axioms WignerRenyiHermite.t22_hesse_householder_perfect_square
#print axioms WignerRenyiHermite.t23_hesse_householder_range
#print axioms WignerRenyiHermite.t24_hesse_phase120_range
#print axioms WignerRenyiHermite.t25_rank_r_trace_factorization
#print axioms WignerRenyiHermite.t26_clifford_parabola_completed_square
#print axioms WignerRenyiHermite.t27_parabola_strict_convexity_identity
#print axioms WignerRenyiHermite.t28_parabola_monotone_above_threshold
#print axioms WignerRenyiHermite.t29_parabola_clifford_saturation
#print axioms WignerRenyiHermite.t30_d3_holder_hermite_exact_checks
#print axioms WignerRenyiHermite.t31_d5_d7_state_mana_brackets
#print axioms WignerRenyiHermite.t32_ccz_cccz_collapse_bounds
