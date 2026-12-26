/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 3 (`MultiRootLifts/QuasipolynomialLifting.lean`)
Breakthrough 2: The Multi-Root Quasipolynomial Cyclotomic Lifting Theorem & Borwein Ladder.

Zero Mathlib, zero floats, zero `sorry`, zero `admit`, zero `native_decide`.
-/

import MultiRootLifts.RatLog

namespace MultiRootLifts.QuasipolynomialLifting

open MultiRootLifts

/-! ### Part 1: Shift-Operator Algebra for Integer Polynomials -/

def applyPoly : IntPoly → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: cs, f, i => c * f i + applyPoly cs f (i + 1)

theorem applyPoly_congr (p : IntPoly) (f g : Nat → Int) (h : ∀ j, f j = g j) (i : Nat) :
    applyPoly p f i = applyPoly p g i := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyPoly, h i, ih (i + 1)]

theorem applyPoly_add (p q : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly (IntPoly.add p q) f i = applyPoly p f i + applyPoly q f i := by
  induction p generalizing q i with
  | nil => simp [IntPoly.add, applyPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [IntPoly.add, applyPoly]
    | cons b bs =>
      simp only [IntPoly.add, applyPoly, ih bs (i + 1), Int.add_mul]
      omega

theorem applyPoly_scale (k : Int) (p : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly (IntPoly.scale k p) f i = k * applyPoly p f i := by
  induction p generalizing i with
  | nil => simp [IntPoly.scale, applyPoly]
  | cons a as ih =>
    unfold IntPoly.scale at ih ⊢
    simp only [List.map_cons, applyPoly, ih (i + 1), Int.mul_add, Int.mul_assoc]

theorem applyPoly_seq_add (p : IntPoly) (f g : Nat → Int) (i : Nat) :
    applyPoly p (fun j => f j + g j) i = applyPoly p f i + applyPoly p g i := by
  induction p generalizing i with
  | nil => simp [applyPoly]
  | cons c cs ih =>
    simp only [applyPoly, Int.mul_add, ih (i + 1)]
    omega

theorem applyPoly_seq_sub (p : IntPoly) (f g : Nat → Int) (i : Nat) :
    applyPoly p (fun j => f j - g j) i = applyPoly p f i - applyPoly p g i := by
  induction p generalizing i with
  | nil => simp [applyPoly]
  | cons c cs ih =>
    simp only [applyPoly, Int.mul_sub, ih (i + 1)]
    omega

theorem applyPoly_seq_scale (k : Int) (p : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly p (fun j => k * f j) i = k * applyPoly p f i := by
  induction p generalizing i with
  | nil => simp [applyPoly]
  | cons c cs ih =>
    simp only [applyPoly, ih (i + 1), Int.mul_add, Int.mul_left_comm]

theorem applyPoly_shift (p : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly (0 :: p) f i = applyPoly p f (i + 1) := by
  simp [applyPoly]

theorem applyPoly_mul (p q : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly (IntPoly.mul p q) f i = applyPoly p (applyPoly q f) i := by
  induction p generalizing i with
  | nil => simp [IntPoly.mul, applyPoly]
  | cons a as ih =>
    simp only [IntPoly.mul, applyPoly_add, applyPoly_scale, applyPoly, Int.zero_mul, Int.zero_add]
    rw [ih (i + 1)]

theorem applyPoly_const (c : Int) (f : Nat → Int) (i : Nat) :
    applyPoly [c] f i = c * f i := by
  simp [applyPoly]

theorem applyPoly_dvd (p : IntPoly) (Q : Int) (f : Nat → Int)
    (hf : ∀ j, Q ∣ f j) (i : Nat) :
    Q ∣ applyPoly p f i := by
  induction p generalizing i with
  | nil => exact ⟨0, by simp [applyPoly]⟩
  | cons c cs ih =>
    simp only [applyPoly]
    rcases hf i with ⟨k1, hk1⟩
    rcases ih (i + 1) with ⟨k2, hk2⟩
    refine ⟨c * k1 + k2, ?_⟩
    rw [hk1, hk2, Int.mul_add, Int.mul_left_comm]

/-! ### Part 2: Open-Interval Annihilation Theorem (`open_interval_annihilation`) -/

def posWeight : IntPoly → Int
  | [] => 0
  | c :: cs => (if 0 < c then c else 0) + posWeight cs

def negWeight : IntPoly → Int
  | [] => 0
  | c :: cs => (if c < 0 then -c else 0) + negWeight cs

theorem posWeight_nonneg : ∀ p : IntPoly, 0 ≤ posWeight p
  | [] => by simp [posWeight]
  | c :: cs => by
    unfold posWeight
    have h := posWeight_nonneg cs
    split <;> omega

theorem negWeight_nonneg : ∀ p : IntPoly, 0 ≤ negWeight p
  | [] => by simp [negWeight]
  | c :: cs => by
    unfold negWeight
    have h := negWeight_nonneg cs
    split <;> omega

theorem sumCoeffs_eq_pos_sub_neg : ∀ p : IntPoly,
    IntPoly.sumCoeffs p = posWeight p - negWeight p
  | [] => rfl
  | c :: cs => by
    simp only [IntPoly.sumCoeffs, posWeight, negWeight, sumCoeffs_eq_pos_sub_neg cs]
    split <;> split <;> omega

theorem sumAbs_eq_pos_add_neg : ∀ p : IntPoly,
    (IntPoly.sumAbs p : Int) = posWeight p + negWeight p
  | [] => rfl
  | c :: cs => by
    simp only [IntPoly.sumAbs, posWeight, negWeight, Int.natCast_add, sumAbs_eq_pos_add_neg cs]
    by_cases h1 : 0 < c
    · have h2 : ¬ c < 0 := by omega
      simp only [h1, h2, ite_true, ite_false]
      have hna : (c.natAbs : Int) = c := by omega
      omega
    · by_cases h2 : c < 0
      · simp only [h1, h2, ite_true, ite_false]
        have hna : (c.natAbs : Int) = -c := by omega
        omega
      · have h0 : c = 0 := by omega
        subst h0
        simp

theorem weights_eq_halfL1 (p : IntPoly) (h0 : IntPoly.sumCoeffs p = 0) :
    posWeight p = (IntPoly.halfL1 p : Int) ∧ negWeight p = (IntPoly.halfL1 p : Int) := by
  have h1 := sumCoeffs_eq_pos_sub_neg p
  have h2 := sumAbs_eq_pos_add_neg p
  have hpn : posWeight p = negWeight p := by omega
  have hp0 : 0 ≤ posWeight p := posWeight_nonneg p
  unfold IntPoly.halfL1
  omega

private theorem applyPoly_bounds_aux (p : IntPoly) (x : Nat → Int) (M : Int) (_hM : 0 ≤ M) (r : Nat)
    (hx : ∀ j < p.length, 0 ≤ x (r + j) ∧ x (r + j) ≤ M) :
    -(negWeight p * M) ≤ applyPoly p x r ∧ applyPoly p x r ≤ posWeight p * M := by
  induction p generalizing r with
  | nil => simp [posWeight, negWeight, applyPoly]
  | cons c cs ih =>
    have h0 := hx 0 (by simp)
    simp only [Nat.add_zero] at h0
    have hrest := ih (r + 1) (fun j hj => by
      have h' := hx (j + 1) (by simp; omega)
      have heq : r + (j + 1) = r + 1 + j := by omega
      rw [heq] at h'
      exact h')
    simp only [applyPoly, posWeight, negWeight, Int.add_mul]
    by_cases hc : 0 < c
    · have hnc : ¬ c < 0 := by omega
      simp only [hc, hnc, ite_true, ite_false, Int.zero_mul, Int.zero_add]
      have hcx0 : 0 ≤ c * x r := Int.mul_nonneg (by omega) h0.1
      have hcxM : c * x r ≤ c * M := Int.mul_le_mul_of_nonneg_left h0.2 (by omega)
      omega
    · by_cases hnc : c < 0
      · simp only [hc, hnc, ite_true, ite_false, Int.zero_mul, Int.zero_add]
        have hnc0 : 0 ≤ -c := by omega
        have h1 : 0 ≤ (-c) * x r := Int.mul_nonneg hnc0 h0.1
        have h2 : (-c) * x r ≤ (-c) * M := Int.mul_le_mul_of_nonneg_left h0.2 hnc0
        have hneg : (-c) * x r = -(c * x r) := Int.neg_mul c (x r)
        omega
      · have hz : c = 0 := by omega
        subst hz
        simp only [Int.zero_mul, Int.zero_add, Int.lt_irrefl, ite_false]
        exact hrest

theorem open_interval_annihilation (p : IntPoly) (h0 : IntPoly.sumCoeffs p = 0)
    (hL : 0 < IntPoly.halfL1 p) (Q : Int) (hQ : 0 < Q) (x : Nat → Int) (r : Nat)
    (hx : ∀ j < p.length, 0 ≤ x (r + j) ∧ x (r + j) * (IntPoly.halfL1 p : Int) < Q)
    (hdvd : Q ∣ applyPoly p x r) :
    applyPoly p x r = 0 := by
  have hLpos : (0 : Int) < (IntPoly.halfL1 p : Int) := by omega
  have hW := weights_eq_halfL1 p h0
  have hscaled := applyPoly_bounds_aux p (fun j => x j * (IntPoly.halfL1 p : Int)) (Q - 1) (by omega) r (fun j hj => by
    have hxj := hx j hj
    exact ⟨Int.mul_nonneg hxj.1 (by omega), by omega⟩)
  have hcomm : applyPoly p (fun j => x j * (IntPoly.halfL1 p : Int)) r = (IntPoly.halfL1 p : Int) * applyPoly p x r := by
    have h1 : applyPoly p (fun j => x j * (IntPoly.halfL1 p : Int)) r =
        applyPoly p (fun j => (IntPoly.halfL1 p : Int) * x j) r :=
      applyPoly_congr p _ _ (fun j => Int.mul_comm (x j) _) r
    rw [h1, applyPoly_seq_scale]
  rw [hcomm, hW.1, hW.2] at hscaled
  have hle_hi : (IntPoly.halfL1 p : Int) * applyPoly p x r ≤ (IntPoly.halfL1 p : Int) * (Q - 1) := hscaled.2
  have hle_lo : (IntPoly.halfL1 p : Int) * (-(Q - 1)) ≤ (IntPoly.halfL1 p : Int) * applyPoly p x r := by
    have heq : (IntPoly.halfL1 p : Int) * (-(Q - 1)) = -((IntPoly.halfL1 p : Int) * (Q - 1)) :=
      Int.mul_neg (IntPoly.halfL1 p : Int) (Q - 1)
    omega
  have hhi : applyPoly p x r ≤ Q - 1 := by
    by_cases h : applyPoly p x r ≤ Q - 1
    · exact h
    · exfalso
      have hgt : Q - 1 < applyPoly p x r := by omega
      have := Int.mul_lt_mul_of_pos_left hgt hLpos
      omega
  have hlo : -(Q - 1) ≤ applyPoly p x r := by
    by_cases h : -(Q - 1) ≤ applyPoly p x r
    · exact h
    · exfalso
      have hlt : applyPoly p x r < -(Q - 1) := by omega
      have := Int.mul_lt_mul_of_pos_left hlt hLpos
      omega
  rcases hdvd with ⟨k, hk⟩
  rw [hk] at hhi hlo ⊢
  by_cases hk0 : k = 0
  · rw [hk0, Int.mul_zero]
  · exfalso
    by_cases hkp : 0 < k
    · have : Q * 1 ≤ Q * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : Q * k ≤ Q * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hqn : Q * (-1) = -Q := by rw [Int.mul_neg, Int.mul_one]
      omega

/-! ### Part 3: Universal All-`D`, All-`Φ` Bézout Quasipolynomial Integrality Theorem -/

def deltaPoly : IntPoly := [-1, 1]
def deltaPow (n : Nat) : IntPoly := IntPoly.pow deltaPoly n
def diffSeq (f : Nat → Int) : Nat → Int := fun i => f (i + 1) - f i

theorem applyPoly_deltaPoly (f : Nat → Int) (i : Nat) :
    applyPoly deltaPoly f i = diffSeq f i := by
  simp [deltaPoly, applyPoly, diffSeq]
  omega

theorem applyPoly_diffSeq_comm (p : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly p (diffSeq f) i = applyPoly p f (i + 1) - applyPoly p f i := by
  induction p generalizing i with
  | nil => simp [applyPoly]
  | cons c cs ih =>
    simp only [applyPoly, diffSeq, Int.mul_sub, ih (i + 1)]
    omega

def quotZm1 : IntPoly → IntPoly
  | [] => []
  | _ :: cs => IntPoly.add [IntPoly.sumCoeffs cs] (0 :: quotZm1 cs)

theorem applyPoly_quotZm1_diff (p : IntPoly) (f : Nat → Int) (i : Nat) :
    applyPoly p f i = IntPoly.sumCoeffs p * f i + applyPoly (quotZm1 p) (diffSeq f) i := by
  induction p generalizing i with
  | nil => simp [applyPoly, IntPoly.sumCoeffs, quotZm1]
  | cons c cs ih =>
    simp only [applyPoly, IntPoly.sumCoeffs, quotZm1, applyPoly_add, diffSeq]
    have hcs := ih (i + 1)
    rw [hcs, Int.add_mul, Int.mul_sub]
    omega

theorem universal_bezout_quasipoly_integrality (Φ : IntPoly) (Q : Int) :
    ∀ (n : Nat) (u : Nat → Int),
      (∀ i, applyPoly Φ u i = 0) →
      (∀ i, Q ∣ applyPoly (deltaPow n) u i) →
      ∀ i, Q ∣ (IntPoly.sumCoeffs Φ) ^ n * u i
  | 0, u, _, hdn, i => by
    have h0 := hdn i
    simp [deltaPow, IntPoly.pow, applyPoly] at h0
    simpa using h0
  | n + 1, u, hPhi, hdn, i => by
    let v : Nat → Int := diffSeq u
    have hvPhi : ∀ j, applyPoly Φ v j = 0 := by
      intro j
      rw [applyPoly_diffSeq_comm, hPhi (j + 1), hPhi j]
      omega
    have hvdn : ∀ j, Q ∣ applyPoly (deltaPow n) v j := by
      intro j
      have hstep : applyPoly (deltaPow (n + 1)) u j = applyPoly (deltaPow n) v j := by
        unfold deltaPow
        have h1 : applyPoly (IntPoly.pow deltaPoly (n + 1)) u j =
            applyPoly deltaPoly (applyPoly (IntPoly.pow deltaPoly n) u) j :=
          applyPoly_mul deltaPoly (IntPoly.pow deltaPoly n) u j
        rw [h1, applyPoly_deltaPoly]
        unfold diffSeq v
        exact (applyPoly_diffSeq_comm (IntPoly.pow deltaPoly n) u j).symm
      rw [← hstep]
      exact hdn j
    have ih := universal_bezout_quasipoly_integrality Φ Q n v hvPhi hvdn
    have hq := applyPoly_quotZm1_diff Φ u i
    rw [hPhi i] at hq
    have hmul_eq : (IntPoly.sumCoeffs Φ) ^ (n + 1) * u i =
        -applyPoly (quotZm1 Φ) (fun j => (IntPoly.sumCoeffs Φ) ^ n * diffSeq u j) i := by
      rw [applyPoly_seq_scale]
      have hp : (IntPoly.sumCoeffs Φ) ^ (n + 1) * u i =
          (IntPoly.sumCoeffs Φ) ^ n * (IntPoly.sumCoeffs Φ * u i) := by
        rw [Int.pow_succ, Int.mul_assoc]
      rw [hp]
      have hneg : IntPoly.sumCoeffs Φ * u i = -applyPoly (quotZm1 Φ) (diffSeq u) i := by omega
      rw [hneg, Int.mul_neg]
    rw [hmul_eq]
    have hdvd_pos := applyPoly_dvd (quotZm1 Φ) Q (fun j => (IntPoly.sumCoeffs Φ) ^ n * diffSeq u j) ih i
    rcases hdvd_pos with ⟨k, hk⟩
    exact ⟨-k, by rw [hk, Int.mul_neg]⟩

/-! ### Part 4: Non-Negative Real Square Dominance (`real_square_dominance`) -/

def sumPairSq : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * a + b * b + sumPairSq rest

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hnn : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    omega

theorem sumPairSq_nonneg : ∀ qs : List (Int × Int), 0 ≤ sumPairSq qs
  | [] => by simp [sumPairSq]
  | (a, b) :: rest => by
    unfold sumPairSq
    have h1 := sq_nonneg a
    have h2 := sq_nonneg b
    have h3 := sumPairSq_nonneg rest
    omega

theorem real_square_dominance (p : Int) (qs : List (Int × Int)) :
    0 ≤ p * p ∧ p * p ≤ p * p + sumPairSq qs :=
  ⟨sq_nonneg p, by have := sumPairSq_nonneg qs; omega⟩

/-! ### Part 5: Exact Cyclotomic Polynomials, `kMulti` & Certified Multi-Root Ladder -/

def cyclotomic : Nat → IntPoly
  | 2  => [1, 1]
  | 3  => [1, 1, 1]
  | 4  => [1, 0, 1]
  | 5  => [1, 1, 1, 1, 1]
  | 6  => [1, -1, 1]
  | 7  => [1, 1, 1, 1, 1, 1, 1]
  | 8  => [1, 0, 0, 0, 1]
  | 9  => [1, 0, 0, 1, 0, 0, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 12 => [1, 0, -1, 0, 1]
  | _  => [1]

def zPowMinusOne (q : Nat) : IntPoly :=
  if q == 0 then [] else (-1) :: (List.replicate (q - 1) 0 ++ [1])

theorem cyclotomic_factorizations_exact :
    IntPoly.mul [-1, 1] (cyclotomic 2) = zPowMinusOne 2 ∧
    IntPoly.mul [-1, 1] (cyclotomic 3) = zPowMinusOne 3 ∧
    IntPoly.mul (zPowMinusOne 2) (cyclotomic 4) = zPowMinusOne 4 ∧
    IntPoly.mul [-1, 1] (cyclotomic 5) = zPowMinusOne 5 ∧
    IntPoly.mul (IntPoly.mul (zPowMinusOne 3) (cyclotomic 2)) (cyclotomic 6) = zPowMinusOne 6 ∧
    IntPoly.mul [-1, 1] (cyclotomic 7) = zPowMinusOne 7 ∧
    IntPoly.mul (zPowMinusOne 4) (cyclotomic 8) = zPowMinusOne 8 ∧
    IntPoly.mul (zPowMinusOne 3) (cyclotomic 9) = zPowMinusOne 9 ∧
    IntPoly.mul (IntPoly.mul (zPowMinusOne 5) (cyclotomic 2)) (cyclotomic 10) = zPowMinusOne 10 ∧
    IntPoly.mul (IntPoly.mul (zPowMinusOne 6) (cyclotomic 4)) (cyclotomic 12) = zPowMinusOne 12 ∧
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 12].all (fun q => decide (0 < IntPoly.sumCoeffs (cyclotomic q))) = true := by
  decide +kernel

def mulDeltaGo (prev : Int) : IntPoly → IntPoly
  | [] => [prev]
  | a :: ps => (prev - a) :: mulDeltaGo a ps

def mulDelta (p : IntPoly) : IntPoly := mulDeltaGo 0 p

def mulPhi2Go (prev : Int) : IntPoly → IntPoly
  | [] => [prev]
  | a :: ps => (prev + a) :: mulPhi2Go a ps

def mulPhi3Go (p2 p1 : Int) : IntPoly → IntPoly
  | [] => if p2 == 0 && p1 == 0 then [] else if p1 == 0 then [p2] else [p2 + p1, p1]
  | a :: ps => (p2 + p1 + a) :: mulPhi3Go p1 a ps

def mulByCyc (q : Nat) (p : IntPoly) : IntPoly :=
  match q with
  | 2  => mulPhi2Go 0 p
  | 3  => mulPhi3Go 0 0 p
  | 4  => IntPoly.add p (0 :: 0 :: p)
  | 5  =>
    let s1 := 0 :: p; let s2 := 0 :: s1; let s3 := 0 :: s2; let s4 := 0 :: s3
    IntPoly.add p (IntPoly.add s1 (IntPoly.add s2 (IntPoly.add s3 s4)))
  | 6  => IntPoly.add p (IntPoly.sub (0 :: 0 :: p) (0 :: p))
  | 7  =>
    let s1 := 0 :: p; let s2 := 0 :: s1; let s3 := 0 :: s2; let s4 := 0 :: s3
    let s5 := 0 :: s4; let s6 := 0 :: s5
    IntPoly.add p (IntPoly.add s1 (IntPoly.add s2 (IntPoly.add s3 (IntPoly.add s4 (IntPoly.add s5 s6)))))
  | 8  => IntPoly.add p (0 :: 0 :: 0 :: 0 :: p)
  | 9  =>
    let s3 := 0 :: 0 :: 0 :: p; let s6 := 0 :: 0 :: 0 :: s3
    IntPoly.add p (IntPoly.add s3 s6)
  | 10 =>
    let s1 := 0 :: p; let s2 := 0 :: s1; let s3 := 0 :: s2; let s4 := 0 :: s3
    IntPoly.add p (IntPoly.sub (IntPoly.add s2 s4) (IntPoly.add s1 s3))
  | 12 =>
    let s2 := 0 :: 0 :: p; let s4 := 0 :: 0 :: s2
    IntPoly.add p (IntPoly.sub s4 s2)
  | _  => p

def iterOp (op : IntPoly → IntPoly) : Nat → IntPoly → IntPoly
  | 0, p => p
  | n + 1, p => iterOp op n (op p)

def multiRootPoly (D : Nat) (spec : List (Nat × Nat)) : IntPoly :=
  let base := iterOp mulDelta (D + 1) [1]
  spec.foldl (fun acc qa => iterOp (mulByCyc qa.1) qa.2 acc) base

theorem sparse_ops_match_mul :
    mulDelta [3, -5, 7] = IntPoly.mul [-1, 1] [3, -5, 7] ∧
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 12].all
      (fun q => decide (mulByCyc q [3, -5, 7] = IntPoly.mul (cyclotomic q) [3, -5, 7])) = true := by
  decide +kernel

def natLcm (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a / Nat.gcd a b) * b

def upsertMax (m : List (Nat × Nat)) (k v : Nat) : List (Nat × Nat) :=
  match m with
  | [] => [(k, v)]
  | (k0, v0) :: rest =>
    if k0 == k then (k0, max v0 v) :: rest
    else (k0, v0) :: upsertMax rest k v

def kMulti (D : Nat) (spec : List (Nat × Nat)) : Nat :=
  let L := spec.foldl (fun acc qa => natLcm acc qa.1) 1
  let U : List (Nat × Nat) :=
    spec.foldl (fun acc qa =>
      let q := qa.1
      let a := qa.2
      let step := L / q
      (List.range q).foldl (fun acc2 m =>
        if m > 0 && Nat.gcd m q == 1 then ((m * step) % L, a) :: acc2 else acc2
      ) acc
    ) []
  let V0 : List (Nat × Nat) := [(0, 2 * D)]
  let V1 := U.foldl (fun v ra =>
    let v' := upsertMax v 0 (2 * ra.2 - 2)
    upsertMax v' ra.1 (D + ra.2 - 1)
  ) V0
  let V2 := U.foldl (fun v ra1 =>
    U.foldl (fun v' ra2 =>
      upsertMax v' ((ra1.1 + ra2.1) % L) (ra1.2 + ra2.2 - 2)
    ) v
  ) V1
  V2.foldl (fun acc kv => acc + kv.2 + 1) 0

def polyDeg (p : IntPoly) : Nat := p.length - 1

def checkMilestone (entry : Nat × List (Nat × Nat) × Nat × Nat) : Bool :=
  let (D, spec, expK, expL) := entry
  let P := multiRootPoly D spec
  let K := kMulti D spec
  (IntPoly.sumCoeffs P == 0) &&
  (2 * expL == IntPoly.sumAbs P) &&
  (K == expK) &&
  (polyDeg P < K) &&
  spec.all (fun qa => decide (0 < IntPoly.sumCoeffs (cyclotomic qa.1)) && decide (0 < qa.2))

def milestonesD8 : List (Nat × List (Nat × Nat) × Nat × Nat) := [
  (8, [(2, 3), (3, 2), (4, 1), (5, 1)], 154, 21),
  (8, [(2, 3), (3, 3), (4, 1), (5, 1), (6, 1), (7, 1)], 342, 16)
]

def milestonesD16 : List (Nat × List (Nat × Nat) × Nat × Nat) := [
  (16, [(2, 4), (3, 1)], 95, 3738),
  (16, [(2, 4), (3, 2)], 99, 2076),
  (16, [(2, 4), (3, 3)], 103, 1660),
  (16, [(2, 4), (3, 4)], 107, 1184),
  (16, [(2, 7), (3, 3), (4, 2)], 164, 749),
  (16, [(2, 4), (3, 3), (4, 1), (5, 2), (7, 1)], 511, 286),
  (16, [(2, 5), (3, 4), (4, 2), (5, 3), (6, 1), (7, 2)], 752, 167),
  (16, [(2, 4), (3, 4), (4, 2), (5, 3), (7, 2), (9, 1)], 967, 160)
]

def milestonesD32 : List (Nat × List (Nat × Nat) × Nat × Nat) := [
  (32, [(2, 1)], 98, 1166803110),
  (32, [(2, 3)], 100, 250254630),
  (32, [(2, 5)], 102, 105251324),
  (32, [(2, 8)], 105, 56793870),
  (32, [(2, 11)], 108, 43823002),
  (32, [(2, 8), (3, 4)], 199, 3377970),
  (32, [(2, 8), (3, 6)], 207, 1466358),
  (32, [(2, 8), (3, 8)], 215, 1205226),
  (32, [(2, 12), (3, 7), (4, 3)], 329, 478026),
  (32, [(2, 16), (3, 9), (4, 5), (6, 2)], 389, 467034),
  (32, [(2, 13), (3, 8), (4, 4), (5, 3), (6, 1)], 724, 55117)
]

def milestonesD64 : List (Nat × List (Nat × Nat) × Nat × Nat) := [
  (64, [(2, 1)], 194, 3609714217008132870),
  (64, [(2, 6)], 199, 51391277537282380),
  (64, [(2, 12)], 205, 5669492466563336),
  (64, [(2, 18)], 211, 2318031335386422),
  (64, [(2, 22)], 215, 1906287241025006),
  (64, [(2, 15), (3, 16)], 428, 1142373000118),
  (64, [(2, 24), (3, 14), (4, 5)], 657, 196668544924),
  (64, [(2, 32), (3, 18), (4, 9), (6, 4)], 775, 188295611026)
]

def milestonesD128 : List (Nat × List (Nat × Nat) × Nat × Nat) := [
  (128, [(2, 1)], 386, 47533812913980349072792166510047556550),
  (128, [(2, 15)], 400, 507092128815097304258893485625770),
  (128, [(2, 30)], 415, 8915383952877041643819104559978),
  (128, [(2, 43)], 428, 3464806702272413922133735125156),
  (128, [(2, 29), (3, 34)], 862, 1047892692291378965649736)
]

def milestonesD256 : List (Nat × List (Nat × Nat) × Nat × Nat) := [
  (256, [(2, 1)], 770, 11492599361445318053403607193570602559296390755097803429305179827806056736070),
  (256, [(2, 30)], 799, 212396095572701745960525067148235927474462157482404605046654903460),
  (256, [(2, 60)], 829, 68685939633460935808602465465149341833976747729214507354163466),
  (256, [(2, 86)], 855, 11958476662050951722706119254028893902430636904877307382866846)
]

theorem milestones_D8_D16_D32_certified :
    milestonesD8.all checkMilestone = true ∧
    milestonesD16.all checkMilestone = true ∧
    milestonesD32.all checkMilestone = true := by
  decide +kernel

theorem milestones_D64_certified :
    milestonesD64.all checkMilestone = true := by
  decide +kernel

theorem milestones_D128_certified :
    milestonesD128.all checkMilestone = true := by
  decide +kernel

theorem milestones_D256_certified :
    milestonesD256.all checkMilestone = true := by
  decide +kernel

end MultiRootLifts.QuasipolynomialLifting
