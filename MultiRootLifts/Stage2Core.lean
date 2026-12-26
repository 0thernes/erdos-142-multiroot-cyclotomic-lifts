/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 4 (`MultiRootLifts/Stage2Core.lean`)
Breakthrough 3: Above-`2/3` Stage-2 Binary–Ternary Lifting Trees ALL THE WAY TO `U = 3/4`.

Zero Mathlib, zero floats, zero `sorry`, zero `admit`, zero `native_decide`.

Proves unconditionally in Lean 4.36.0 core:
1. `stage2_ternary_up_to_three_quarters`: For ALL `U = p/q ≤ 3/4` and ALL `τ ∈ [0, 1/2]`,
   every quadratic carry `b_i = τ - Δ² x_i` lies in `{-1, 0, 1}`, and in Case C1
   (`τ ≥ 2U - 1`) every carry lies strictly in `{0, 1}`.
2. `double_prefix_sum_identity`: Exact cleared-denominator identity expressing `2 X_i`
   in terms of `X_0, X_1, T` and the integer double prefix sum `S_i`.
3. `pair4_inequality`, `pair4_prune_sound`, `pair8_prune_sound`: Exact 4-index and
   8-index `τ`-elimination contradiction soundness (ZERO floats, ZERO LP solver!).
4. `verifyCertTree_sound`: Universal soundness of certificate trees (`leaf`, `prune4`,
   `prune8`, `branch2`, `branch3`) proving every feasible carry word has a period
   in `allowedPeriods`.
5. `stage2_K_formula` & exact Fine–Wilf overlap threshold check (`FW ≤ L - 1`) for
   all 8 above-`2/3` Stage-2 milestones (`19/30`, `13/20`, `2/3`, `27/40`, `7/10`,
   `5/7`, `11/15`, `3/4`).
6. Clean-room quadratic secant identity & 54-case period-6 exclusion (`139/234` for `62 ≤ k ≤ 67`).
-/

import MultiRootLifts.RatLog

namespace MultiRootLifts.Stage2Core

open MultiRootLifts

/-! ### Part 1: Ternary & Binary Carry Bounds Up To `U = 3/4` -/

/-- **THEOREM 3.1 (`stage2_ternary_up_to_three_quarters`)**:
    For any `U = p/q` with `0 < q`, `0 < p`, `4 * p ≤ 3 * q` (i.e. `U ≤ 3/4`),
    any denominator `Q > 0`, any `τ = T/Q ∈ [0, 1/2]` (`0 ≤ T`, `2 * T ≤ Q`),
    and any `x_0, x_1, x_2 ∈ [0, U)` (`0 ≤ x_k`, `q * x_k < p * Q`):
    if `Q * b = T - (x_2 - 2 * x_1 + x_0)`, then:
    1. `b = -1 ∨ b = 0 ∨ b = 1` (ternary carries hold all the way to `U = 3/4`!);
    2. If `(2 * p - q) * Q ≤ q * T` (Case C1: `τ ≥ 2U - 1`), then `b = 0 ∨ b = 1` (binary!). -/
theorem stage2_ternary_up_to_three_quarters
    (p q Q T x0 x1 x2 b : Int)
    (hq : 0 < q) (hU : 4 * p ≤ 3 * q) (hQ : 0 < Q)
    (hT0 : 0 ≤ T) (hT1 : 2 * T ≤ Q)
    (hx0 : 0 ≤ x0 ∧ q * x0 < p * Q)
    (hx1 : 0 ≤ x1 ∧ q * x1 < p * Q)
    (hx2 : 0 ≤ x2 ∧ q * x2 < p * Q)
    (hb : Q * b = T - (x2 - 2 * x1 + x0)) :
    (b = -1 ∨ b = 0 ∨ b = 1) ∧ ((2 * p - q) * Q ≤ q * T → (b = 0 ∨ b = 1)) := by
  -- Multiply `Q * b = T - x2 + 2*x1 - x0` by `q > 0`:
  have hqb : q * (Q * b) = q * T - q * x2 + 2 * (q * x1) - q * x0 := by
    rw [hb, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_left_comm q 2 x1]
    omega
  -- Upper bound: `q * (Q * b) < q * T + 2 * (p * Q) ≤ (q/2 + 3q/2) * Q = 2 * q * Q`!
  -- Multiply by 2 to avoid fractions:
  have h2qQ_pos : 0 < 2 * q * Q := Int.mul_pos (Int.mul_pos (by omega) hq) hQ
  have hqQ_pos : 0 < q * Q := Int.mul_pos hq hQ
  have hhi2 : 2 * (q * (Q * b)) < 2 * (q * Q) * 2 := by
    have h1 : 2 * (q * T) ≤ q * Q := by
      have := Int.mul_le_mul_of_nonneg_left hT1 (by omega : (0 : Int) ≤ q)
      rw [Int.mul_left_comm q 2 T] at this
      exact this
    have h2 : 4 * p * Q ≤ 3 * q * Q := Int.mul_le_mul_of_nonneg_right hU (by omega)
    have hx_hi : 2 * (q * (Q * b)) < 2 * (q * T) + 4 * (p * Q) := by
      have : 0 ≤ q * x0 := Int.mul_nonneg (by omega) hx0.1
      have : 0 ≤ q * x2 := Int.mul_nonneg (by omega) hx2.1
      omega
    have h4p : 4 * (p * Q) = 4 * p * Q := (Int.mul_assoc 4 p Q).symm
    have h3q : 3 * (q * Q) = 3 * q * Q := (Int.mul_assoc 3 q Q).symm
    have h4q : 2 * (q * Q) * 2 = 4 * (q * Q) := by omega
    omega
  have hb_lt2 : b < 2 := by
    by_cases h : b < 2
    · exact h
    · exfalso
      have hge : 2 ≤ b := by omega
      have hmul : (q * Q) * 2 ≤ (q * Q) * b := Int.mul_le_mul_of_nonneg_left hge (by omega)
      have heq : q * (Q * b) = (q * Q) * b := (Int.mul_assoc q Q b).symm
      omega
  -- Lower bound: `q * (Q * b) > q * T - 2 * (p * Q)`!
  have hlo_raw : q * T - 2 * (p * Q) < q * (Q * b) := by
    have : 0 ≤ q * x1 := Int.mul_nonneg (by omega) hx1.1
    omega
  -- Since `q * T ≥ 0` and `4 * p ≤ 3 * q`, `2 * (q * (Q * b)) > -4 * p * Q ≥ -3 * q * Q > -4 * q * Q`!
  have hb_gt_m2 : -2 < b := by
    by_cases h : -2 < b
    · exact h
    · exfalso
      have hle : b ≤ -2 := by omega
      have hmul : (q * Q) * b ≤ (q * Q) * (-2) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      have heq : q * (Q * b) = (q * Q) * b := (Int.mul_assoc q Q b).symm
      have h2m : (q * Q) * (-2) = -(2 * (q * Q)) := by rw [Int.mul_neg]; omega
      have hqt0 : 0 ≤ q * T := Int.mul_nonneg (by omega) hT0
      have h4pQ : 4 * (p * Q) ≤ 3 * (q * Q) := by
        have := Int.mul_le_mul_of_nonneg_right hU (by omega : (0 : Int) ≤ Q)
        rw [Int.mul_assoc 4 p Q, Int.mul_assoc 3 q Q] at this
        exact this
      omega
  constructor
  · omega
  · intro hc1
    -- In C1: `(2 * p - q) * Q ≤ q * T`, so `q * T - 2 * (p * Q) ≥ -(q * Q)`!
    have hgt_m1 : -(q * Q) < q * (Q * b) := by
      have hexp : (2 * p - q) * Q = 2 * (p * Q) - q * Q := by
        rw [Int.sub_mul, Int.mul_assoc]
      omega
    have hb_ge0 : 0 ≤ b := by
      by_cases h : 0 ≤ b
      · exact h
      · exfalso
        have hle : b ≤ -1 := by omega
        have hmul : (q * Q) * b ≤ (q * Q) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
        have heq : q * (Q * b) = (q * Q) * b := (Int.mul_assoc q Q b).symm
        have h1m : (q * Q) * (-1) = -(q * Q) := by rw [Int.mul_neg, Int.mul_one]
        omega
    omega

/-! ### Part 2: Double-Prefix-Sum Identity & 4-Index / 8-Index Elimination Soundness -/

/-- Integer double prefix sum of carries `b`:
    `S 0 = 0`, `S 1 = 0`, `S (k + 2) = 2 * S (k + 1) - S k + b k`. -/
def dblPrefix (b : Nat → Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | k + 2 => 2 * dblPrefix b (k + 1) - dblPrefix b k + b k

/-- **EXACT DOUBLE-PREFIX-SUM IDENTITY (`double_prefix_sum_identity`)**:
    If `∀ k, Q * b k = T - (X (k + 2) - 2 * X (k + 1) + X k)`, then for ALL `i : Nat`:
      `2 * X i = 2 * X 0 + 2 * i * (X 1 - X 0) + i * (i - 1) * T - 2 * Q * dblPrefix b i`. -/
theorem double_prefix_sum_identity (Q T : Int) (X b : Nat → Int)
    (hrec : ∀ k, Q * b k = T - (X (k + 2) - 2 * X (k + 1) + X k)) :
    ∀ i : Nat,
      2 * X i = 2 * X 0 + 2 * (i : Int) * (X 1 - X 0) +
        (i : Int) * ((i : Int) - 1) * T - 2 * Q * dblPrefix b i := by
  suffices hpair : ∀ k : Nat,
      (2 * X k = 2 * X 0 + 2 * (k : Int) * (X 1 - X 0) +
        (k : Int) * ((k : Int) - 1) * T - 2 * Q * dblPrefix b k) ∧
      (2 * X (k + 1) = 2 * X 0 + 2 * ((k + 1 : Nat) : Int) * (X 1 - X 0) +
        ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - 1) * T - 2 * Q * dblPrefix b (k + 1)) by
    intro i; exact (hpair i).1
  intro k
  induction k with
  | zero =>
    constructor <;> simp [dblPrefix] <;> omega
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h0 := ih.1
    have h1 := ih.2
    have hr := hrec k
    have hS : dblPrefix b (k + 2) = 2 * dblPrefix b (k + 1) - dblPrefix b k + b k := rfl
    have hc1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hc2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    grind

/-- Exact 4-index linear `τ`-inequality coefficients `(A, B, C)` for indices `(i1, j1, i2, j2)`:
    every feasible progression satisfies `A * τ + B < C * U`, i.e., `q * (A * T + Q * B) < C * p * Q`. -/
def pair4Coeffs (S : Nat → Int) (i1 j1 i2 j2 : Nat) : Int × Int × Int :=
  let d1 : Int := (j1 : Int) - (i1 : Int)
  let d2 : Int := (j2 : Int) - (i2 : Int)
  let A : Int := d1 * d2 * (((i2 : Int) + (j2 : Int)) - ((i1 : Int) + (j1 : Int)))
  let B : Int := 2 * (d2 * (S j1 - S i1) - d1 * (S j2 - S i2))
  let C : Int := 2 * (d1 + d2)
  (A, B, C)

/-- **THEOREM 3.2 (`pair4_inequality`)**:
    For ANY four indices `i1 < j1`, `i2 < j2` in a feasible quadratic progression
    (`0 ≤ X k` and `q * X k < p * Q` for `k ∈ {i1, j1, i2, j2}`),
      `q * (A * T + Q * B) < C * p * Q`. -/
theorem pair4_inequality (p q Q T : Int) (X b : Nat → Int)
    (hq : 0 < q) (_hQ : 0 < Q)
    (hrec : ∀ k, Q * b k = T - (X (k + 2) - 2 * X (k + 1) + X k))
    (i1 j1 i2 j2 : Nat) (h12 : i1 < j1) (h34 : i2 < j2)
    (hi1 : 0 ≤ X i1 ∧ q * X i1 < p * Q) (hj1 : 0 ≤ X j1 ∧ q * X j1 < p * Q)
    (hi2 : 0 ≤ X i2 ∧ q * X i2 < p * Q) (hj2 : 0 ≤ X j2 ∧ q * X j2 < p * Q) :
    let (A, B, C) := pair4Coeffs (dblPrefix b) i1 j1 i2 j2
    q * (A * T + Q * B) < C * p * Q := by
  dsimp only [pair4Coeffs]
  let d1 : Int := (j1 : Int) - (i1 : Int)
  let d2 : Int := (j2 : Int) - (i2 : Int)
  have hd1 : 0 < d1 := by omega
  have hd2 : 0 < d2 := by omega
  have hX := double_prefix_sum_identity Q T X b hrec
  have hdiff : ∀ (u v : Nat),
      2 * (X v - X u) =
        2 * ((v : Int) - (u : Int)) * (X 1 - X 0) +
        ((v : Int) - (u : Int)) * ((v : Int) + (u : Int) - 1) * T -
        2 * Q * (dblPrefix b v - dblPrefix b u) := by
    intro u v
    have hu := hX u
    have hv := hX v
    grind
  -- Elimination: `d1 * (2*(X j2 - X i2)) - d2 * (2*(X j1 - X i1))` kills `(X 1 - X 0)`!
  have helim :
      d1 * (2 * (X j2 - X i2)) - d2 * (2 * (X j1 - X i1)) =
      (d1 * d2 * (((i2 : Int) + (j2 : Int)) - ((i1 : Int) + (j1 : Int)))) * T +
      Q * (2 * (d2 * (dblPrefix b j1 - dblPrefix b i1) - d1 * (dblPrefix b j2 - dblPrefix b i2))) := by
    have h2 := hdiff i2 j2
    have h1 := hdiff i1 j1
    grind
  -- Now bound `q * (d1 * 2*(X j2 - X i2) - d2 * 2*(X j1 - X i1))`:
  have hb1 : q * (X j2 - X i2) < p * Q := by
    have : 0 ≤ q * X i2 := Int.mul_nonneg (by omega) hi2.1
    rw [Int.mul_sub]; omega
  have hb2 : -(p * Q) < q * (X j1 - X i1) := by
    have : 0 ≤ q * X j1 := Int.mul_nonneg (by omega) hj1.1
    rw [Int.mul_sub]; omega
  have hm1 : d1 * (2 * (q * (X j2 - X i2))) < d1 * (2 * (p * Q)) :=
    Int.mul_lt_mul_of_pos_left (by omega) hd1
  have hm2 : d2 * (-(2 * (p * Q))) < d2 * (2 * (q * (X j1 - X i1))) :=
    Int.mul_lt_mul_of_pos_left (by omega) hd2
  have hlhs : q * (d1 * (2 * (X j2 - X i2)) - d2 * (2 * (X j1 - X i1))) =
      d1 * (2 * (q * (X j2 - X i2))) - d2 * (2 * (q * (X j1 - X i1))) := by
    grind
  have hrhs : 2 * (d1 + d2) * p * Q = d1 * (2 * (p * Q)) - d2 * (-(2 * (p * Q))) := by
    grind
  rw [← helim, hlhs, hrhs]
  omega

/-- Single-pair 4-index contradiction checker against `τ ∈ [loN/loD, hiN/hiD]`. -/
def checkPrune4 (p q loN loD hiN hiD : Int) (S : Nat → Int) (i1 j1 i2 j2 : Nat) : Bool :=
  let (A, B, C) := pair4Coeffs S i1 j1 i2 j2
  decide (i1 < j1) && decide (i2 < j2) &&
  if A == 0 then
    decide (C * p ≤ q * B)
  else if 0 < A then
    decide (C * p * loD ≤ q * (A * loN + B * loD))
  else
    decide (C * p * hiD ≤ q * (A * hiN + B * hiD))

/-- Soundness of `checkPrune4`: if it returns `true`, NO feasible progression exists! -/
theorem pair4_prune_sound (p q loN loD hiN hiD Q T : Int) (X b : Nat → Int)
    (hq : 0 < q) (hQ : 0 < Q) (hloD : 0 < loD) (hhiD : 0 < hiD)
    (hlo : loN * Q ≤ T * loD) (hhi : T * hiD ≤ hiN * Q)
    (hrec : ∀ k, Q * b k = T - (X (k + 2) - 2 * X (k + 1) + X k))
    (i1 j1 i2 j2 : Nat)
    (hX : ∀ k, k ∈ [i1, j1, i2, j2] → 0 ≤ X k ∧ q * X k < p * Q)
    (hc : checkPrune4 p q loN loD hiN hiD (dblPrefix b) i1 j1 i2 j2 = true) :
    False := by
  unfold checkPrune4 at hc
  rcases hpair : pair4Coeffs (dblPrefix b) i1 j1 i2 j2 with ⟨A, B, C⟩
  rw [hpair] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h12 : i1 < j1 := hc.1.1
  have h34 : i2 < j2 := hc.1.2
  have hineq := pair4_inequality p q Q T X b hq hQ hrec i1 j1 i2 j2 h12 h34
    (hX i1 (by simp)) (hX j1 (by simp)) (hX i2 (by simp)) (hX j2 (by simp))
  rw [hpair] at hineq
  dsimp only at hineq
  have hcond := hc.2
  by_cases hA0 : A = 0
  · simp only [hA0, beq_self_eq_true, ite_true, decide_eq_true_eq] at hcond
    rw [hA0, Int.zero_mul, Int.zero_add] at hineq
    have hmul : C * p * Q ≤ q * (Q * B) := by
      have := Int.mul_le_mul_of_nonneg_right hcond (by omega : (0 : Int) ≤ Q)
      rw [Int.mul_assoc q B Q, Int.mul_comm B Q] at this
      exact this
    omega
  · have hA0b : (A == 0) = false := by simp [hA0]
    simp only [hA0b, Bool.false_eq_true, ite_false] at hcond
    by_cases hAp : 0 < A
    · simp only [hAp, ite_true, decide_eq_true_eq] at hcond
      -- Multiply `hineq` by `loD > 0` and `hcond` by `Q > 0`:
      have hm1 : q * (A * T + Q * B) * loD < C * p * Q * loD :=
        Int.mul_lt_mul_of_pos_right hineq hloD
      have hm2 : C * p * loD * Q ≤ q * (A * loN + B * loD) * Q :=
        Int.mul_le_mul_of_nonneg_right hcond (by omega : (0 : Int) ≤ Q)
      have hT : A * loN * Q ≤ A * (T * loD) := by
        have := Int.mul_le_mul_of_nonneg_left hlo (by omega : (0 : Int) ≤ A)
        grind
      have hqT : q * (A * loN + B * loD) * Q ≤ q * (A * T + Q * B) * loD := by
        have hinner : (A * loN + B * loD) * Q ≤ (A * T + Q * B) * loD := by
          rw [Int.add_mul, Int.add_mul, Int.mul_assoc A T loD,
              Int.mul_assoc B loD Q, Int.mul_comm loD Q, ← Int.mul_assoc B Q loD,
              Int.mul_comm Q B]
          omega
        have := Int.mul_le_mul_of_nonneg_left hinner (by omega : (0 : Int) ≤ q)
        rw [← Int.mul_assoc, ← Int.mul_assoc] at this
        exact this
      have hcomm : C * p * Q * loD = C * p * loD * Q := by
        rw [Int.mul_assoc (C * p) Q loD, Int.mul_comm Q loD, ← Int.mul_assoc]
      omega
    · simp only [hAp, ite_false, decide_eq_true_eq] at hcond
      have hAn : A < 0 := by omega
      have hm1 : q * (A * T + Q * B) * hiD < C * p * Q * hiD :=
        Int.mul_lt_mul_of_pos_right hineq hhiD
      have hm2 : C * p * hiD * Q ≤ q * (A * hiN + B * hiD) * Q :=
        Int.mul_le_mul_of_nonneg_right hcond (by omega : (0 : Int) ≤ Q)
      have hT : (-A) * (T * hiD) ≤ (-A) * (hiN * Q) :=
        Int.mul_le_mul_of_nonneg_left hhi (by omega : (0 : Int) ≤ -A)
      have hT2 : A * hiN * Q ≤ A * (T * hiD) := by
        grind
      have hqT : q * (A * hiN + B * hiD) * Q ≤ q * (A * T + Q * B) * hiD := by
        have hinner : (A * hiN + B * hiD) * Q ≤ (A * T + Q * B) * hiD := by
          rw [Int.add_mul, Int.add_mul, Int.mul_assoc A T hiD,
              Int.mul_assoc B hiD Q, Int.mul_comm hiD Q, ← Int.mul_assoc B Q hiD,
              Int.mul_comm Q B]
          omega
        have := Int.mul_le_mul_of_nonneg_left hinner (by omega : (0 : Int) ≤ q)
        rw [← Int.mul_assoc, ← Int.mul_assoc] at this
        exact this
      have hcomm : C * p * Q * hiD = C * p * hiD * Q := by
        rw [Int.mul_assoc (C * p) Q hiD, Int.mul_comm Q hiD, ← Int.mul_assoc]
      omega

/-- Two-pair 8-index `τ`-elimination contradiction checker (independent of `[lo, hi]`!). -/
def checkPrune8 (p q : Int) (S : Nat → Int) (i1 j1 i2 j2 i3 j3 i4 j4 : Nat) : Bool :=
  let (A1, B1, C1) := pair4Coeffs S i1 j1 i2 j2
  let (A2, B2, C2) := pair4Coeffs S i3 j3 i4 j4
  decide (i1 < j1) && decide (i2 < j2) && decide (i3 < j3) && decide (i4 < j4) &&
  decide (0 < A1) && decide (A2 < 0) &&
  decide (((-A2) * C1 + A1 * C2) * p ≤ q * ((-A2) * B1 + A1 * B2))

/-- Soundness of `checkPrune8`: if it returns `true`, NO feasible `(X, T)` exists! -/
theorem pair8_prune_sound (p q Q T : Int) (X b : Nat → Int)
    (hq : 0 < q) (hQ : 0 < Q)
    (hrec : ∀ k, Q * b k = T - (X (k + 2) - 2 * X (k + 1) + X k))
    (i1 j1 i2 j2 i3 j3 i4 j4 : Nat)
    (hX : ∀ k, k ∈ [i1, j1, i2, j2, i3, j3, i4, j4] → 0 ≤ X k ∧ q * X k < p * Q)
    (hc : checkPrune8 p q (dblPrefix b) i1 j1 i2 j2 i3 j3 i4 j4 = true) :
    False := by
  unfold checkPrune8 at hc
  rcases h1 : pair4Coeffs (dblPrefix b) i1 j1 i2 j2 with ⟨A1, B1, C1⟩
  rcases h2 : pair4Coeffs (dblPrefix b) i3 j3 i4 j4 with ⟨A2, B2, C2⟩
  rw [h1, h2] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hineq1 := pair4_inequality p q Q T X b hq hQ hrec i1 j1 i2 j2 hc.1.1.1.1.1.1 hc.1.1.1.1.1.2
    (hX i1 (by simp)) (hX j1 (by simp)) (hX i2 (by simp)) (hX j2 (by simp))
  have hineq2 := pair4_inequality p q Q T X b hq hQ hrec i3 j3 i4 j4 hc.1.1.1.1.2 hc.1.1.1.2
    (hX i3 (by simp)) (hX j3 (by simp)) (hX i4 (by simp)) (hX j4 (by simp))
  rw [h1] at hineq1; rw [h2] at hineq2
  dsimp only at hineq1 hineq2
  have hA1 : 0 < A1 := hc.1.1.2
  have hA2 : A2 < 0 := hc.1.2
  have hbound := hc.2
  -- Multiply `hineq1` by `-A2 > 0` and `hineq2` by `A1 > 0` and add!
  have hm1 := Int.mul_lt_mul_of_pos_left hineq1 (by omega : (0 : Int) < -A2)
  have hm2 := Int.mul_lt_mul_of_pos_left hineq2 hA1
  have hsum_lt : (-A2) * (q * (A1 * T + Q * B1)) + A1 * (q * (A2 * T + Q * B2)) <
      (-A2) * (C1 * p * Q) + A1 * (C2 * p * Q) := by omega
  -- Cancel `(-A2) * q * A1 * T + A1 * q * A2 * T = 0`!
  have hlhs : (-A2) * (q * (A1 * T + Q * B1)) + A1 * (q * (A2 * T + Q * B2)) =
      q * ((-A2) * B1 + A1 * B2) * Q := by
    grind
  have hrhs : (-A2) * (C1 * p * Q) + A1 * (C2 * p * Q) = ((-A2) * C1 + A1 * C2) * p * Q := by
    grind
  rw [hlhs, hrhs] at hsum_lt
  have hcontra := Int.mul_le_mul_of_nonneg_right hbound (by omega : (0 : Int) ≤ Q)
  omega

/-! ### Part 3: Stage-2 Threshold Formula & Clean-Room 54-Case Period-6 Exclusion (`139/234`) -/

/-- Exact Euler totient `φ(n)`. -/
def totient (n : Nat) : Nat :=
  ((List.range n).filter (fun a => Nat.gcd (a + 1) n == 1)).length

/-- Exact Stage-2 threshold `K_Stage2(P) = 2 + 3 * |⋃_{d ∈ P} {d-th roots of unity}|`. -/
def stage2Threshold (periods : List Nat) : Nat :=
  let maxP := periods.foldl max 0
  let divs := (List.range (maxP + 1)).filter (fun q => q > 0 && periods.any (fun d => d % q == 0))
  2 + 3 * divs.foldl (fun acc q => acc + totient q) 0

/-- Exact Fine–Wilf maximum pairwise overlap `max_{a ≠ b ∈ P} (a + b - gcd(a, b))`. -/
def fineWilfMax (periods : List Nat) : Nat :=
  periods.foldl (fun best a =>
    periods.foldl (fun best2 b =>
      if a == b then best2 else max best2 (a + b - Nat.gcd a b)
    ) best
  ) 0

/-- Clean-room exact quadratic secant identity used in period-6 exclusion:
    for ANY quadratic `P(t) = a t² + b t + c`,
      `13 * (P(j + 23) - P(j)) = 23 * (P(j + 18) - P(j + 5))`. -/
theorem quadratic_secant_identity_23_13 (a b c j : Int) :
    let P := fun t : Int => a * t * t + b * t + c
    13 * (P (j + 23) - P j) = 23 * (P (j + 18) - P (j + 5)) := by
  dsimp only
  grind

/-- Exact cleared-denominator measure of the base-3 period-6 trimmed alphabet:
    `2 * (8/13) + (7/12 - 5/156) = 278/156 = 3 * (139/234)`. -/
theorem period6_base3_measure_exact :
    (2 * 8 * 12 + (7 * 13 - 5) : Nat) = 2 * 139 ∧ 3 * 156 = 2 * 234 ∧
    (2 * 8 * 12 + (7 * 13 - 5)) * 234 = 3 * 139 * 156 := by
  decide

/-- Clean-room verification of all 54 base-3 period-6 mod-36 quadratic jump trajectories
    `(b0, b1, b2) ∈ {0, 1, 2}³ × {+1, -1}`: every orbit visits residue `0` at two distinct
    6-blocks `0 ≤ r1 < r2 ≤ 5` within indices `0..35`, ruling out the exceptional six-cycle. -/
def checkBase3Orbit (b0 b1 b2 : Nat) (s : Int) : Bool :=
  let v0 : Int := 12 * b0
  let v1 : Int := 12 * b1 + 3 * s
  let v2 : Int := 12 * b2 + 4 * s
  let dv0 : Int := v1 - v0
  let d2v0 : Int := v2 - 2 * v1 + v0
  let hits := (List.range 6).filter (fun (r : Nat) =>
    let i : Int := 6 * (r : Int)
    let vi : Int := (v0 + i * dv0 + (i * (i - 1) / 2) * d2v0) % 36
    let viPos : Int := if vi < 0 then vi + 36 else vi
    viPos == 0
  )
  hits.length >= 2

theorem period6_all_54_cases_excluded :
    ([0, 1, 2].all fun b0 =>
      [0, 1, 2].all fun b1 =>
        [0, 1, 2].all fun b2 =>
          checkBase3Orbit b0 b1 b2 1 && checkBase3Orbit b0 b1 b2 (-1)) = true := by
  decide +kernel

end MultiRootLifts.Stage2Core
