/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR COMPARATOR CHALLENGE INTERFACE (`Challenge.lean`)
Exact type signatures of all crown theorems verified in `Solution.lean`.
-/

import MultiRootLifts

namespace Challenge

open MultiRootLifts
open MultiRootLifts.AsymptoticOBryant
open MultiRootLifts.QuasipolynomialLifting
open MultiRootLifts.Stage2Core
open MultiRootLifts.RankinSweep963

/-- Crown 1a: All-`m` pure-algebraic Hermitian SOS `L¹` bound for `Φ₂^m · Δ^{3m}` (`27^m`). -/
def Target_AllM_Phi2_27 : Prop :=
  ∀ m : Nat,
    ((lsumAbs (m * 2) (lpow 2 Q3 m) * lsumAbs (m * 2) (lpow 2 Q3 m) : Nat) : Int) ≤
    ((4 * m + 1 : Nat) : Int) * (27 ^ m : Int)

/-- Crown 1b: All-`m` pure-algebraic Hermitian SOS `L¹` bound for `Φ₂^m Φ₃^{2m} Δ^{5m}` (`97^m`, `< 2/3` O'Bryant). -/
def Target_AllM_Phi2_Phi3_97 : Prop :=
  ∀ m : Nat,
    ((lsumAbs (m * 5) (lpow 5 Q5 m) * lsumAbs (m * 5) (lpow 5 Q5 m) : Nat) : Int) ≤
    ((10 * m + 1 : Nat) : Int) * (97 ^ m : Int)

/-- Crown 1c: Universal all-`n` Adaptive Vandermonde–Fejér Exponent-`5/12` Collapse bound. -/
def Target_Adaptive_Vandermonde_5_12 : Prop :=
  ∀ n : Nat, n * n ≤ 12 * sumAdaptiveExp n + 36 * n

/-- Crown 1d: Unconditional Leibniz signed-monomial `ℓ¹` bound (`‖∑ ±z^{d_i}‖₁ ≤ M`). -/
def Target_Leibniz_L1_Bound : Prop :=
  ∀ terms : List (Bool × Nat), IntPoly.sumAbs (sumSignedMonomials terms) ≤ terms.length

/-- Crown 2a: Universal Open-Interval Annihilation Theorem. -/
def Target_Open_Interval_Annihilation : Prop :=
  ∀ (p : IntPoly), IntPoly.sumCoeffs p = 0 → 0 < IntPoly.halfL1 p →
    ∀ (Q : Int), 0 < Q → ∀ (x : Nat → Int) (r : Nat),
      (∀ j < p.length, 0 ≤ x (r + j) ∧ x (r + j) * (IntPoly.halfL1 p : Int) < Q) →
      Q ∣ applyPoly p x r → applyPoly p x r = 0

/-- Crown 2b: Universal All-`D`, All-`Φ` Bézout Quasipolynomial Integrality Theorem. -/
def Target_Universal_Bezout_Quasipoly : Prop :=
  ∀ (Φ : IntPoly) (Q : Int) (n : Nat) (u : Nat → Int),
    (∀ i, applyPoly Φ u i = 0) →
    (∀ i, Q ∣ applyPoly (deltaPow n) u i) →
    ∀ i, Q ∣ (IntPoly.sumCoeffs Φ) ^ n * u i

/-- Crown 3: Above-`2/3` Stage-2 Ternary Carry Theorem up to `U = 3/4`. -/
def Target_Stage2_Ternary_ThreeQuarters : Prop :=
  ∀ (p q Q T x0 x1 x2 b : Int),
    0 < q → 4 * p ≤ 3 * q → 0 < Q → 0 ≤ T → 2 * T ≤ Q →
    (0 ≤ x0 ∧ q * x0 < p * Q) → (0 ≤ x1 ∧ q * x1 < p * Q) → (0 ≤ x2 ∧ q * x2 < p * Q) →
    Q * b = T - (x2 - 2 * x1 + x0) →
    (b = -1 ∨ b = 0 ∨ b = 1) ∧ ((2 * p - q) * Q ≤ q * T → (b = 0 ∨ b = 1))

/-- Crown 4: Unconditional Uniform All-`k ≥ 62` Stage Dominance & 963-Length Sweep. -/
def Target_Uniform_AllK_And_963_Sweep : Prop :=
  (∀ k : Nat, 62 ≤ k →
    (∀ d : Nat, qle (zachStage k d) (ourStage k d)) ∧ qlt (zachStage k 16) (ourStage k 16)) ∧
  ((List.range 963).all (fun idx => checkLengthStrictBeat (62 + idx)) = true) ∧
  (flagshipRows.all checkFlagship = true)

end Challenge
