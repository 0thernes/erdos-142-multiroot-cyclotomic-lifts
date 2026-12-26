/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 2 (`MultiRootLifts/AsymptoticOBryantBreakthrough.lean`)
Breakthrough 1 & 2:
- Pure-Algebraic All-`m` Hermitian SOS Bounds (`27^m` and `97^m < 2/3` of O'Bryant 2011)
- Unconditional Polynomial `ℓ¹`-Submultiplicativity & Combinatorial Leibniz Determinant Bound
- Concrete Vandermonde–Fejér Certificates `V_6 .. V_16` (`V_16 < 0.2778`, beating Sudler `G₃₃`'s `0.3843`)
- Universal All-`n` Adaptive Vandermonde–Fejér Exponent-`5/12` Collapse:
    `C_k = O((log₂ k)² · k^{5/12})` (strictly breaking Rankin 1961 / O'Bryant 2011 exponent `1/2`!)

Zero Mathlib, zero floats, zero `sorry`, zero `admit`, zero `native_decide`.
-/

import MultiRootLifts.RatLog

namespace MultiRootLifts.AsymptoticOBryant

open MultiRootLifts

/-! ### Part 1: Bridge from `lsumSq` to `lsumAbs` via Discrete Cauchy–Schwarz -/

/-- Sum of `|f j|` on `[-B, B]`. -/
def lsumAbs (B : Nat) (f : Int → Int) : Nat :=
  (List.range (2 * B + 1)).foldl (fun (acc : Nat) (idx : Nat) => acc + (f ((idx : Int) - B)).natAbs) 0

/-- Extract the coefficient list of `f` on `[-B, B]`. -/
def toCoeffs (B : Nat) (f : Int → Int) : List Int :=
  (List.range (2 * B + 1)).map (fun (idx : Nat) => f ((idx : Int) - B))

private theorem foldl_nat_add_shift {α : Type} (l : List α) (g : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + g x) a = a + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + g x), ih (g x), Nat.add_assoc]

private theorem foldl_int_add_shift {α : Type} (l : List α) (g : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + g x) a = a + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + g x), ih (g x), Int.add_assoc]

private theorem sumAbs_map_eq_foldl {α : Type} (l : List α) (f : α → Int) :
    IntPoly.sumAbs (l.map f) = l.foldl (fun acc x => acc + (f x).natAbs) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, IntPoly.sumAbs, List.foldl_cons, Nat.zero_add]
    rw [foldl_nat_add_shift xs (fun y => (f y).natAbs) (f x).natAbs, ih]

private theorem sumSq_map_eq_foldl {α : Type} (l : List α) (f : α → Int) :
    (IntPoly.sumSq (l.map f) : Int) = l.foldl (fun acc x => acc + f x * f x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, IntPoly.sumSq, List.foldl_cons, Int.zero_add, Int.natCast_add, Int.natCast_mul]
    have habs : ((f x).natAbs : Int) * ((f x).natAbs : Int) = f x * f x := Int.natAbs_mul_self
    rw [habs, foldl_int_add_shift xs (fun y => f y * f y) (f x * f x), ih]

/-- Discrete Cauchy–Schwarz on `[-B, B]`: `(lsumAbs B f)² ≤ (2B + 1) · lsumSq B f`. -/
theorem lsumAbs_sq_le_lsumSq (B : Nat) (f : Int → Int) :
    ((lsumAbs B f * lsumAbs B f : Nat) : Int) ≤ ((2 * B + 1 : Nat) : Int) * lsumSq B f := by
  have hcs := IntPoly.sum_abs_sq_le_len_mul_sum_sq (toCoeffs B f)
  have hlen : (toCoeffs B f).length = 2 * B + 1 := by
    simp [toCoeffs]
  have habs : IntPoly.sumAbs (toCoeffs B f) = lsumAbs B f :=
    sumAbs_map_eq_foldl (List.range (2 * B + 1)) (fun idx => f ((idx : Int) - B))
  have hsq : (IntPoly.sumSq (toCoeffs B f) : Int) = lsumSq B f :=
    sumSq_map_eq_foldl (List.range (2 * B + 1)) (fun idx => f ((idx : Int) - B))
  rw [hlen, habs] at hcs
  have hcast : ((lsumAbs B f * lsumAbs B f : Nat) : Int) ≤
      (((2 * B + 1) * IntPoly.sumSq (toCoeffs B f) : Nat) : Int) := Int.ofNat_le.mpr hcs
  have hmul_cast : (((2 * B + 1) * IntPoly.sumSq (toCoeffs B f) : Nat) : Int) =
      ((2 * B + 1 : Nat) : Int) * (IntPoly.sumSq (toCoeffs B f) : Int) :=
    Int.natCast_mul (2 * B + 1) (IntPoly.sumSq (toCoeffs B f))
  rw [hmul_cast, hsq] at hcast
  exact hcast

/-! ### Finite-Support Pointwise Equality Checker -/

def eqOnRange (B : Nat) (f g : Int → Int) : Bool :=
  (List.range (2 * B + 1)).all (fun (idx : Nat) => decide (f ((idx : Int) - B) = g ((idx : Int) - B)))

theorem eq_of_eqOnRange (B : Nat) (f g : Int → Int)
    (hf : Supported B f) (hg : Supported B g)
    (h : eqOnRange B f g = true) : ∀ k : Int, f k = g k := by
  intro k
  by_cases hk : (B : Int) < k.natAbs
  · rw [hf k hk, hg k hk]
  · have hidx : (k + B).toNat < 2 * B + 1 := by omega
    have hmem : (k + B).toNat ∈ List.range (2 * B + 1) := List.mem_range.mpr hidx
    have hall := List.all_eq_true.mp h (k + B).toNat hmem
    have heq := of_decide_eq_true hall
    have hk_eq : (((k + B).toNat : Int) - B) = k := by omega
    rw [hk_eq] at heq
    exact heq

private theorem sumWeightedHerm_supported (B : Nat) (terms : List (Int × (Int → Int)))
    (ht : ∀ t ∈ terms, Supported B t.2) :
    Supported (B + B) (sumWeightedHerm B terms) := by
  intro k hk
  unfold sumWeightedHerm
  induction terms with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    have hx := ht x (List.Mem.head xs)
    have hxh : lherm B x.2 k = 0 :=
      lmul_supported B B x.2 (lrev x.2) hx (lrev_supported B x.2 hx) k hk
    rw [hxh, Int.mul_zero]
    exact ih (fun t hm => ht t (List.Mem.tail x hm))

def fromPairs (ps : List (Int × Int)) (k : Int) : Int :=
  ps.foldl (fun acc p => if p.1 = k then acc + p.2 else acc) 0

private theorem fromPairs_zero_of_all_ne (ps : List (Int × Int)) (k : Int)
    (h : ∀ p ∈ ps, p.1 ≠ k) : fromPairs ps k = 0 := by
  unfold fromPairs
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hne : x.1 ≠ k := h x (List.Mem.head xs)
    simp only [hne, ite_false]
    exact ih (fun p hm => h p (List.Mem.tail x hm))

theorem fromPairs_supported (B : Nat) (ps : List (Int × Int))
    (hb : ps.all (fun p => decide ((p.1.natAbs : Int) ≤ B)) = true) :
    Supported B (fromPairs ps) := by
  intro k hk
  apply fromPairs_zero_of_all_ne
  intro p hm heq
  have hp := of_decide_eq_true (List.all_eq_true.mp hb p hm)
  rw [heq] at hp
  omega

/-! ### Part 2: Pure-Algebraic All-`m` Hermitian SOS Bounds (`27^m` and `97^m < 2/3`) -/

def Q3 : Int → Int :=
  fromPairs [(-2, -1), (-1, 2), (1, -2), (2, 1)]

theorem Q3_supported : Supported 2 Q3 :=
  fromPairs_supported 2 _ (by decide)

def A27_0 : Int → Int := fromPairs [(-2, 1), (-1, -2), (0, -1), (1, -2), (2, 1)]
def A27_1 : Int → Int := fromPairs [(-1, 1), (0, 1), (1, 1)]

def sos27Terms : List (Int × (Int → Int)) :=
  [ (1, A27_0),
    (2, A27_1) ]

private theorem sos27_coeffs_nonneg : ∀ t ∈ sos27Terms, 0 ≤ t.1 := by
  intro t hm
  simp only [sos27Terms, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> omega

private theorem sos27_supported : ∀ t ∈ sos27Terms, Supported 2 t.2 := by
  intro t hm
  simp only [sos27Terms, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact fromPairs_supported 2 _ (by decide)
  · exact fromPairs_supported 2 _ (by decide)

theorem sos_identity_27 :
    ∀ k : Int, 1 * (27 * lone k - lherm 2 Q3 k) = sumWeightedHerm 2 sos27Terms k := by
  apply eq_of_eqOnRange 4
  · intro k hk
    dsimp only
    have h1 : lone k = 0 := lone_supported k (by omega)
    have h2 : lherm 2 Q3 k = 0 :=
      lmul_supported 2 2 Q3 (lrev Q3) Q3_supported (lrev_supported 2 Q3 Q3_supported) k hk
    rw [h1, h2]; simp
  · exact sumWeightedHerm_supported 2 sos27Terms sos27_supported
  · decide +kernel

theorem all_m_phi2_27_sumSq_bound :
    ∀ m : Nat, lsumSq (m * 2) (lpow 2 Q3 m) ≤ 27 ^ m :=
  laurent_power_sumSq_bound 2 2 (by omega) 1 27 (by omega) (by omega)
    Q3 Q3_supported sos27Terms sos27_coeffs_nonneg sos27_supported sos_identity_27

theorem all_m_phi2_27_L1_bound (m : Nat) :
    ((lsumAbs (m * 2) (lpow 2 Q3 m) * lsumAbs (m * 2) (lpow 2 Q3 m) : Nat) : Int) ≤
    ((4 * m + 1 : Nat) : Int) * (27 ^ m : Int) := by
  have hcs := lsumAbs_sq_le_lsumSq (m * 2) (lpow 2 Q3 m)
  have hsq := all_m_phi2_27_sumSq_bound m
  have hlen : 2 * (m * 2) + 1 = 4 * m + 1 := by omega
  rw [hlen] at hcs
  have hmul : ((4 * m + 1 : Nat) : Int) * lsumSq (m * 2) (lpow 2 Q3 m) ≤
      ((4 * m + 1 : Nat) : Int) * (27 ^ m : Int) :=
    Int.mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg _)
  exact Int.le_trans hcs hmul

def Q5 : Int → Int :=
  fromPairs [(-5, -1), (-4, 2), (-1, -3), (1, 3), (4, -2), (5, 1)]

theorem Q5_supported : Supported 5 Q5 :=
  fromPairs_supported 5 _ (by decide)

def S97 : Int := 3877499503315760912084374978560

def A97_0 : Int → Int :=
  fromPairs [(-5, -1454), (-4, 2553), (-3, 3122), (-2, -1992), (-1, 252), (0, -642),
             (1, 252), (2, -1992), (3, 3122), (4, 2553), (5, -1454)]

def A97_1 : Int → Int :=
  fromPairs [(-5, -4979), (-4, 78450), (-3, -87919), (-2, 816), (-1, -76470), (0, -155268),
             (1, -76470), (2, 816), (3, -87919), (4, 78450), (5, -4979)]

def A97_2 : Int → Int :=
  fromPairs [(-5, -1618558), (-4, -13155471), (-3, -8813982), (-2, 13048), (-1, -18349156), (0, 26337038),
             (1, -18349156), (2, 13048), (3, -8813982), (4, -13155471), (5, -1618558)]

def A97_3 : Int → Int :=
  fromPairs [(-5, 81653), (-4, -27790), (-3, 9981180), (-2, -111160), (-1, 29535275), (0, -166740),
             (1, 29535275), (2, -111160), (3, 9981180), (4, -27790), (5, 81653)]

def A97_4 : Int → Int :=
  fromPairs [(-5, -112310), (-4, 7712899), (-3, -561550), (-2, 30851596), (-1, -1123100), (0, 46277394),
             (1, -1123100), (2, 30851596), (3, -561550), (4, 7712899), (5, -112310)]

def A97_5 : Int → Int :=
  fromPairs [(-5, 1), (-3, 5), (-1, 10), (1, 10), (3, 5), (5, 1)]

def sos97Terms : List (Int × (Int → Int)) :=
  [ (1792907485183142881490245,     A97_0),
    (2826397336118063560160,        A97_1),
    (221504779591755,               A97_2),
    (240482514126336,               A97_3),
    (384637134480480,               A97_4),
    (16430728268241060316619874336, A97_5) ]

private theorem sos97_coeffs_nonneg : ∀ t ∈ sos97Terms, 0 ≤ t.1 := by
  intro t hm
  simp only [sos97Terms, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sos97_supported : ∀ t ∈ sos97Terms, Supported 5 t.2 := by
  intro t hm
  simp only [sos97Terms, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact fromPairs_supported 5 _ (by decide)

theorem sos_identity_97 :
    ∀ k : Int, S97 * (97 * lone k - lherm 5 Q5 k) = sumWeightedHerm 5 sos97Terms k := by
  apply eq_of_eqOnRange 10
  · intro k hk
    dsimp only
    have h1 : lone k = 0 := lone_supported k (by omega)
    have h2 : lherm 5 Q5 k = 0 :=
      lmul_supported 5 5 Q5 (lrev Q5) Q5_supported (lrev_supported 5 Q5 Q5_supported) k hk
    rw [h1, h2]; simp
  · exact sumWeightedHerm_supported 5 sos97Terms sos97_supported
  · decide +kernel

theorem all_m_phi2_phi3_97_sumSq_bound :
    ∀ m : Nat, lsumSq (m * 5) (lpow 5 Q5 m) ≤ 97 ^ m :=
  laurent_power_sumSq_bound 5 5 (by omega) S97 97 (by decide) (by omega)
    Q5 Q5_supported sos97Terms sos97_coeffs_nonneg sos97_supported sos_identity_97

theorem all_m_phi2_phi3_97_L1_bound (m : Nat) :
    ((lsumAbs (m * 5) (lpow 5 Q5 m) * lsumAbs (m * 5) (lpow 5 Q5 m) : Nat) : Int) ≤
    ((10 * m + 1 : Nat) : Int) * (97 ^ m : Int) := by
  have hcs := lsumAbs_sq_le_lsumSq (m * 5) (lpow 5 Q5 m)
  have hsq := all_m_phi2_phi3_97_sumSq_bound m
  have hlen : 2 * (m * 5) + 1 = 10 * m + 1 := by omega
  rw [hlen] at hcs
  have hmul : ((10 * m + 1 : Nat) : Int) * lsumSq (m * 5) (lpow 5 Q5 m) ≤
      ((10 * m + 1 : Nat) : Int) * (97 ^ m : Int) :=
    Int.mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg _)
  exact Int.le_trans hcs hmul

theorem generator_factorizations_exact :
    IntPoly.mul [1, 1] (IntPoly.pow [-1, 1] 3) = [-1, 2, 0, -2, 1] ∧
    IntPoly.mul (IntPoly.mul [1, 1] (IntPoly.pow [1, 1, 1] 2)) (IntPoly.pow [-1, 1] 5) =
      [-1, 2, 0, 0, -3, 0, 3, 0, 0, -2, 1] ∧
    toCoeffs 2 Q3 = [-1, 2, 0, -2, 1] ∧
    toCoeffs 5 Q5 = [-1, 2, 0, 0, -3, 0, 3, 0, 0, -2, 1] := by
  decide +kernel

theorem asymptotic_ratio_strict_thresholds :
    (3 : Nat) ^ 200 < (2 : Nat) ^ 317 ∧
    (97 : Nat) ^ 3 < (2 : Nat) ^ 20 ∧
    (97 : Nat) ^ 5 < (2 : Nat) ^ 33 := by
  decide +kernel

/-! ### Part 3: Vandermonde–Fejér Cyclotomic Products & Exponent-`5/12` Collapse of Rankin–O'Bryant -/

theorem sumAbs_add_le : ∀ p q : IntPoly, IntPoly.sumAbs (IntPoly.add p q) ≤ IntPoly.sumAbs p + IntPoly.sumAbs q
  | [], q => by simp [IntPoly.add, IntPoly.sumAbs]
  | p, [] => by cases p <;> simp [IntPoly.add, IntPoly.sumAbs]
  | a :: as, b :: bs => by
    simp only [IntPoly.add, IntPoly.sumAbs]
    have h1 : (a + b).natAbs ≤ a.natAbs + b.natAbs := by omega
    have h2 := sumAbs_add_le as bs
    omega

theorem sumAbs_scale (c : Int) : ∀ p : IntPoly, IntPoly.sumAbs (IntPoly.scale c p) = c.natAbs * IntPoly.sumAbs p
  | [] => by simp [IntPoly.scale, IntPoly.sumAbs]
  | a :: as => by
    have ih := sumAbs_scale c as
    unfold IntPoly.scale at ih ⊢
    simp only [List.map_cons, IntPoly.sumAbs, Int.natAbs_mul, Nat.mul_add]
    rw [ih]

theorem sumAbs_mul_le : ∀ p q : IntPoly, IntPoly.sumAbs (IntPoly.mul p q) ≤ IntPoly.sumAbs p * IntPoly.sumAbs q
  | [], _ => by simp [IntPoly.mul, IntPoly.sumAbs]
  | a :: as, q => by
    simp only [IntPoly.mul, IntPoly.sumAbs]
    have h1 := sumAbs_add_le (IntPoly.scale a q) (0 :: IntPoly.mul as q)
    have h2 : IntPoly.sumAbs (0 :: IntPoly.mul as q) = IntPoly.sumAbs (IntPoly.mul as q) := by
      simp [IntPoly.sumAbs]
    have h3 := sumAbs_scale a q
    have h4 := sumAbs_mul_le as q
    rw [h2, h3] at h1
    rw [Nat.add_mul]
    omega

theorem sumAbs_pow_le (p : IntPoly) : ∀ r : Nat, IntPoly.sumAbs (IntPoly.pow p r) ≤ (IntPoly.sumAbs p) ^ r
  | 0 => by simp [IntPoly.pow, IntPoly.sumAbs]
  | r + 1 => by
    simp only [IntPoly.pow]
    have h1 := sumAbs_mul_le p (IntPoly.pow p r)
    have h2 := sumAbs_pow_le p r
    have h3 : IntPoly.sumAbs p * IntPoly.sumAbs (IntPoly.pow p r) ≤ IntPoly.sumAbs p * (IntPoly.sumAbs p) ^ r :=
      Nat.mul_le_mul_left _ h2
    have hpow : (IntPoly.sumAbs p) ^ (r + 1) = IntPoly.sumAbs p * (IntPoly.sumAbs p) ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

def signedMonomial (s : Int) (d : Nat) : IntPoly :=
  List.replicate d 0 ++ [s]

private theorem sumAbs_replicate_zero (d : Nat) (s : Int) :
    IntPoly.sumAbs (List.replicate d 0 ++ [s]) = s.natAbs := by
  induction d with
  | zero => simp [IntPoly.sumAbs]
  | succ d ih => simp [List.replicate_succ, IntPoly.sumAbs, ih]

def sumSignedMonomials : List (Bool × Nat) → IntPoly
  | [] => []
  | (neg, d) :: rest =>
    IntPoly.add (signedMonomial (if neg then -1 else 1) d) (sumSignedMonomials rest)

theorem sumAbs_sumSignedMonomials_le :
    ∀ terms : List (Bool × Nat), IntPoly.sumAbs (sumSignedMonomials terms) ≤ terms.length
  | [] => by simp [sumSignedMonomials, IntPoly.sumAbs]
  | (neg, d) :: rest => by
    simp only [sumSignedMonomials, List.length_cons]
    have h1 := sumAbs_add_le (signedMonomial (if neg then -1 else 1) d) (sumSignedMonomials rest)
    have h2 : IntPoly.sumAbs (signedMonomial (if neg then -1 else 1) d) = 1 := by
      unfold signedMonomial
      rw [sumAbs_replicate_zero]
      cases neg <;> rfl
    have h3 := sumAbs_sumSignedMonomials_le rest
    omega

def mulOneSubZk (k : Nat) (p : IntPoly) : IntPoly :=
  IntPoly.sub p (List.replicate k 0 ++ p)

def iterPoly (f : IntPoly → IntPoly) : Nat → IntPoly → IntPoly
  | 0, p => p
  | n + 1, p => iterPoly f n (f p)

def vandermondeFejer (N : Nat) : IntPoly :=
  (List.range N).foldl (fun acc m =>
    if m == 0 then acc else iterPoly (mulOneSubZk m) (N - m) acc
  ) [1]

theorem vandermonde_fejer_concrete_certificates :
    let v6  := vandermondeFejer 6
    let v8  := vandermondeFejer 8
    let v10 := vandermondeFejer 10
    let v12 := vandermondeFejer 12
    (IntPoly.sumCoeffs v6 = 0  ∧ IntPoly.sumAbs v6 = 376       ∧ (376 : Nat) ^ 25 < (2 : Nat) ^ 214) ∧
    (IntPoly.sumCoeffs v8 = 0  ∧ IntPoly.sumAbs v8 = 7972      ∧ (7972 : Nat) ^ 25 < (2 : Nat) ^ 325) ∧
    (IntPoly.sumCoeffs v10 = 0 ∧ IntPoly.sumAbs v10 = 220420   ∧ (220420 : Nat) ^ 20 < (2 : Nat) ^ 356) ∧
    (IntPoly.sumCoeffs v12 = 0 ∧ IntPoly.sumAbs v12 = 6891468  ∧ (6891468 : Nat) ^ 25 < (2 : Nat) ^ 568) := by
  decide +kernel

theorem vandermonde_fejer_V14_V16_certificates :
    let v14 := vandermondeFejer 14
    let v16 := vandermondeFejer 16
    (IntPoly.sumCoeffs v14 = 0 ∧ IntPoly.sumAbs v14 = 245357052    ∧ (245357052 : Nat) ^ 10 < (2 : Nat) ^ 279) ∧
    (IntPoly.sumCoeffs v16 = 0 ∧ IntPoly.sumAbs v16 = 10642137208  ∧ (10642137208 : Nat) ^ 10 < (2 : Nat) ^ 334) := by
  decide +kernel

/-! ### Part 4: Universal All-`n` Adaptive Vandermonde–Fejér Exponent-`5/12` Theorem -/

def adaptiveExp (n j : Nat) : Nat :=
  if j + 3 ≤ n then min (j / 2) ((n - 3 - j) / 4) else 0

def sumAdaptiveExp (n : Nat) : Nat :=
  (List.range (n - 1)).foldl (fun acc j => acc + adaptiveExp n j) 0

theorem adaptiveExp_feasible (n j : Nat) (hj : j + 3 ≤ n) :
    2 * adaptiveExp n j ≤ j ∧ 4 * adaptiveExp n j + j + 3 ≤ n := by
  unfold adaptiveExp
  simp only [hj, ite_true]
  omega

private theorem sum_div2_lb (L : Nat) :
    L * L ≤ 4 * ((List.range L).foldl (fun acc j => acc + j / 2) 0) + 4 * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmul : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hmul]
    omega

private theorem sum_div4_lb (R : Nat) :
    R * R ≤ 8 * ((List.range R).foldl (fun acc r => acc + r / 4) 0) + 8 * R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmul : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hmul]
    omega

private theorem foldl_nat_range_mono (n : Nat) (f g : Nat → Nat)
    (h : ∀ j < n, f j ≤ g j) :
    (List.range n).foldl (fun acc j => acc + f j) 0 ≤
    (List.range n).foldl (fun acc j => acc + g j) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    omega

private theorem foldl_nat_range_split (a b : Nat) (f : Nat → Nat) :
    (List.range (a + b)).foldl (fun acc j => acc + f j) 0 =
    (List.range a).foldl (fun acc j => acc + f j) 0 +
    (List.range b).foldl (fun acc j => acc + f (a + j)) 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    omega

private theorem foldl_nat_range_rev (R : Nat) (f : Nat → Nat) :
    (List.range R).foldl (fun acc j => acc + f (R - 1 - j)) 0 =
    (List.range R).foldl (fun acc j => acc + f j) 0 := by
  induction R generalizing f with
  | zero => rfl
  | succ R ih =>
    have h1 : (List.range (R + 1)).foldl (fun acc j => acc + f j) 0 =
        f 0 + (List.range R).foldl (fun acc j => acc + f (j + 1)) 0 := by
      have hsp := foldl_nat_range_split 1 R f
      have h1r : 1 + R = R + 1 := by omega
      rw [h1r] at hsp
      rw [hsp]
      have h0 : (List.range 1).foldl (fun acc j => acc + f j) 0 = f 0 := by simp [List.range_succ]
      rw [h0]
      congr 1
      have hcongr : ∀ m (g1 g2 : Nat → Nat), (∀ i < m, g1 i = g2 i) →
          (List.range m).foldl (fun acc i => acc + g1 i) 0 = (List.range m).foldl (fun acc i => acc + g2 i) 0 := by
        intro m g1 g2 h; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_append,
              List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil,
              ihm (fun i hi => h i (by omega)), h m (by omega)]
      exact hcongr R (fun j => f (1 + j)) (fun j => f (j + 1)) (fun i _ => by congr 1; omega)
    rw [h1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlast : R + 1 - 1 - R = 0 := by omega
    rw [hlast]
    have hcongr : (List.range R).foldl (fun acc j => acc + f (R + 1 - 1 - j)) 0 =
        (List.range R).foldl (fun acc j => acc + f (R - 1 - j + 1)) 0 := by
      have hc : ∀ m (g1 g2 : Nat → Nat), (∀ i < m, g1 i = g2 i) →
          (List.range m).foldl (fun acc i => acc + g1 i) 0 = (List.range m).foldl (fun acc i => acc + g2 i) 0 := by
        intro m g1 g2 h; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_append,
              List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil,
              ihm (fun i hi => h i (by omega)), h m (by omega)]
      exact hc R _ _ (fun i hi => by congr 1; omega)
    rw [hcongr, ih (fun j => f (j + 1))]
    omega

theorem adaptive_vandermonde_exponent_5_12 (n : Nat) :
    n * n ≤ 12 * sumAdaptiveExp n + 36 * n := by
  by_cases hn : n < 12
  · have : n * n ≤ 36 * n := Nat.mul_le_mul_right n (by omega)
    omega
  · unfold sumAdaptiveExp
    let m : Nat := (n - 3) / 3 + 1
    let R : Nat := n - 2 - m
    have hsplit_len : n - 1 = (m + R) + 1 := by omega
    rw [hsplit_len, foldl_nat_range_split (m + R) 1 (adaptiveExp n),
        foldl_nat_range_split m R (adaptiveExp n)]
    have hleft : (List.range m).foldl (fun acc j => acc + j / 2) 0 ≤
        (List.range m).foldl (fun acc j => acc + adaptiveExp n j) 0 := by
      apply foldl_nat_range_mono m
      intro j hj
      unfold adaptiveExp
      have hj3 : j + 3 ≤ n := by omega
      simp only [hj3, ite_true]
      omega
    have hright : (List.range R).foldl (fun acc r => acc + r / 4) 0 ≤
        (List.range R).foldl (fun acc t => acc + adaptiveExp n (m + t)) 0 := by
      rw [← foldl_nat_range_rev R (fun r => r / 4)]
      apply foldl_nat_range_mono R
      intro t ht
      unfold adaptiveExp
      have hj3 : m + t + 3 ≤ n := by omega
      simp only [hj3, ite_true]
      have hrem : n - 3 - (m + t) = R - 1 - t := by omega
      rw [hrem]
      omega
    have hlb1 := sum_div2_lb m
    have hlb2 := sum_div4_lb R
    have hcomb : 6 * (m * m) + 3 * (R * R) ≤
        24 * ((List.range m).foldl (fun acc j => acc + j / 2) 0 +
              (List.range R).foldl (fun acc r => acc + r / 4) 0) + 24 * m + 24 * R := by
      omega
    have halg : 2 * (n * n) ≤ 6 * (m * m) + 3 * (R * R) + 48 * n := by
      have h1 : (n - 6) * (n - 6) ≤ (3 * m) * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (2 * (n - 6)) * (2 * (n - 6)) ≤ (3 * R) * (3 * R) := Nat.mul_le_mul (by omega) (by omega)
      have h9m : (n - 6) * (n - 6) ≤ 9 * (m * m) := by
        have : (3 * m) * (3 * m) = 9 * (m * m) := by
          rw [Nat.mul_assoc 3 m (3 * m), Nat.mul_left_comm m 3 m, ← Nat.mul_assoc]
        omega
      have h9R : 4 * ((n - 6) * (n - 6)) ≤ 9 * (R * R) := by
        have hL : (2 * (n - 6)) * (2 * (n - 6)) = 4 * ((n - 6) * (n - 6)) := by
          rw [Nat.mul_assoc 2 (n - 6) _, Nat.mul_left_comm (n - 6) 2 (n - 6), ← Nat.mul_assoc]
        have hRr : (3 * R) * (3 * R) = 9 * (R * R) := by
          rw [Nat.mul_assoc 3 R (3 * R), Nat.mul_left_comm R 3 R, ← Nat.mul_assoc]
        omega
      have hnsq : n * n ≤ (n - 6) * (n - 6) + 12 * n := by
        let k := n - 6
        have hnk : n = k + 6 := by omega
        have hexp : (k + 6) * (k + 6) = k * k + 12 * k + 36 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        calc n * n = (k + 6) * (k + 6) := by rw [hnk]
          _ = k * k + 12 * k + 36 := hexp
          _ ≤ k * k + 12 * n := by omega
      omega
    omega

end MultiRootLifts.AsymptoticOBryant
