/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 1 (`MultiRootLifts/RatLog.lean`)
Exact normalized rational arithmetic (`QRat`), rigorous `atanh`-series rational
`log2` enclosures, discrete Cauchy–Schwarz on `List Int`, and function-based
finite-support Laurent polynomial algebra culminating in the universal all-`m`
Hermitian SOS transfer theorem `laurent_power_sumSq_bound`.

Zero Mathlib, zero floats, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace MultiRootLifts

/-! ### Part 1: Exact Normalized Rational Numbers (`QRat`) -/

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace QRat

def ofInt (n : Int) : QRat := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩

def mkNorm (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩
  else
    ⟨n, d, hd⟩

def frac (n : Int) (d : Nat) : QRat :=
  if h : 0 < d then mkNorm n d h else ofInt 0

def add (a b : QRat) : QRat :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : QRat) : QRat :=
  if h : a.num > 0 then
    mkNorm (a.den : Int) a.num.natAbs (by omega)
  else if h2 : a.num < 0 then
    mkNorm (-(a.den : Int)) a.num.natAbs (by omega)
  else
    ofInt 0

def div (a b : QRat) : QRat := mul a (inv b)

def leBool (a b : QRat) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def ltBool (a b : QRat) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def pow (a : QRat) : Nat → QRat
  | 0 => ofNat 1
  | n + 1 => mul a (pow a n)

instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : Neg QRat := ⟨neg⟩
instance : Div QRat := ⟨div⟩

/-! ### Part 2: Rigorous `atanh`-Series Rational `log2` Enclosures -/

def lnBoundsAux (v v2 vpow : QRat) (k : Nat) (acc : QRat) : Nat → QRat × QRat
  | 0 =>
    let denom := mul (ofNat (2 * k + 1)) (sub (ofNat 1) v2)
    let rem := div (mul (ofNat 2) vpow) denom
    (acc, add acc rem)
  | fuel + 1 =>
    let term := div (mul (ofNat 2) vpow) (ofNat (2 * k + 1))
    lnBoundsAux v v2 (mul vpow v2) (k + 1) (add acc term) fuel

def lnBounds (x : QRat) (terms : Nat := 14) : QRat × QRat :=
  let v := div (sub x (ofNat 1)) (add x (ofNat 1))
  let v2 := mul v v
  lnBoundsAux v v2 v 0 (ofNat 0) terms

def normPow2Aux (x : QRat) (j : Nat) : Nat → Nat × QRat
  | 0 => (j, x)
  | fuel + 1 =>
    if ltBool x (ofNat 2) then (j, x)
    else normPow2Aux (div x (ofNat 2)) (j + 1) fuel

def log2InvBounds (rho : QRat) (terms : Nat := 14) : QRat × QRat :=
  let x := inv rho
  let (j, xm) := normPow2Aux x 0 512
  let (lnLo, lnHi) := lnBounds xm terms
  let (ln2Lo, ln2Hi) := lnBounds (ofNat 2) terms
  (add (ofNat j) (div lnLo ln2Hi), add (ofNat j) (div lnHi ln2Lo))

def rankinProdBounds (rhos : List QRat) (gamma : QRat) (terms : Nat := 14) : QRat × QRat :=
  let n := rhos.length + 1
  let pre := mul (ofNat (2 ^ (n - 1) * n ^ n)) gamma
  rhos.foldl (fun (accLo, accHi) r =>
    let (l, h) := log2InvBounds r terms
    (mul accLo l, mul accHi h)) (pre, pre)

def isStrictRankinBeat (rhosOurs : List QRat) (gOurs : QRat)
    (rhosRef : List QRat) (gRef : QRat) (terms : Nat := 12) : Bool :=
  let (_, hiOurs) := rankinProdBounds rhosOurs gOurs terms
  let (loRef, _) := rankinProdBounds rhosRef gRef terms
  ltBool hiOurs loRef

end QRat

/-! ### Part 3: Exact Integer Polynomials & Discrete Cauchy–Schwarz -/

abbrev IntPoly := List Int

namespace IntPoly

def coeff (p : IntPoly) (i : Nat) : Int :=
  match p, i with
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => coeff cs i

def add : IntPoly → IntPoly → IntPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

def neg (p : IntPoly) : IntPoly := p.map (fun c => -c)
def sub (p q : IntPoly) : IntPoly := add p (neg q)
def scale (k : Int) (p : IntPoly) : IntPoly := p.map (fun c => k * c)

def mul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

def pow (p : IntPoly) : Nat → IntPoly
  | 0 => [1]
  | n + 1 => mul p (pow p n)

def sumAbs : IntPoly → Nat
  | [] => 0
  | c :: cs => c.natAbs + sumAbs cs

def sumSq : IntPoly → Nat
  | [] => 0
  | c :: cs => c.natAbs * c.natAbs + sumSq cs

def halfL1 (p : IntPoly) : Nat := sumAbs p / 2

def sumCoeffs : IntPoly → Int
  | [] => 0
  | c :: cs => c + sumCoeffs cs

def mulZm1 (p : IntPoly) (m : Nat) : IntPoly :=
  add (neg p) (List.replicate m 0 ++ p)

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem cs_step (a s k q : Nat) (ih : s * s ≤ k * q) :
    (a + s) * (a + s) ≤ (k + 1) * (a * a + q) := by
  by_cases hk : k = 0
  · subst hk
    have hs : s = 0 := by
      rcases s with _ | s'
      · rfl
      · exfalso
        have : (s' + 1) * (s' + 1) > 0 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
    subst hs
    simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hmul : k * (2 * a * s) ≤ k * (k * (a * a) + q) := by
      have hsq_int : 0 ≤ (((k * a : Nat) : Int) - (s : Int)) * (((k * a : Nat) : Int) - (s : Int)) :=
        int_mul_self_nonneg _
      have hexp : (((k * a : Nat) : Int) - (s : Int)) * (((k * a : Nat) : Int) - (s : Int)) =
          ((k * a : Nat) : Int) * ((k * a : Nat) : Int) -
          2 * (((k * a : Nat) : Int) * (s : Int)) + (s : Int) * (s : Int) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (s : Int) ((k * a : Nat) : Int)]
        omega
      have h3 : 2 * (((k * a : Nat) : Int) * (s : Int)) ≤
          ((k * a : Nat) : Int) * ((k * a : Nat) : Int) + (s : Int) * (s : Int) := by omega
      have h2 : 2 * ((k * a) * s) ≤ (k * a) * (k * a) + s * s := by
        have hcast : (((2 * ((k * a) * s) : Nat) : Int)) ≤
            ((((k * a) * (k * a) + s * s : Nat) : Int)) := by
          simpa [Int.natCast_add, Int.natCast_mul] using h3
        exact Int.ofNat_le.mp hcast
      have hka : (k * a) * (k * a) = k * (k * (a * a)) := by
        rw [Nat.mul_assoc k a (k * a), Nat.mul_left_comm a k a, ← Nat.mul_assoc]
      have h2k : 2 * ((k * a) * s) = k * (2 * a * s) := by
        rw [← Nat.mul_assoc 2 (k * a) s, Nat.mul_left_comm 2 k a, Nat.mul_assoc k (2 * a) s]
      rw [h2k, hka] at h2
      rw [Nat.mul_add]
      exact Nat.le_trans h2 (Nat.add_le_add_left ih _)
    have h2as : 2 * a * s ≤ k * (a * a) + q := Nat.le_of_mul_le_mul_left hmul hk_pos
    have hL : (a + s) * (a + s) = a * a + 2 * a * s + s * s := by
      have h2a : 2 * a * s = a * s + a * s := by rw [Nat.two_mul, Nat.add_mul]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm s a, h2a]
      omega
    have hR : (k + 1) * (a * a + q) = a * a + (k * (a * a) + q) + k * q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    rw [hL, hR]
    omega

/-- Discrete Cauchy–Schwarz on `List Int`: `(∑ |cᵢ|)² ≤ length(p) · (∑ cᵢ²)`. -/
theorem sum_abs_sq_le_len_mul_sum_sq :
    ∀ p : IntPoly, sumAbs p * sumAbs p ≤ p.length * sumSq p
  | [] => by simp [sumAbs, sumSq]
  | c :: cs => by
    simp only [sumAbs, sumSq, List.length_cons]
    exact cs_step c.natAbs (sumAbs cs) cs.length (sumSq cs) (sum_abs_sq_le_len_mul_sum_sq cs)

end IntPoly

/-! ### Part 4: Function-Based Finite-Support Laurent Polynomials & All-`m` Hermitian SOS Transfer -/

def Supported (B : Nat) (f : Int → Int) : Prop :=
  ∀ k : Int, (B : Int) < k.natAbs → f k = 0

def sumSym (B : Nat) (g : Int → Int) : Int :=
  (List.range (2 * B + 1)).foldl (fun (acc : Int) (idx : Nat) => acc + g ((idx : Int) - (B : Int))) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

theorem sumSym_add (B : Nat) (f g : Int → Int) :
    sumSym B (fun j => f j + g j) = sumSym B f + sumSym B g := by
  unfold sumSym
  suffices ∀ (l : List Nat),
      l.foldl (fun (acc : Int) (idx : Nat) => acc + (f ((idx : Int) - B) + g ((idx : Int) - B))) 0 =
      l.foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B)) 0 +
      l.foldl (fun (acc : Int) (idx : Nat) => acc + g ((idx : Int) - B)) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (fun (idx : Nat) => f ((idx : Int) - B) + g ((idx : Int) - B)),
        foldl_add_shift xs (fun (idx : Nat) => f ((idx : Int) - B)),
        foldl_add_shift xs (fun (idx : Nat) => g ((idx : Int) - B)), ih]
    omega

theorem sumSym_scale (B : Nat) (c : Int) (f : Int → Int) :
    sumSym B (fun j => c * f j) = c * sumSym B f := by
  unfold sumSym
  suffices ∀ (l : List Nat),
      l.foldl (fun (acc : Int) (idx : Nat) => acc + c * f ((idx : Int) - B)) 0 =
      c * l.foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B)) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (fun (idx : Nat) => c * f ((idx : Int) - B)),
        foldl_add_shift xs (fun (idx : Nat) => f ((idx : Int) - B)), ih, Int.mul_add]

theorem sumSym_nonneg (B : Nat) (f : Int → Int) (hf : ∀ j, 0 ≤ f j) :
    0 ≤ sumSym B f := by
  unfold sumSym
  suffices ∀ (l : List Nat), 0 ≤ l.foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B)) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (fun (idx : Nat) => f ((idx : Int) - B))]
    have hx := hf ((x : Int) - B)
    omega

theorem sumSym_eq_of_eq (B : Nat) (f g : Int → Int)
    (h : ∀ j : Int, (j.natAbs : Int) ≤ B → f j = g j) :
    sumSym B f = sumSym B g := by
  unfold sumSym
  suffices ∀ (l : List Nat), (∀ idx ∈ l, idx ≤ 2 * B) →
      l.foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B)) 0 =
      l.foldl (fun (acc : Int) (idx : Nat) => acc + g ((idx : Int) - B)) 0 by
    apply this
    intro idx hmem
    have hlt := List.mem_range.mp hmem
    omega
  intro l hl
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (fun (idx : Nat) => f ((idx : Int) - B)),
        foldl_add_shift xs (fun (idx : Nat) => g ((idx : Int) - B))]
    have hx : x ≤ 2 * B := hl x (List.Mem.head xs)
    have hfx : f ((x : Int) - B) = g ((x : Int) - B) := h _ (by omega)
    have hxs : ∀ idx ∈ xs, idx ≤ 2 * B := fun idx hm => hl idx (List.Mem.tail x hm)
    rw [hfx, ih hxs]

theorem sumSym_swap (B1 B2 : Nat) (F : Int → Int → Int) :
    sumSym B1 (fun i => sumSym B2 (fun j => F i j)) =
    sumSym B2 (fun j => sumSym B1 (fun i => F i j)) := by
  unfold sumSym
  suffices ∀ (l1 : List Nat),
      l1.foldl (fun (acc : Int) (i : Nat) => acc + (List.range (2 * B2 + 1)).foldl
        (fun (acc2 : Int) (j : Nat) => acc2 + F ((i : Int) - B1) ((j : Int) - B2)) 0) 0 =
      (List.range (2 * B2 + 1)).foldl (fun (acc2 : Int) (j : Nat) => acc2 + l1.foldl
        (fun (acc : Int) (i : Nat) => acc + F ((i : Int) - B1) ((j : Int) - B2)) 0) 0 from this _
  intro l1
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    suffices ∀ (l2 : List Nat), l2.foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 from (this _).symm
    intro l2
    induction l2 with
    | nil => rfl
    | cons _ ys ihy =>
      simp only [List.foldl_cons, Int.zero_add]
      exact ihy
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (fun (i : Nat) => (List.range (2 * B2 + 1)).foldl
          (fun (acc2 : Int) (j : Nat) => acc2 + F ((i : Int) - B1) ((j : Int) - B2)) 0), ih]
    have hcomb := sumSym_add B2 (fun j => F ((x : Int) - B1) j)
      (fun j => xs.foldl (fun (acc : Int) (i : Nat) => acc + F ((i : Int) - B1) j) 0)
    unfold sumSym at hcomb
    rw [← hcomb]
    congr 1
    funext acc (j : Nat)
    congr 1
    rw [foldl_add_shift xs (fun (i : Nat) => F ((i : Int) - B1) ((j : Int) - B2))]

private theorem sumSym_zero_range (l : List Nat) (f : Int → Int) (B : Nat)
    (h : ∀ idx ∈ l, f ((idx : Int) - B) = 0) :
    l.foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add, h x (List.Mem.head xs)]
    exact ih (fun idx hm => h idx (List.Mem.tail x hm))

private theorem list_range_shift (a b : Nat) (g : Nat → Int) :
    (List.range (a + b)).foldl (fun (acc : Int) (idx : Nat) => acc + g idx) 0 =
    (List.range a).foldl (fun (acc : Int) (idx : Nat) => acc + g idx) 0 +
    (List.range b).foldl (fun (acc : Int) (idx : Nat) => acc + g (a + idx)) 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    omega

theorem sumSym_widen (B B' : Nat) (hBB : B ≤ B') (f : Int → Int) (hf : Supported B f) :
    sumSym B f = sumSym B' f := by
  unfold sumSym
  let d := B' - B
  have hlen : 2 * B' + 1 = d + ((2 * B + 1) + d) := by omega
  rw [hlen,
      list_range_shift d ((2 * B + 1) + d) (fun idx => f ((idx : Int) - B')),
      list_range_shift (2 * B + 1) d (fun idx => f (((d + idx : Nat) : Int) - B'))]
  have h1 : (List.range d).foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B')) 0 = 0 := by
    apply sumSym_zero_range _ f B'
    intro idx hmem
    have hlt := List.mem_range.mp hmem
    exact hf _ (by omega)
  have h3 : (List.range d).foldl
      (fun (acc : Int) (idx : Nat) => acc + f (((d + (2 * B + 1 + idx) : Nat) : Int) - B')) 0 = 0 := by
    suffices ∀ l : List Nat, (∀ idx ∈ l, f (((d + (2 * B + 1 + idx) : Nat) : Int) - B') = 0) →
        l.foldl (fun (acc : Int) (idx : Nat) => acc + f (((d + (2 * B + 1 + idx) : Nat) : Int) - B')) 0 = 0 by
      apply this
      intro idx hmem
      have hlt := List.mem_range.mp hmem
      exact hf _ (by omega)
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add, hl x (List.Mem.head xs)]
      exact ih (fun idx hm => hl idx (List.Mem.tail x hm))
  have h2 : (List.range (2 * B + 1)).foldl
      (fun (acc : Int) (idx : Nat) => acc + f (((d + idx : Nat) : Int) - B')) 0 =
      (List.range (2 * B + 1)).foldl (fun (acc : Int) (idx : Nat) => acc + f ((idx : Int) - B)) 0 := by
    congr 1
    funext acc (idx : Nat)
    have heq : ((d + idx : Nat) : Int) - (B' : Int) = (idx : Int) - (B : Int) := by omega
    rw [heq]
  rw [h1, h2, h3]
  omega

private theorem foldl_range_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + f i) 0 =
    (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + g i) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append,
        List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem foldl_range_succ_front (n : Nat) (h : Nat → Int) :
    (List.range (n + 1)).foldl (fun (acc : Int) (i : Nat) => acc + h i) 0 =
    h 0 + (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + h (i + 1)) 0 := by
  have hsplit := list_range_shift 1 n h
  rw [Nat.add_comm 1 n] at hsplit
  rw [hsplit]
  have h1 : (List.range 1).foldl (fun (acc : Int) (i : Nat) => acc + h i) 0 = h 0 := by
    simp [List.range_succ]
  rw [h1]
  congr 1
  exact foldl_range_congr n (fun i => h (1 + i)) (fun i => h (i + 1)) (fun i _ => by rw [Nat.add_comm])

private theorem foldl_range_rev (n : Nat) (h : Nat → Int) :
    (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + h (n - 1 - i)) 0 =
    (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + h i) 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [foldl_range_succ_front n h]
    have hL : (List.range (n + 1)).foldl (fun (acc : Int) (i : Nat) => acc + h (n + 1 - 1 - i)) 0 =
        (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + h (n + 1 - 1 - i)) 0 +
          h (n + 1 - 1 - n) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hL]
    have hlast : n + 1 - 1 - n = 0 := by omega
    rw [hlast]
    have hcongr : (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + h (n + 1 - 1 - i)) 0 =
        (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + h (n - 1 - i + 1)) 0 := by
      apply foldl_range_congr n
      intro i hi
      congr 1; omega
    rw [hcongr, ih (fun i => h (i + 1))]
    omega

theorem sumSym_neg (B : Nat) (g : Int → Int) :
    sumSym B (fun j => g (-j)) = sumSym B g := by
  unfold sumSym
  have hrev := foldl_range_rev (2 * B + 1) (fun i => g ((i : Int) - B))
  rw [← hrev]
  apply foldl_range_congr (2 * B + 1)
  intro i hi
  dsimp only
  congr 1; omega

theorem sumSym_sub_shift (B S : Nat) (k : Int) (hk : (k.natAbs : Int) ≤ S)
    (g : Int → Int) (hg : Supported B g) :
    sumSym (B + S) (fun j => g (k - j)) = sumSym B g := by
  rw [← sumSym_neg (B + S) (fun j => g (k - j))]
  have heq : sumSym (B + S) (fun j => g (k - -j)) = sumSym (B + S) (fun j => g (j + k)) := by
    apply sumSym_eq_of_eq; intro j _; congr 1; omega
  rw [heq]
  unfold sumSym
  let a : Nat := ((S : Int) - k).toNat
  let c : Nat := ((S : Int) + k).toNat
  have hlen : 2 * (B + S) + 1 = a + ((2 * B + 1) + c) := by omega
  rw [hlen,
      list_range_shift a ((2 * B + 1) + c) (fun idx => g ((idx : Int) - ((B + S : Nat) : Int) + k)),
      list_range_shift (2 * B + 1) c (fun idx => g (((a + idx : Nat) : Int) - ((B + S : Nat) : Int) + k))]
  have h1 : (List.range a).foldl (fun (acc : Int) (idx : Nat) => acc + g ((idx : Int) - ((B + S : Nat) : Int) + k)) 0 = 0 := by
    have hz : (List.range a).foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 := by
      suffices ∀ l : List Nat, l.foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 from this _
      intro l; induction l with | nil => rfl | cons _ xs ih => simp only [List.foldl_cons, Int.zero_add]; exact ih
    calc (List.range a).foldl (fun (acc : Int) (idx : Nat) => acc + g ((idx : Int) - ((B + S : Nat) : Int) + k)) 0
        = (List.range a).foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 := by
          apply foldl_range_congr a
          intro i hi
          exact hg _ (by omega)
      _ = 0 := hz
  have h3 : (List.range c).foldl
      (fun (acc : Int) (idx : Nat) => acc + g (((a + (2 * B + 1 + idx) : Nat) : Int) - ((B + S : Nat) : Int) + k)) 0 = 0 := by
    have hz : (List.range c).foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 := by
      suffices ∀ l : List Nat, l.foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 from this _
      intro l; induction l with | nil => rfl | cons _ xs ih => simp only [List.foldl_cons, Int.zero_add]; exact ih
    calc (List.range c).foldl
          (fun (acc : Int) (idx : Nat) => acc + g (((a + (2 * B + 1 + idx) : Nat) : Int) - ((B + S : Nat) : Int) + k)) 0
        = (List.range c).foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 := by
          apply foldl_range_congr c
          intro i hi
          exact hg _ (by omega)
      _ = 0 := hz
  have h2 : (List.range (2 * B + 1)).foldl
      (fun (acc : Int) (idx : Nat) => acc + g (((a + idx : Nat) : Int) - ((B + S : Nat) : Int) + k)) 0 =
      (List.range (2 * B + 1)).foldl (fun (acc : Int) (idx : Nat) => acc + g ((idx : Int) - B)) 0 := by
    apply foldl_range_congr (2 * B + 1)
    intro i _
    congr 1; omega
  rw [h1, h2, h3]
  omega

def lmul (B : Nat) (f g : Int → Int) : Int → Int :=
  fun k => sumSym B (fun j => f j * g (k - j))

def lrev (f : Int → Int) : Int → Int := fun k => f (-k)

def lherm (B : Nat) (f : Int → Int) : Int → Int := lmul B f (lrev f)

def lsumSq (B : Nat) (f : Int → Int) : Int := sumSym B (fun j => f j * f j)

theorem lherm_zero_eq_lsumSq (B : Nat) (f : Int → Int) :
    lherm B f 0 = lsumSq B f := by
  unfold lherm lmul lrev lsumSq
  apply sumSym_eq_of_eq
  intro j _
  have h : -(0 - j) = j := by omega
  rw [h]

theorem lherm_zero_nonneg (B : Nat) (f : Int → Int) : 0 ≤ lherm B f 0 := by
  rw [lherm_zero_eq_lsumSq]
  exact sumSym_nonneg B (fun j => f j * f j) (fun j => IntPoly.int_mul_self_nonneg (f j))

theorem lmul_supported (B1 B2 : Nat) (f g : Int → Int)
    (_hf : Supported B1 f) (hg : Supported B2 g) :
    Supported (B1 + B2) (lmul B1 f g) := by
  intro k hk
  unfold lmul
  have hz : sumSym B1 (fun _ => (0 : Int)) = 0 := by
    unfold sumSym
    suffices ∀ l : List Nat, l.foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 from this _
    intro l; induction l with | nil => rfl | cons _ xs ih => simp only [List.foldl_cons, Int.zero_add]; exact ih
  rw [← hz]
  apply sumSym_eq_of_eq
  intro j hj
  have hgk : g (k - j) = 0 := hg (k - j) (by omega)
  rw [hgk, Int.mul_zero]

theorem lrev_supported (B : Nat) (f : Int → Int) (hf : Supported B f) :
    Supported B (lrev f) := by
  intro k hk
  exact hf (-k) (by omega)

theorem lmul_widen (B B' : Nat) (hBB : B ≤ B') (f g : Int → Int) (hf : Supported B f) :
    lmul B f g = lmul B' f g := by
  funext k
  unfold lmul
  apply sumSym_widen B B' hBB
  intro j hj
  dsimp only
  rw [hf j hj, Int.zero_mul]

theorem lmul_add_left (B : Nat) (f1 f2 g : Int → Int) :
    lmul B (fun k => f1 k + f2 k) g = fun k => lmul B f1 g k + lmul B f2 g k := by
  funext k
  unfold lmul
  rw [← sumSym_add]
  apply sumSym_eq_of_eq
  intro j _
  exact Int.add_mul (f1 j) (f2 j) (g (k - j))

theorem lmul_add_right (B : Nat) (f g1 g2 : Int → Int) :
    lmul B f (fun k => g1 k + g2 k) = fun k => lmul B f g1 k + lmul B f g2 k := by
  funext k
  unfold lmul
  rw [← sumSym_add]
  apply sumSym_eq_of_eq
  intro j _
  exact Int.mul_add (f j) (g1 (k - j)) (g2 (k - j))

theorem lmul_scale_left (B : Nat) (c : Int) (f g : Int → Int) :
    lmul B (fun k => c * f k) g = fun k => c * lmul B f g k := by
  funext k
  unfold lmul
  rw [← sumSym_scale]
  apply sumSym_eq_of_eq
  intro j _
  exact Int.mul_assoc c (f j) (g (k - j))

theorem lmul_scale_right (B : Nat) (c : Int) (f g : Int → Int) :
    lmul B f (fun k => c * g k) = fun k => c * lmul B f g k := by
  funext k
  unfold lmul
  rw [← sumSym_scale]
  apply sumSym_eq_of_eq
  intro j _
  rw [Int.mul_left_comm]

theorem lmul_comm (B1 B2 : Nat) (f g : Int → Int)
    (hf : Supported B1 f) (hg : Supported B2 g) :
    lmul B1 f g = lmul B2 g f := by
  funext k
  by_cases hk : (B1 + B2 : Int) < k.natAbs
  · rw [lmul_supported B1 B2 f g hf hg k hk]
    have hk' : (B2 + B1 : Int) < k.natAbs := by omega
    rw [lmul_supported B2 B1 g f hg hf k hk']
  · have hk_le : (k.natAbs : Int) ≤ B1 + B2 := by omega
    unfold lmul
    have h1 := sumSym_widen B1 (B2 + (B1 + B2)) (by omega)
      (fun j => f j * g (k - j)) (fun j hj => by dsimp only; rw [hf j hj, Int.zero_mul])
    rw [h1]
    have h2 : sumSym (B2 + (B1 + B2)) (fun j => f j * g (k - j)) =
        sumSym (B2 + (B1 + B2)) (fun j => g (k - j) * f (k - (k - j))) := by
      apply sumSym_eq_of_eq; intro j _
      have hkk : k - (k - j) = j := by omega
      rw [hkk, Int.mul_comm]
    rw [h2]
    exact sumSym_sub_shift B2 (B1 + B2) k hk_le (fun u => g u * f (k - u))
      (fun u hu => by dsimp only; rw [hg u hu, Int.zero_mul])

theorem lrev_lmul (B1 B2 : Nat) (f g : Int → Int)
    (_hf : Supported B1 f) (_hg : Supported B2 g) :
    lrev (lmul B1 f g) = lmul B1 (lrev f) (lrev g) := by
  funext k
  unfold lrev lmul
  rw [← sumSym_neg B1]
  apply sumSym_eq_of_eq
  intro j _
  have h : -k - -j = -(k - j) := by omega
  rw [h]

theorem lmul_assoc (B1 B2 B3 : Nat) (f g h : Int → Int)
    (_hf : Supported B1 f) (hg : Supported B2 g) (_hh : Supported B3 h) :
    lmul (B1 + B2) (lmul B1 f g) h = lmul B1 f (lmul B2 g h) := by
  funext k
  unfold lmul
  have hL : sumSym (B1 + B2) (fun u => sumSym B1 (fun i => f i * g (u - i)) * h (k - u)) =
      sumSym (B1 + B2) (fun u => sumSym B1 (fun i => f i * g (u - i) * h (k - u))) := by
    apply sumSym_eq_of_eq; intro u _
    rw [Int.mul_comm, ← sumSym_scale]
    apply sumSym_eq_of_eq; intro i _; rw [Int.mul_comm]
  rw [hL, sumSym_swap (B1 + B2) B1]
  apply sumSym_eq_of_eq
  intro i hi
  rw [← sumSym_scale B2 (f i)]
  have hinner : sumSym (B1 + B2) (fun u => f i * g (u - i) * h (k - u)) =
      sumSym (B2 + B1) (fun u => f i * (g (u - i) * h (k - u))) := by
    have hcomm : B1 + B2 = B2 + B1 := Nat.add_comm B1 B2
    rw [hcomm]
    apply sumSym_eq_of_eq; intro u _; exact Int.mul_assoc _ _ _
  rw [hinner]
  have hshift := sumSym_sub_shift B2 B1 i (by omega)
    (fun j => f i * (g (-j) * h (k - i + j)))
    (fun j hj => by dsimp only; rw [hg (-j) (by omega), Int.zero_mul, Int.mul_zero])
  have hneg := sumSym_neg B2 (fun j => f i * (g j * h (k - i - j)))
  rw [← hneg]
  have hmatch1 : sumSym B2 (fun j => f i * (g (-j) * h (k - i - -j))) =
      sumSym B2 (fun j => f i * (g (-j) * h (k - i + j))) := by
    apply sumSym_eq_of_eq; intro j _; congr 2; congr 1; omega
  rw [hmatch1, ← hshift]
  apply sumSym_eq_of_eq
  intro u _
  have ha : -(i - u) = u - i := by omega
  have hb : k - i + (i - u) = k - u := by omega
  rw [ha, hb]

def lone : Int → Int := fun k => if k = 0 then 1 else 0

theorem lone_supported : Supported 0 lone := by
  intro k hk
  unfold lone
  have hne : k ≠ 0 := by omega
  simp [hne]

theorem lmul_lone_right (B : Nat) (f : Int → Int) (hf : Supported B f) :
    lmul B f lone = f := by
  funext k
  unfold lmul lone
  by_cases hk : (B : Int) < k.natAbs
  · rw [hf k hk]
    have hz : sumSym B (fun _ => (0 : Int)) = 0 := by
      unfold sumSym
      suffices ∀ l : List Nat, l.foldl (fun (acc : Int) (_ : Nat) => acc + (0 : Int)) 0 = 0 from this _
      intro l; induction l with | nil => rfl | cons _ xs ih => simp only [List.foldl_cons, Int.zero_add]; exact ih
    calc sumSym B (fun j => f j * (if k - j = 0 then 1 else 0))
        = sumSym B (fun _ => (0 : Int)) := by
          apply sumSym_eq_of_eq; intro j hj
          have hne : k - j ≠ 0 := by omega
          simp [hne]
      _ = 0 := hz
  · have hk_le : (k.natAbs : Int) ≤ B := by omega
    have h1 : sumSym B (fun j => f j * (if k - j = 0 then 1 else 0)) =
        sumSym (0 + B) (fun j => (fun u => if u = 0 then f k else 0) (k - j)) := by
      have h0B : 0 + B = B := Nat.zero_add B
      rw [h0B]
      apply sumSym_eq_of_eq; intro j _
      dsimp only
      by_cases hkj : k - j = 0
      · have hjk : j = k := by omega
        simp [hjk]
      · simp [hkj]
    rw [h1]
    have hsup0 : Supported 0 (fun u => if u = 0 then f k else 0) := by
      intro u hu
      have hne : u ≠ 0 := by omega
      simp [hne]
    rw [sumSym_sub_shift 0 B k hk_le _ hsup0]
    simp [sumSym]

def lpow (d : Nat) (Q : Int → Int) : Nat → Int → Int
  | 0 => lone
  | m + 1 => lmul d Q (lpow d Q m)

theorem lpow_supported (d : Nat) (Q : Int → Int) (hQ : Supported d Q) :
    ∀ m : Nat, Supported (m * d) (lpow d Q m)
  | 0 => by
    simp only [Nat.zero_mul, lpow]
    exact lone_supported
  | m + 1 => by
    have h := lmul_supported d (m * d) Q (lpow d Q m) hQ (lpow_supported d Q hQ m)
    have hmul : d + m * d = (m + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul] at h
    exact h

theorem lherm_lmul (B1 B2 : Nat) (f g : Int → Int)
    (hf : Supported B1 f) (hg : Supported B2 g) :
    lherm (B1 + B2) (lmul B1 f g) = lmul (B1 + B1) (lherm B1 f) (lherm B2 g) := by
  unfold lherm
  rw [lrev_lmul B1 B2 f g hf hg]
  have hrf := lrev_supported B1 f hf
  have hrg := lrev_supported B2 g hg
  have h1 := lmul_assoc B1 B2 (B1 + B2) f g (lmul B1 (lrev f) (lrev g)) hf hg (lmul_supported B1 B2 _ _ hrf hrg)
  rw [h1]
  have h2 := lmul_comm B2 (B1 + B2) g (lmul B1 (lrev f) (lrev g)) hg (lmul_supported B1 B2 _ _ hrf hrg)
  rw [h2]
  have h3 := lmul_assoc B1 B2 B2 (lrev f) (lrev g) g hrf hrg hg
  rw [h3]
  have h4 := lmul_comm B2 B2 (lrev g) g hrg hg
  rw [h4]
  have h5 := lmul_assoc B1 B1 (B2 + B2) f (lrev f) (lmul B2 g (lrev g)) hf hrf (lmul_supported B2 B2 _ _ hg hrg)
  rw [← h5]

def sumWeightedHerm (B : Nat) (terms : List (Int × (Int → Int))) (k : Int) : Int :=
  terms.foldl (fun acc t => acc + t.1 * lherm B t.2 k) 0

private theorem sumWeightedHerm_nonneg_at_zero (B : Nat) (terms : List (Int × (Int → Int)))
    (hc : ∀ t ∈ terms, 0 ≤ t.1) :
    0 ≤ sumWeightedHerm B terms 0 := by
  unfold sumWeightedHerm
  induction terms with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift xs (fun t => t.1 * lherm B t.2 0)]
    have hx0 : 0 ≤ x.1 := hc x (List.Mem.head xs)
    have hxh : 0 ≤ lherm B x.2 0 := lherm_zero_nonneg B x.2
    have hmul : 0 ≤ x.1 * lherm B x.2 0 := Int.mul_nonneg hx0 hxh
    have hrest := ih (fun t hm => hc t (List.Mem.tail x hm))
    omega

private theorem lmul_sumWeightedHerm_left (B1 B2 : Nat)
    (terms : List (Int × (Int → Int))) (g : Int → Int)
    (ht : ∀ t ∈ terms, Supported B1 t.2) (hg : Supported B2 g) :
    lmul (B1 + B1) (sumWeightedHerm B1 terms) (lherm B2 g) 0 =
    sumWeightedHerm (B1 + B2) (terms.map (fun t => (t.1, lmul B1 t.2 g))) 0 := by
  induction terms with
  | nil =>
    simp only [List.map_nil, sumWeightedHerm, List.foldl_nil]
    unfold lmul sumSym
    suffices ∀ l : List Nat,
        l.foldl (fun (acc : Int) (idx : Nat) => acc + 0 * lherm B2 g (0 - ((idx : Int) - ↑(B1 + B1)))) 0 = 0 from this _
    intro l; induction l with
    | nil => rfl
    | cons _ xs ih =>
      rw [List.foldl_cons, Int.zero_mul, Int.zero_add]
      exact ih
  | cons x xs ih =>
    have hx_sup : Supported B1 x.2 := ht x (List.Mem.head xs)
    have hxs_sup : ∀ t ∈ xs, Supported B1 t.2 := fun t hm => ht t (List.Mem.tail x hm)
    have hsplit : sumWeightedHerm B1 (x :: xs) =
        fun k => x.1 * lherm B1 x.2 k + sumWeightedHerm B1 xs k := by
      funext k
      unfold sumWeightedHerm
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift xs (fun t => t.1 * lherm B1 t.2 k)]
    rw [hsplit, lmul_add_left, lmul_scale_left]
    dsimp only
    have hstep := congrFun (lherm_lmul B1 B2 x.2 g hx_sup hg) 0
    rw [← hstep, ih hxs_sup]
    unfold sumWeightedHerm
    simp only [List.map_cons, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (xs.map (fun t => (t.1, lmul B1 t.2 g))) (fun t => t.1 * lherm (B1 + B2) t.2 0) (x.1 * lherm (B1 + B2) (lmul B1 x.2 g) 0)]

/-- **MASTER ALL-`m` HERMITIAN SOS TRANSFER THEOREM (`laurent_power_sumSq_bound`)**:
    For EVERY natural number `m : Nat`, `lsumSq (m * d) (lpow d Q m) ≤ M ^ m`. -/
theorem laurent_power_sumSq_bound
    (d B : Nat) (hdB : d ≤ B) (S M : Int) (hS : 0 < S) (hM : 0 ≤ M)
    (Q : Int → Int) (hQ : Supported d Q)
    (terms : List (Int × (Int → Int)))
    (hc : ∀ t ∈ terms, 0 ≤ t.1)
    (ht : ∀ t ∈ terms, Supported B t.2)
    (hsos : ∀ k : Int, S * (M * lone k - lherm d Q k) = sumWeightedHerm B terms k) :
    ∀ m : Nat, lsumSq (m * d) (lpow d Q m) ≤ M ^ m := by
  suffices hmain : ∀ m : Nat, 0 ≤ S * (M ^ m - lherm (m * d) (lpow d Q m) 0) by
    intro m
    have hm := hmain m
    rw [lherm_zero_eq_lsumSq] at hm
    by_cases hle : lsumSq (m * d) (lpow d Q m) ≤ M ^ m
    · exact hle
    · exfalso
      have hneg : M ^ m - lsumSq (m * d) (lpow d Q m) < 0 := by omega
      have hprod : S * (M ^ m - lsumSq (m * d) (lpow d Q m)) < 0 :=
        Int.mul_neg_of_pos_of_neg hS hneg
      omega
  intro m
  induction m with
  | zero =>
    have h0 : lherm (0 * d) (lpow d Q 0) 0 = 1 := by
      simp [lpow, lherm, lmul, lrev, lone, sumSym]
    rw [h0]
    simp
  | succ m ih =>
    let P := lpow d Q m
    have hP : Supported (m * d) P := lpow_supported d Q hQ m
    have hPm1 : lpow d Q (m + 1) = lmul d Q P := rfl
    have hdeg : (m + 1) * d = d + m * d := by rw [Nat.succ_mul, Nat.add_comm]
    have hstep : lherm ((m + 1) * d) (lpow d Q (m + 1)) 0 =
        lmul (B + B) (lherm d Q) (lherm (m * d) P) 0 := by
      rw [hPm1, hdeg, lherm_lmul d (m * d) Q P hQ hP]
      have hhq : Supported (d + d) (lherm d Q) :=
        lmul_supported d d Q (lrev Q) hQ (lrev_supported d Q hQ)
      exact congrFun (lmul_widen (d + d) (B + B) (by omega) (lherm d Q) (lherm (m * d) P) hhq) 0
    have hone : lmul (B + B) (fun k => M * lone k) (lherm (m * d) P) 0 =
        M * lherm (m * d) P 0 := by
      rw [lmul_scale_left]
      have hcomm := lmul_comm (B + B) (m * d + m * d) lone (lherm (m * d) P)
        (fun k hk => lone_supported k (by omega))
        (lmul_supported (m * d) (m * d) P (lrev P) hP (lrev_supported (m * d) P hP))
      rw [hcomm, lmul_lone_right (m * d + m * d) (lherm (m * d) P)
        (lmul_supported (m * d) (m * d) P (lrev P) hP (lrev_supported (m * d) P hP))]
    have hconv : S * (M * lherm (m * d) P 0 - lherm ((m + 1) * d) (lpow d Q (m + 1)) 0) =
        sumWeightedHerm (B + m * d) (terms.map (fun t => (t.1, lmul B t.2 P))) 0 := by
      rw [hstep, ← hone, ← lmul_sumWeightedHerm_left B (m * d) terms P ht hP]
      have heq_fn : sumWeightedHerm B terms =
          fun k => S * (M * lone k + (-1) * lherm d Q k) := by
        funext k; rw [← hsos k]; congr 1; omega
      rw [heq_fn]
      have h1 := congrFun (lmul_scale_left (B + B) S (fun k => M * lone k + (-1) * lherm d Q k) (lherm (m * d) P)) 0
      have h2 := congrFun (lmul_add_left (B + B) (fun k => M * lone k) (fun k => (-1) * lherm d Q k) (lherm (m * d) P)) 0
      have h3 := congrFun (lmul_scale_left (B + B) (-1) (lherm d Q) (lherm (m * d) P)) 0
      rw [h1, h2, h3, Int.neg_one_mul, Int.mul_add, Int.mul_neg, Int.mul_sub]
      omega
    have hnonneg_sos : 0 ≤ sumWeightedHerm (B + m * d) (terms.map (fun t => (t.1, lmul B t.2 P))) 0 := by
      apply sumWeightedHerm_nonneg_at_zero
      intro t hm
      rcases List.mem_map.mp hm with ⟨t0, ht0, rfl⟩
      exact hc t0 ht0
    have hMp : M ^ (m + 1) = M * M ^ m := by
      rw [Int.pow_succ, Int.mul_comm]
    have hdecomp : S * (M ^ (m + 1) - lherm ((m + 1) * d) (lpow d Q (m + 1)) 0) =
        M * (S * (M ^ m - lherm (m * d) P 0)) +
        S * (M * lherm (m * d) P 0 - lherm ((m + 1) * d) (lpow d Q (m + 1)) 0) := by
      rw [hMp, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
          Int.mul_left_comm M S (M ^ m), Int.mul_left_comm M S (lherm (m * d) P 0)]
      omega
    rw [hdecomp, hconv]
    have hM_ih : 0 ≤ M * (S * (M ^ m - lherm (m * d) P 0)) := Int.mul_nonneg hM ih
    omega

end MultiRootLifts
