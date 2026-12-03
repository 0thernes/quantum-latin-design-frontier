module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Standalone Palomar 6-Kernel Comparator Target (`PalomarChallenge.lean`)

Self-contained statement-only challenge module (zero local project imports, zero Mathlib)
for `lake comparator --config comparator.json --paranoid` and Palomar Registry isolated
canonical-challenge verification. Contains verbatim copies of all pure definitions
transitively referenced by the 17 Palomar Comparator headline theorem targets.
-/


namespace QLDF.Algebra
@[expose] public section
theorem lt_0_3 : 0 < 3 := Nat.zero_lt_succ 2
theorem lt_1_3 : 1 < 3 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
theorem lt_2_3 : 2 < 3 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
theorem lt_0_4 : 0 < 4 := Nat.zero_lt_succ 3
theorem lt_1_4 : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
theorem lt_2_4 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
theorem lt_3_4 : 3 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))
theorem lt_0_5 : 0 < 5 := Nat.zero_lt_succ 4
theorem lt_0_6 : 0 < 6 := Nat.zero_lt_succ 5
theorem lt_0_7 : 0 < 7 := Nat.zero_lt_succ 6
theorem lt_0_8 : 0 < 8 := Nat.zero_lt_succ 7
theorem lt_0_9 : 0 < 9 := Nat.zero_lt_succ 8
theorem lt_0_10 : 0 < 10 := Nat.zero_lt_succ 9
theorem lt_0_11 : 0 < 11 := Nat.zero_lt_succ 10
theorem lt_0_12 : 0 < 12 := Nat.zero_lt_succ 11
theorem lt_0_21 : 0 < 21 := Nat.zero_lt_succ 20
theorem lt_0_27 : 0 < 27 := Nat.zero_lt_succ 26
theorem mul2_pos {k : Nat} (hk : 0 < k) : 0 < 2 * k := Nat.mul_pos (Nat.zero_lt_succ 1) hk
theorem mul_add_lt {q r a b : Nat} (hq : q < a) (hr : r < b) : q * b + r < a * b := by
  have h1 : q * b + r < q * b + b := Nat.add_lt_add_left hr (q * b)
  have h2 : q * b + b = (q + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right b hq)
theorem mul_add_lt' {q r a b : Nat} (hq : q < a) (hr : r < b) : b * q + r < b * a :=
  Nat.mul_comm q b ▸ Nat.mul_comm a b ▸ mul_add_lt hq hr
theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]
class StarRing (K : Type) extends Zero K, One K, Add K, Neg K, Mul K where
  star : K → K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg : ∀ a : K, a + (-a) = 0
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  star_zero : star 0 = 0
  star_one : star 1 = 1
  star_add : ∀ a b : K, star (a + b) = star a + star b
  star_mul : ∀ a b : K, star (a * b) = star a * star b
  star_star : ∀ a : K, star (star a) = a
class StarField (K : Type) extends StarRing K where
  inv : K → K
  one_ne_zero : (1 : K) ≠ 0
  mul_inv : ∀ a : K, a ≠ 0 → a * inv a = 1
  inv_zero : inv 0 = 0
  star_inv : ∀ a : K, StarRing.star (inv a) = inv (StarRing.star a)
instance {K : Type} [StarRing K] : Sub K := ⟨fun a b => a + (-b)⟩
instance {K : Type} [StarField K] : Div K := ⟨fun a b => a * StarField.inv b⟩
def ofNatK {K : Type} [StarRing K] : Nat → K
  | 0 => 0 | n + 1 => ofNatK n + 1
def ofIntK {K : Type} [StarRing K] : Int → K
  | Int.ofNat n => ofNatK n | Int.negSucc n => -(ofNatK (n + 1))
def npowK {K : Type} [StarRing K] (a : K) : Nat → K
  | 0 => 1 | n + 1 => a * npowK a n
def finSum {K : Type} [StarRing K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩
structure PreRat where
  num : Int
  den : Int
  den_ne : den ≠ 0
def preRatEquiv (a b : PreRat) : Prop := a.num * b.den = b.num * a.den
theorem preRatEquiv_refl (a : PreRat) : preRatEquiv a a := rfl
theorem preRatEquiv_symm {a b : PreRat} (h : preRatEquiv a b) : preRatEquiv b a := h.symm
theorem preRatEquiv_trans {a b c : PreRat} (h1 : preRatEquiv a b) (h2 : preRatEquiv b c) :
    preRatEquiv a c := by
  apply Int.eq_of_mul_eq_mul_right b.den_ne
  unfold preRatEquiv at h1 h2
  calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
instance preRatSetoid : Setoid PreRat where
  r := preRatEquiv
  iseqv := ⟨preRatEquiv_refl, preRatEquiv_symm, preRatEquiv_trans⟩
abbrev RatK := Quotient preRatSetoid
namespace RatK
def mk (n d : Int) (hd : d ≠ 0) : RatK := Quotient.mk preRatSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatK := mk n 1 (by decide)
def zero : RatK := ofInt 0
def one  : RatK := ofInt 1
def add : RatK → RatK → RatK :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Int.mul_ne_zero a.den_ne b.den_ne))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha; change b₁.num * b₂.den = b₂.num * b₁.den at hb
      rw [Int.add_mul, Int.add_mul]
      have t1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        rw [int_mul4, ha, Int.mul_comm b₁.den b₂.den, int_mul4]
      have t2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.mul_comm a₂.den b₂.den, int_mul4, hb, Int.mul_comm a₁.den a₂.den, int_mul4, Int.mul_comm b₁.den a₁.den]
      rw [t1, t2])
def neg : RatK → RatK :=
  Quotient.lift
    (fun a => mk (-a.num) a.den a.den_ne)
    (fun a₁ a₂ ha => by
      apply Quotient.sound; change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den; change a₁.num * a₂.den = a₂.num * a₁.den at ha; rw [Int.neg_mul, Int.neg_mul, ha])
def mul : RatK → RatK → RatK :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (Int.mul_ne_zero a.den_ne b.den_ne))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound; change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den); change a₁.num * a₂.den = a₂.num * a₁.den at ha; change b₁.num * b₂.den = b₂.num * b₁.den at hb; rw [int_mul4, ha, hb, ← int_mul4])
def inv : RatK → RatK :=
  Quotient.lift
    (fun a => if h : a.num = 0 then zero else mk a.den a.num h)
    (fun a₁ a₂ ha => by
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      by_cases h1 : a₁.num = 0
      · have h2 : a₂.num = 0 := by rw [h1, Int.zero_mul] at ha; exact (Int.mul_eq_zero.mp ha.symm).resolve_right a₁.den_ne
        simp only [h1, h2, ↓reduceDIte]
      · have h2 : a₂.num ≠ 0 := by intro hz; rw [hz, Int.zero_mul] at ha; exact h1 ((Int.mul_eq_zero.mp ha).resolve_right a₂.den_ne)
        simp only [h1, h2, ↓reduceDIte]; apply Quotient.sound; change a₁.den * a₂.num = a₂.den * a₁.num; rw [Int.mul_comm a₁.den, Int.mul_comm a₂.den, ha.symm])
instance : Zero RatK := ⟨zero⟩
instance : One RatK := ⟨one⟩
instance : Add RatK := ⟨add⟩
instance : Neg RatK := ⟨neg⟩
instance : Mul RatK := ⟨mul⟩
instance : StarRing RatK where
  star := id
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_; apply Quotient.sound
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) = (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.den y.den z.den]; apply congrArg (· * (x.den * (y.den * z.den)))
    rw [Int.add_mul, Int.add_mul, Int.add_assoc, Int.mul_assoc x.num y.den z.den, Int.mul_assoc y.num x.den z.den, Int.mul_comm x.den z.den, ← Int.mul_assoc y.num z.den x.den, Int.mul_comm x.den y.den, ← Int.mul_assoc z.num y.den x.den]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun x y => ?_; apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) = (y.num * x.den + x.num * y.den) * (x.den * y.den)
    rw [Int.add_comm (x.num * y.den), Int.mul_comm y.den x.den]
  zero_add a := by refine Quotient.inductionOn a fun x => ?_; apply Quotient.sound; change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den); rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_neg a := by refine Quotient.inductionOn a fun x => ?_; apply Quotient.sound; change (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den); rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_; apply Quotient.sound
    change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) = (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.num, Int.mul_assoc x.den]
  mul_comm a b := by refine Quotient.inductionOn₂ a b fun x y => ?_; apply Quotient.sound; change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den); rw [Int.mul_comm x.num, Int.mul_comm y.den]
  one_mul a := by refine Quotient.inductionOn a fun x => ?_; apply Quotient.sound; change (1 * x.num) * x.den = x.num * (1 * x.den); rw [Int.one_mul, Int.one_mul]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_; apply Quotient.sound
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) = ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : (x.num * (y.num * z.den)) * ((x.den * y.den) * (x.den * z.den)) = ((x.num * y.num) * (x.den * z.den)) * (x.den * (y.den * z.den)) := by
      rw [← Int.mul_assoc x.num y.num z.den, Int.mul_comm (x.den * y.den) (x.den * z.den), int_mul4, Int.mul_comm z.den (x.den * y.den), Int.mul_assoc x.den y.den z.den]
    have t2 : (x.num * (z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) = ((x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den)) := by
      rw [← Int.mul_assoc x.num z.num y.den, Int.mul_assoc (x.num * z.num) y.den, Int.mul_comm y.den ((x.den * y.den) * (x.den * z.den)), Int.mul_assoc (x.den * y.den) (x.den * z.den) y.den, Int.mul_comm (x.den * z.den) y.den, Int.mul_comm x.den z.den, ← Int.mul_assoc y.den z.den x.den, Int.mul_comm (y.den * z.den) x.den, ← Int.mul_assoc (x.num * z.num)]
    rw [t1, t2]
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl
instance : StarField RatK where
  inv := inv
  one_ne_zero := by intro h; have heq := Quotient.exact h; change (1 : Int) * 1 = 0 * 1 at heq; rw [Int.mul_one, Int.zero_mul] at heq; exact Int.zero_ne_one heq.symm
  mul_inv a ha := by
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hnz : x.num ≠ 0 := by intro hz; apply hx; apply Quotient.sound; change x.num * 1 = 0 * x.den; rw [hz, Int.zero_mul, Int.zero_mul]
    change mul (Quotient.mk preRatSetoid x) (if h : x.num = 0 then zero else mk x.den x.num h) = one; simp only [hnz, ↓reduceDIte]; apply Quotient.sound; change (x.num * x.den) * 1 = 1 * (x.den * x.num); rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  inv_zero := by change (if h : (0 : Int) = 0 then zero else mk 1 0 h) = zero; simp only [↓reduceDIte]
  star_inv _ := rfl
end RatK
end
end QLDF.Algebra
namespace QLDF.QuantumLatin
open QLDF.Algebra
@[expose] public section
variable {K : Type} [StarField K]
abbrev Vec (K : Type) (n : Nat) := Fin n → K
def inner {n : Nat} (u v : Vec K n) : K :=
  finSum n (fun k => StarRing.star (u k) * v k)
def stdBasis {n : Nat} (i : Fin n) : Vec K n :=
  fun k => if k = i then 1 else 0
def smulVec {n : Nat} (c : K) (u : Vec K n) : Vec K n :=
  fun k => c * u k
def IsONB {n : Nat} (b : Fin n → Vec K n) : Prop :=
  ∀ i j : Fin n, inner (b i) (b j) = if i = j then 1 else 0
def IsQLS {n : Nat} (Q : Fin n → Fin n → Vec K n) : Prop :=
  (∀ i : Fin n, IsONB (Q i)) ∧ (∀ j : Fin n, IsONB (fun i => Q i j))
def RayEq {n : Nat} (u v : Vec K n) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ k : Fin n, u k = c * v k
def HasCardinality {n : Nat} (Q : Fin n → Fin n → Vec K n) (c : Nat) : Prop :=
  ∃ reps : Fin c → Vec K n,
    (∀ r s : Fin c, r ≠ s → ¬ RayEq (reps r) (reps s)) ∧
    (∀ i j : Fin n, ∃ r : Fin c, RayEq (Q i j) (reps r)) ∧
    (∀ r : Fin c, ∃ i j : Fin n, RayEq (Q i j) (reps r))
def IsMCQLS {n : Nat} (Q : Fin n → Fin n → Vec K n) : Prop :=
  IsQLS Q ∧ HasCardinality Q (n * n)
def IsMCISQLS {n : Nat} (Q : Fin n → Fin n → Vec K n) : Prop :=
  IsQLS Q ∧
  (∀ i j : Fin n, RayEq (Q i j) (Q j i)) ∧
  (∀ i : Fin n, RayEq (Q i i) (stdBasis i)) ∧
  HasCardinality Q (n * (n + 1) / 2)
def IsPuncturedArray {k : Nat} (D : Fin (k + 1) → Fin (k + 1) → Vec K k) : Prop :=
  (∀ i : Fin (k + 1), ∀ j1 j2 : Fin (k + 1), j1 ≠ i → j2 ≠ i →
    inner (D i j1) (D i j2) = if j1 = j2 then 1 else 0) ∧
  (∀ j : Fin (k + 1), ∀ i1 i2 : Fin (k + 1), i1 ≠ j → i2 ≠ j →
    inner (D i1 j) (D i2 j) = if i1 = i2 then 1 else 0)
def phiHadamard {n : Nat} (s : K) (H M : Fin n → Fin n → K) : Fin n → Fin n → Vec K n :=
  fun i j r => StarField.inv s * (H i r * M r j)
def diagExt {k : Nat} (D : Fin (k + 1) → Fin (k + 1) → Vec K k) :
    Fin (k + 1) → Fin (k + 1) → Vec K (k + 1) :=
  fun i j =>
    if i = j then
      fun r => if r.val = k then 1 else 0
    else
      fun r => if hr : r.val < k then D i j ⟨r.val, hr⟩ else 0
def embedV1 {k : Nat} (u : Vec K (k + 1)) : Vec K ((k + 1) + k) :=
  fun idx =>
    if h : idx.val < k + 1 then u ⟨idx.val, h⟩ else 0
def embedV2 {k : Nat} (v : Vec K k) : Vec K ((k + 1) + k) :=
  fun idx =>
    if h : idx.val < k + 1 then 0 else v ⟨idx.val - (k + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩
def bridgeQLS {k : Nat}
    (A B : Fin (k + 1) → Fin (k + 1) → Vec K (k + 1))
    (C : Fin k → Fin k → Vec K k)
    (D : Fin (k + 1) → Fin (k + 1) → Vec K k) :
    Fin ((k + 1) + k) → Fin ((k + 1) + k) → Vec K ((k + 1) + k) :=
  fun r c =>
    if hr : r.val < k then
      if hc : c.val < k then embedV2 (C ⟨r.val, hr⟩ ⟨c.val, hc⟩)
      else embedV1 (A ⟨r.val, Nat.lt_succ_of_lt hr⟩ ⟨c.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hc) (Nat.add_comm (k + 1) k ▸ c.isLt)⟩)
    else
      if hc : c.val < k then embedV1 (B ⟨r.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) (Nat.add_comm (k + 1) k ▸ r.isLt)⟩ ⟨c.val, Nat.lt_succ_of_lt hc⟩)
      else if r.val = c.val then embedV1 (A ⟨k, Nat.lt_succ_self k⟩ ⟨c.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hc) (Nat.add_comm (k + 1) k ▸ c.isLt)⟩)
      else embedV2 (D ⟨r.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) (Nat.add_comm (k + 1) k ▸ r.isLt)⟩ ⟨c.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hc) (Nat.add_comm (k + 1) k ▸ c.isLt)⟩)
theorem cyclicDiff_bounds {k : Nat} (i j : Fin (k + 1)) (hne : i ≠ j) :
    0 < (j.val + (k + 1) - i.val) % (k + 1) ∧ (j.val + (k + 1) - i.val) % (k + 1) < k + 1 := by
  have hne_v : i.val ≠ j.val := fun h => hne (Fin.ext h)
  constructor
  · by_cases hlt : i.val < j.val
    · have hle : i.val ≤ j.val := Nat.le_of_lt hlt
      have h1 : j.val + (k + 1) - i.val = (j.val - i.val) + (k + 1) := by rw [Nat.add_comm j.val (k + 1), Nat.add_sub_assoc hle, Nat.add_comm]
      have hsub_lt : j.val - i.val < k + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]; exact Nat.sub_pos_of_lt hlt
    · have hji : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne_v h.symm)
      have hsub_lt : j.val + (k + 1) - i.val < k + 1 :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left _ _)))
          (Nat.add_comm (k + 1) i.val ▸ Nat.add_lt_add_right hji (k + 1))
      rw [Nat.mod_eq_of_lt hsub_lt]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left _ _))
  · exact Nat.mod_lt _ (Nat.zero_lt_succ k)
def cyclicSchurPunctured {k : Nat} (P : Fin k → K) (V : Fin k → Vec K k) :
    Fin (k + 1) → Fin (k + 1) → Vec K k :=
  fun i j r =>
    if h : i = j then 0
    else
      let d := (j.val + (k + 1) - i.val) % (k + 1)
      have hb := cyclicDiff_bounds i j h
      npowK (P r) i.val * V ⟨d - 1, Nat.sub_lt_right_of_lt_add hb.1 hb.2⟩ r
theorem div_lt_of_fin_mul {n m : Nat} (idx : Fin (n * m)) : idx.val / m < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)
def kronVec {n m : Nat} (hm : 0 < m) (u : Vec K n) (v : Vec K m) : Vec K (n * m) :=
  fun idx => u ⟨idx.val / m, div_lt_of_fin_mul idx⟩ * v ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
def blockTensorMCISQLS {n m : Nat} (hm : 0 < m)
    (A : Fin n → Fin n → Vec K n)
    (B : Fin m → Fin m → Vec K m)
    (C : Fin m → Fin m → Vec K m) :
    Fin (n * m) → Fin (n * m) → Vec K (n * m) :=
  fun r c =>
    let bi : Fin n := ⟨r.val / m, div_lt_of_fin_mul r⟩
    let bj : Fin n := ⟨c.val / m, div_lt_of_fin_mul c⟩
    let si : Fin m := ⟨r.val % m, Nat.mod_lt r.val hm⟩
    let sj : Fin m := ⟨c.val % m, Nat.mod_lt c.val hm⟩
    kronVec hm (A bi bj)
      (if bi.val = bj.val then B si sj else if bi.val < bj.val then C si sj else C sj si)
end
end QLDF.QuantumLatin
namespace QLDF.MCISQLSCrystals
open QLDF.Algebra QLDF.QuantumLatin
@[expose] public section
structure FinAbGroup (n : Nat) where
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  zero : Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
namespace FinAbGroup
def sub {n : Nat} (G : FinAbGroup n) (a b : Fin n) : Fin n := G.add a (G.neg b)
def cyclic (n : Nat) (hn : 0 < n) : FinAbGroup n where
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg a := ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩
  zero := ⟨0, hn⟩
  add_assoc a b c := by apply Fin.ext; change ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by apply Fin.ext; simp [Nat.add_comm]
  zero_add a := by apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    by_cases ha : a.val = 0
    · simp only [ha, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have h1 : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt) (Nat.pos_of_ne_zero ha))
      simp only [h1, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]
def z3xz3 : FinAbGroup 9 where
  add a b :=
    let q := (a.val / 3 + b.val / 3) % 3
    let r := (a.val % 3 + b.val % 3) % 3
    ⟨3 * q + r, mul_add_lt' (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_3)⟩
  neg a :=
    let q := (3 - a.val / 3) % 3
    let r := (3 - a.val % 3) % 3
    ⟨3 * q + r, mul_add_lt' (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_3)⟩
  zero := ⟨0, lt_0_9⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
end FinAbGroup
section GroupTensor
variable {K : Type} [StarField K]
def groupTensor {n : Nat} (G : FinAbGroup n) (M : Fin n → Fin n → K) :
    Fin n → Fin n → Vec K n :=
  fun i j k =>
    if i = j then (if k = i then 1 else 0)
    else M (G.sub j i) (G.sub k i)
end GroupTensor
section Crystal7
variable {K : Type} [StarField K]
inductive M7Sym where
  | z | pa | na | pb | nb | pc | nc
deriving DecidableEq
def m7Code : Fin 7 → Fin 7 → M7Sym
  | ⟨1, _⟩, ⟨2, _⟩ => .pa | ⟨1, _⟩, ⟨3, _⟩ => .nb | ⟨1, _⟩, ⟨4, _⟩ => .na | ⟨1, _⟩, ⟨5, _⟩ => .pc | ⟨1, _⟩, ⟨6, _⟩ => .pa | ⟨2, _⟩, ⟨1, _⟩ => .pa | ⟨2, _⟩, ⟨3, _⟩ => .nc | ⟨2, _⟩, ⟨4, _⟩ => .na | ⟨2, _⟩, ⟨5, _⟩ => .na | ⟨2, _⟩, ⟨6, _⟩ => .pb | ⟨3, _⟩, ⟨1, _⟩ => .nb | ⟨3, _⟩, ⟨2, _⟩ => .pc | ⟨3, _⟩, ⟨4, _⟩ => .pa | ⟨3, _⟩, ⟨5, _⟩ => .na | ⟨3, _⟩, ⟨6, _⟩ => .pa
  | ⟨4, _⟩, ⟨1, _⟩ => .pa | ⟨4, _⟩, ⟨2, _⟩ => .na | ⟨4, _⟩, ⟨3, _⟩ => .pa | ⟨4, _⟩, ⟨5, _⟩ => .nb | ⟨4, _⟩, ⟨6, _⟩ => .pc | ⟨5, _⟩, ⟨1, _⟩ => .nc | ⟨5, _⟩, ⟨2, _⟩ => .na | ⟨5, _⟩, ⟨3, _⟩ => .na | ⟨5, _⟩, ⟨4, _⟩ => .pb | ⟨5, _⟩, ⟨6, _⟩ => .pa | ⟨6, _⟩, ⟨1, _⟩ => .pa | ⟨6, _⟩, ⟨2, _⟩ => .nb | ⟨6, _⟩, ⟨3, _⟩ => .na | ⟨6, _⟩, ⟨4, _⟩ => .pc | ⟨6, _⟩, ⟨5, _⟩ => .pa | _, _ => .z
def evalM7Code (a b c : K) : M7Sym → K
  | .z  => 0 | .pa => a | .na => -a | .pb => b | .nb => -b | .pc => c | .nc => -c
def matM7 (a b c : K) : Fin 7 → Fin 7 → K :=
  fun i j => evalM7Code a b c (m7Code i j)
end Crystal7
structure Ring8 where
  c1   : Int
  ci   : Int
  c5   : Int
  ci5  : Int
  c6   : Int
  ci6  : Int
  c30  : Int
  ci30 : Int
deriving DecidableEq
def r8Zero : Ring8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def r8Const (n : Int) : Ring8 := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩
def r8I : Ring8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def r8NegI : Ring8 := ⟨0, -1, 0, 0, 0, 0, 0, 0⟩
def r8M1pI5 : Ring8 := ⟨-1, 0, 0, 1, 0, 0, 0, 0⟩
def r8P1pI5 : Ring8 := ⟨1, 0, 0, 1, 0, 0, 0, 0⟩
def r8M5pI : Ring8 := ⟨0, 1, -1, 0, 0, 0, 0, 0⟩
def r8P5mI : Ring8 := ⟨0, -1, 1, 0, 0, 0, 0, 0⟩
def r8S6 : Ring8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def r8NegS6 : Ring8 := ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
def r8NegIS6 : Ring8 := ⟨0, 0, 0, 0, 0, -1, 0, 0⟩
def m8Table : Fin 8 → Fin 8 → Ring8
  | ⟨1, _⟩, ⟨2, _⟩ => r8NegI   | ⟨1, _⟩, ⟨3, _⟩ => r8M1pI5 | ⟨1, _⟩, ⟨4, _⟩ => r8M5pI | ⟨1, _⟩, ⟨5, _⟩ => r8P1pI5  | ⟨1, _⟩, ⟨6, _⟩ => r8NegI  | ⟨1, _⟩, ⟨7, _⟩ => r8Const 4 | ⟨2, _⟩, ⟨1, _⟩ => r8Const 1| ⟨2, _⟩, ⟨3, _⟩ => r8Const 4| ⟨2, _⟩, ⟨4, _⟩ => r8M5pI | ⟨2, _⟩, ⟨5, _⟩ => r8Const 1| ⟨2, _⟩, ⟨6, _⟩ => r8P5mI  | ⟨2, _⟩, ⟨7, _⟩ => r8M1pI5 | ⟨3, _⟩, ⟨1, _⟩ => r8M1pI5  | ⟨3, _⟩, ⟨2, _⟩ => r8I     | ⟨3, _⟩, ⟨4, _⟩ => r8P5mI
  | ⟨3, _⟩, ⟨5, _⟩ => r8Const 4| ⟨3, _⟩, ⟨6, _⟩ => r8I     | ⟨3, _⟩, ⟨7, _⟩ => r8P1pI5 | ⟨4, _⟩, ⟨1, _⟩ => r8S6     | ⟨4, _⟩, ⟨2, _⟩ => r8NegIS6| ⟨4, _⟩, ⟨3, _⟩ => r8NegS6 | ⟨4, _⟩, ⟨5, _⟩ => r8S6     | ⟨4, _⟩, ⟨6, _⟩ => r8NegIS6| ⟨4, _⟩, ⟨7, _⟩ => r8NegS6 | ⟨5, _⟩, ⟨1, _⟩ => r8P5mI   | ⟨5, _⟩, ⟨2, _⟩ => r8Const 4| ⟨5, _⟩, ⟨3, _⟩ => r8I | ⟨5, _⟩, ⟨4, _⟩ => r8P1pI5  | ⟨5, _⟩, ⟨6, _⟩ => r8M1pI5 | ⟨5, _⟩, ⟨7, _⟩ => r8I
  | ⟨6, _⟩, ⟨1, _⟩ => r8Const 4| ⟨6, _⟩, ⟨2, _⟩ => r8M5pI  | ⟨6, _⟩, ⟨3, _⟩ => r8Const 1 | ⟨6, _⟩, ⟨4, _⟩ => r8P5mI   | ⟨6, _⟩, ⟨5, _⟩ => r8M1pI5 | ⟨6, _⟩, ⟨7, _⟩ => r8Const 1 | ⟨7, _⟩, ⟨1, _⟩ => r8NegI   | ⟨7, _⟩, ⟨2, _⟩ => r8M1pI5 | ⟨7, _⟩, ⟨3, _⟩ => r8M5pI | ⟨7, _⟩, ⟨4, _⟩ => r8P1pI5  | ⟨7, _⟩, ⟨5, _⟩ => r8NegI  | ⟨7, _⟩, ⟨6, _⟩ => r8Const 4 | _, _ => r8Zero
def evalR8 {K : Type} [StarRing K] (I s5 s6 : K) (x : Ring8) : K :=
  (ofIntK x.c1 + ofIntK x.ci * I) +
  (ofIntK x.c5 + ofIntK x.ci5 * I) * s5 +
  ((ofIntK x.c6 + ofIntK x.ci6 * I) + (ofIntK x.c30 + ofIntK x.ci30 * I) * s5) * s6
def matM8 {K : Type} [StarField K] (I s5 s6 : K) : Fin 8 → Fin 8 → K :=
  fun a b => StarField.inv (ofNatK 6) * evalR8 I s5 s6 (m8Table a b)
structure Ring5 where
  c1 : Int
  c5 : Int
deriving DecidableEq
def r5Zero : Ring5 := ⟨0, 0⟩
def r5A  : Ring5 := ⟨2, 0⟩
def r5nA : Ring5 := ⟨-2, 0⟩
def r5B  : Ring5 := ⟨1, 1⟩
def r5nB : Ring5 := ⟨-1, -1⟩
def r5C  : Ring5 := ⟨-1, 1⟩
def r5nC : Ring5 := ⟨1, -1⟩
def m9Table : Fin 9 → Fin 9 → Ring5
  | ⟨1, _⟩, ⟨2, _⟩ => r5A  | ⟨1, _⟩, ⟨3, _⟩ => r5nB | ⟨1, _⟩, ⟨4, _⟩ => r5nA | ⟨1, _⟩, ⟨5, _⟩ => r5C  | ⟨1, _⟩, ⟨6, _⟩ => r5nA | ⟨1, _⟩, ⟨7, _⟩ => r5nB | ⟨1, _⟩, ⟨8, _⟩ => r5C | ⟨2, _⟩, ⟨1, _⟩ => r5A  | ⟨2, _⟩, ⟨3, _⟩ => r5nA | ⟨2, _⟩, ⟨4, _⟩ => r5C  | ⟨2, _⟩, ⟨5, _⟩ => r5nB | ⟨2, _⟩, ⟨6, _⟩ => r5nB | ⟨2, _⟩, ⟨7, _⟩ => r5C  | ⟨2, _⟩, ⟨8, _⟩ => r5nA
  | ⟨3, _⟩, ⟨1, _⟩ => r5A  | ⟨3, _⟩, ⟨2, _⟩ => r5nC | ⟨3, _⟩, ⟨4, _⟩ => r5nC | ⟨3, _⟩, ⟨5, _⟩ => r5A  | ⟨3, _⟩, ⟨6, _⟩ => r5nA | ⟨3, _⟩, ⟨7, _⟩ => r5B  | ⟨3, _⟩, ⟨8, _⟩ => r5B | ⟨4, _⟩, ⟨1, _⟩ => r5B  | ⟨4, _⟩, ⟨2, _⟩ => r5A  | ⟨4, _⟩, ⟨3, _⟩ => r5B  | ⟨4, _⟩, ⟨5, _⟩ => r5A  | ⟨4, _⟩, ⟨6, _⟩ => r5nC | ⟨4, _⟩, ⟨7, _⟩ => r5nC | ⟨4, _⟩, ⟨8, _⟩ => r5nA
  | ⟨5, _⟩, ⟨1, _⟩ => r5B  | ⟨5, _⟩, ⟨2, _⟩ => r5nC | ⟨5, _⟩, ⟨3, _⟩ => r5nC | ⟨5, _⟩, ⟨4, _⟩ => r5B  | ⟨5, _⟩, ⟨6, _⟩ => r5A  | ⟨5, _⟩, ⟨7, _⟩ => r5nA | ⟨5, _⟩, ⟨8, _⟩ => r5A | ⟨6, _⟩, ⟨1, _⟩ => r5nC | ⟨6, _⟩, ⟨2, _⟩ => r5A  | ⟨6, _⟩, ⟨3, _⟩ => r5nA | ⟨6, _⟩, ⟨4, _⟩ => r5B  | ⟨6, _⟩, ⟨5, _⟩ => r5B  | ⟨6, _⟩, ⟨7, _⟩ => r5A  | ⟨6, _⟩, ⟨8, _⟩ => r5nC
  | ⟨7, _⟩, ⟨1, _⟩ => r5nC | ⟨7, _⟩, ⟨2, _⟩ => r5B  | ⟨7, _⟩, ⟨3, _⟩ => r5A  | ⟨7, _⟩, ⟨4, _⟩ => r5A  | ⟨7, _⟩, ⟨5, _⟩ => r5nA | ⟨7, _⟩, ⟨6, _⟩ => r5nC | ⟨7, _⟩, ⟨8, _⟩ => r5B | ⟨8, _⟩, ⟨1, _⟩ => r5A  | ⟨8, _⟩, ⟨2, _⟩ => r5B  | ⟨8, _⟩, ⟨3, _⟩ => r5nC | ⟨8, _⟩, ⟨4, _⟩ => r5nA | ⟨8, _⟩, ⟨5, _⟩ => r5nC | ⟨8, _⟩, ⟨6, _⟩ => r5B  | ⟨8, _⟩, ⟨7, _⟩ => r5A | _, _ => r5Zero
def evalR5 {K : Type} [StarRing K] (s5 : K) (x : Ring5) : K :=
  ofIntK x.c1 + ofIntK x.c5 * s5
def matM9 {K : Type} [StarField K] (s5 : K) : Fin 9 → Fin 9 → K :=
  fun a b => StarField.inv (ofNatK 6) * evalR5 s5 (m9Table a b)
inductive M11Sym where
  | z | p | n
deriving DecidableEq
def m11Code : Fin 11 → Fin 11 → M11Sym
  | ⟨1, _⟩, ⟨2, _⟩ => .p | ⟨1, _⟩, ⟨3, _⟩ => .p | ⟨1, _⟩, ⟨4, _⟩ => .p | ⟨1, _⟩, ⟨5, _⟩ => .n | ⟨1, _⟩, ⟨6, _⟩ => .p | ⟨1, _⟩, ⟨7, _⟩ => .p | ⟨1, _⟩, ⟨8, _⟩ => .n | ⟨1, _⟩, ⟨9, _⟩ => .n | ⟨1, _⟩, ⟨10, _⟩ => .p | ⟨2, _⟩, ⟨1, _⟩ => .p | ⟨2, _⟩, ⟨3, _⟩ => .n | ⟨2, _⟩, ⟨4, _⟩ => .p | ⟨2, _⟩, ⟨5, _⟩ => .p | ⟨2, _⟩, ⟨6, _⟩ => .n | ⟨2, _⟩, ⟨7, _⟩ => .p | ⟨2, _⟩, ⟨8, _⟩ => .n | ⟨2, _⟩, ⟨9, _⟩ => .p | ⟨2, _⟩, ⟨10, _⟩ => .p
  | ⟨3, _⟩, ⟨1, _⟩ => .p | ⟨3, _⟩, ⟨2, _⟩ => .n | ⟨3, _⟩, ⟨4, _⟩ => .n | ⟨3, _⟩, ⟨5, _⟩ => .n | ⟨3, _⟩, ⟨6, _⟩ => .p | ⟨3, _⟩, ⟨7, _⟩ => .p | ⟨3, _⟩, ⟨8, _⟩ => .p | ⟨3, _⟩, ⟨9, _⟩ => .p | ⟨3, _⟩, ⟨10, _⟩ => .p | ⟨4, _⟩, ⟨1, _⟩ => .p | ⟨4, _⟩, ⟨2, _⟩ => .p | ⟨4, _⟩, ⟨3, _⟩ => .n | ⟨4, _⟩, ⟨5, _⟩ => .p | ⟨4, _⟩, ⟨6, _⟩ => .p | ⟨4, _⟩, ⟨7, _⟩ => .p | ⟨4, _⟩, ⟨8, _⟩ => .p | ⟨4, _⟩, ⟨9, _⟩ => .n | ⟨4, _⟩, ⟨10, _⟩ => .n
  | ⟨5, _⟩, ⟨1, _⟩ => .n | ⟨5, _⟩, ⟨2, _⟩ => .p | ⟨5, _⟩, ⟨3, _⟩ => .n | ⟨5, _⟩, ⟨4, _⟩ => .p | ⟨5, _⟩, ⟨6, _⟩ => .p | ⟨5, _⟩, ⟨7, _⟩ => .n | ⟨5, _⟩, ⟨8, _⟩ => .p | ⟨5, _⟩, ⟨9, _⟩ => .p | ⟨5, _⟩, ⟨10, _⟩ => .p | ⟨6, _⟩, ⟨1, _⟩ => .p | ⟨6, _⟩, ⟨2, _⟩ => .n | ⟨6, _⟩, ⟨3, _⟩ => .p | ⟨6, _⟩, ⟨4, _⟩ => .p | ⟨6, _⟩, ⟨5, _⟩ => .p | ⟨6, _⟩, ⟨7, _⟩ => .n | ⟨6, _⟩, ⟨8, _⟩ => .p | ⟨6, _⟩, ⟨9, _⟩ => .n | ⟨6, _⟩, ⟨10, _⟩ => .p
  | ⟨7, _⟩, ⟨1, _⟩ => .p | ⟨7, _⟩, ⟨2, _⟩ => .p | ⟨7, _⟩, ⟨3, _⟩ => .p | ⟨7, _⟩, ⟨4, _⟩ => .p | ⟨7, _⟩, ⟨5, _⟩ => .n | ⟨7, _⟩, ⟨6, _⟩ => .n | ⟨7, _⟩, ⟨8, _⟩ => .p | ⟨7, _⟩, ⟨9, _⟩ => .p | ⟨7, _⟩, ⟨10, _⟩ => .n | ⟨8, _⟩, ⟨1, _⟩ => .n | ⟨8, _⟩, ⟨2, _⟩ => .n | ⟨8, _⟩, ⟨3, _⟩ => .p | ⟨8, _⟩, ⟨4, _⟩ => .p | ⟨8, _⟩, ⟨5, _⟩ => .p | ⟨8, _⟩, ⟨6, _⟩ => .p | ⟨8, _⟩, ⟨7, _⟩ => .p | ⟨8, _⟩, ⟨9, _⟩ => .p | ⟨8, _⟩, ⟨10, _⟩ => .n
  | ⟨9, _⟩, ⟨1, _⟩ => .n | ⟨9, _⟩, ⟨2, _⟩ => .p | ⟨9, _⟩, ⟨3, _⟩ => .p | ⟨9, _⟩, ⟨4, _⟩ => .n | ⟨9, _⟩, ⟨5, _⟩ => .p | ⟨9, _⟩, ⟨6, _⟩ => .n | ⟨9, _⟩, ⟨7, _⟩ => .p | ⟨9, _⟩, ⟨8, _⟩ => .p | ⟨9, _⟩, ⟨10, _⟩ => .p | ⟨10, _⟩, ⟨1, _⟩ => .p | ⟨10, _⟩, ⟨2, _⟩ => .p | ⟨10, _⟩, ⟨3, _⟩ => .p | ⟨10, _⟩, ⟨4, _⟩ => .n | ⟨10, _⟩, ⟨5, _⟩ => .p | ⟨10, _⟩, ⟨6, _⟩ => .p | ⟨10, _⟩, ⟨7, _⟩ => .n | ⟨10, _⟩, ⟨8, _⟩ => .n | ⟨10, _⟩, ⟨9, _⟩ => .p | _, _ => .z
def m11ToInt : M11Sym → Int
  | .z => 0 | .p => 1 | .n => -1
def matM11 {K : Type} [StarField K] : Fin 11 → Fin 11 → K :=
  fun a b => StarField.inv (ofNatK 3) * ofIntK (m11ToInt (m11Code a b))
end
end QLDF.MCISQLSCrystals
namespace QLDF.MCOQLS
open QLDF.Algebra
@[expose] public section
structure FinGroup (n : Nat) where
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  zero : Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
def FinGroup.ofAbelian {n : Nat} (G : QLDF.MCISQLSCrystals.FinAbGroup n) : FinGroup n where
  add := G.add
  neg := G.neg
  zero := G.zero
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_neg := G.add_neg
def ZModG (n : Nat) (hn : 0 < n) : FinGroup n :=
  FinGroup.ofAbelian (QLDF.MCISQLSCrystals.FinAbGroup.cyclic n hn)
def Z2xZ2 : FinGroup 4 where
  add a b := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ lt_0_4⟩
  neg a := a
  zero := ⟨0, lt_0_4⟩
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
def Z3xZ3 : FinGroup 9 :=
  FinGroup.ofAbelian QLDF.MCISQLSCrystals.FinAbGroup.z3xz3
def IsProperSubgroup {n : Nat} (G : FinGroup n) (H : Fin n → Bool) : Prop :=
  H G.zero = true ∧
  (∃ x : Fin n, H x = false) ∧
  (∀ x y : Fin n, H x = true → H y = true → H (G.add x y) = true) ∧
  (∀ x : Fin n, H x = true → H (G.neg x) = true)
def IsOrthomorphism {n : Nat} (G : FinGroup n) (θ : Fin n → Fin n) : Prop :=
  (∀ x y, θ x = θ y → x = y) ∧
  (∀ x y, G.add (θ x) (G.neg x) = G.add (θ y) (G.neg y) → x = y)
def AreOrthogonalOrthos {n : Nat} (G : FinGroup n) (θ η : Fin n → Fin n) : Prop :=
  IsOrthomorphism G θ ∧ IsOrthomorphism G η ∧
  (∀ x y, G.add (θ x) (G.neg (η x)) = G.add (θ y) (G.neg (η y)) → x = y)
def IsGroupAut {n : Nat} (G : FinGroup n) (η : Fin n → Fin n) : Prop :=
  (∀ x y, η (G.add x y) = G.add (η x) (η y)) ∧
  (∀ x y, η x = η y → x = y)
theorem pair_lt_sq {n : Nat} (x y : Fin n) : x.val * n + y.val < n * n :=
  mul_add_lt x.isLt y.isLt
def pairIdx {n : Nat} (x y : Fin n) : Fin (n * n) :=
  ⟨x.val * n + y.val, pair_lt_sq x y⟩
def fstIdx {n : Nat} (p : Fin (n * n)) : Fin n :=
  ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩
def sndIdx {n : Nat} (hn : 0 < n) (p : Fin (n * n)) : Fin n :=
  ⟨p.val % n, Nat.mod_lt p.val hn⟩
theorem fst_pairIdx {n : Nat} (hn : 0 < n) (x y : Fin n) : fstIdx (pairIdx x y) = x := by
  apply Fin.ext; dsimp only [fstIdx, pairIdx]
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
theorem snd_pairIdx {n : Nat} (hn : 0 < n) (x y : Fin n) : sndIdx hn (pairIdx x y) = y := by
  apply Fin.ext; dsimp only [sndIdx, pairIdx]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
theorem pairIdx_fst_snd {n : Nat} (hn : 0 < n) (p : Fin (n * n)) :
    pairIdx (fstIdx p) (sndIdx hn p) = p := by
  apply Fin.ext; dsimp only [pairIdx, fstIdx, sndIdx]
  have h := Nat.div_add_mod p.val n
  rw [Nat.mul_comm] at h
  exact h
def DirectProd {n : Nat} (G : FinGroup n) (hn : 0 < n) : FinGroup (n * n) where
  add p q := pairIdx (G.add (fstIdx p) (fstIdx q)) (G.add (sndIdx hn p) (sndIdx hn q))
  neg p := pairIdx (G.neg (fstIdx p)) (G.neg (sndIdx hn p))
  zero := pairIdx G.zero G.zero
  add_assoc a b c := by simp only [fst_pairIdx hn, snd_pairIdx hn, G.add_assoc]
  zero_add a := by simp only [fst_pairIdx hn, snd_pairIdx hn, G.zero_add, pairIdx_fst_snd hn]
  add_neg a := by simp only [fst_pairIdx hn, snd_pairIdx hn, G.add_neg]
def HasFullRankGraph {n : Nat} (G : FinGroup n) (hn : 0 < n) (θ : Fin n → Fin n) : Prop :=
  ∀ H : Fin (n * n) → Bool, IsProperSubgroup (DirectProd G hn) H →
    ∃ x : Fin n, H (pairIdx x (θ x)) = false
def IsConstruction32Pair {n : Nat} (G : FinGroup n) (hn : 0 < n)
    (θ η : Fin n → Fin n) : Prop :=
  θ G.zero = G.zero ∧
  IsGroupAut G η ∧
  AreOrthogonalOrthos G θ η ∧
  HasFullRankGraph G hn θ
theorem nat_lt2_cases {q : Nat} (hq : q < 2) : q = 0 ∨ q = 1 := by
  cases q with
  | zero => exact Or.inl rfl
  | succ k => cases k with
    | zero => exact Or.inr rfl
    | succ r => exact absurd hq (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r))))
theorem nat_ite01_lt2 (c : Bool) : (if c then 0 else 1) < 2 := by
  cases c; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0); exact Nat.zero_lt_succ 1
theorem nat_ite_mod_lt {m a1 a2 : Nat} (hm : 0 < m) (c : Bool) :
    (if c then a1 % m else a2 % m) < m := by cases c <;> exact Nat.mod_lt _ hm
theorem div_add_mod_eq {q r m : Nat} (hm : 0 < m) (hr : r < m) : (q * m + r) / m = q := by
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]
theorem mod_add_mod_eq {q r m : Nat} (hr : r < m) : (q * m + r) % m = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
theorem dih_h10 {m a b c : Nat} (hb : b < m) (hc : c < m) :
    ((a + (m - b)) % m + (m - c)) % m = (a + (m - (b + c) % m)) % m := by
  rw [Nat.mod_add_mod]
  have hle2 : b ≤ m := Nat.le_of_lt hb; have hle3 : c ≤ m := Nat.le_of_lt hc
  have hpair : (m - b + (m - c)) + (b + c) = m + m := by
    calc (m - b + (m - c)) + (b + c) = (m - b + b) + (m - c + c) := by rw [Nat.add_assoc (m - b), ← Nat.add_assoc (m - c) b c, Nat.add_comm (m - c) b, Nat.add_assoc b (m - c) c, ← Nat.add_assoc (m - b) b]
      _ = m + m := by rw [Nat.sub_add_cancel hle2, Nat.sub_add_cancel hle3]
  by_cases hbc : b + c < m
  · rw [Nat.mod_eq_of_lt hbc]
    have hsub : m - b + (m - c) = m - (b + c) + m := by
      apply Nat.add_right_cancel (m := b + c); rw [hpair, Nat.add_assoc (m - (b + c)), Nat.add_comm m (b + c), ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hbc)]
    rw [Nat.add_assoc a, hsub, ← Nat.add_assoc, Nat.add_mod_right]
  · have hge : m ≤ b + c := Nat.le_of_not_lt hbc
    have hlt2 : b + c - m < m := Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hb hc)
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    have hsub : m - b + (m - c) = m - (b + c - m) := by
      apply Nat.add_right_cancel (m := b + c)
      calc m - b + (m - c) + (b + c) = m + m := hpair
        _ = (m - (b + c - m) + (b + c - m)) + m := congrArg (· + m) (Nat.sub_add_cancel (Nat.le_of_lt hlt2)).symm
        _ = m - (b + c - m) + ((b + c - m) + m) := Nat.add_assoc _ _ _
        _ = m - (b + c - m) + (b + c) := by rw [Nat.sub_add_cancel hge]
    rw [Nat.add_assoc a, hsub]
theorem dih_h11 {m a b c : Nat} (hb : b < m) (hc : c < m) :
    ((a + (m - b)) % m + c) % m = (a + (m - (b + (m - c)) % m)) % m := by
  rw [Nat.mod_add_mod]
  have hle_b : b ≤ m := Nat.le_of_lt hb; have hle_c : c ≤ m := Nat.le_of_lt hc
  by_cases hbc : b < c
  · have hlt : b + (m - c) < m := by
      have h1 : b + (m - c) + c = b + m := by rw [Nat.add_assoc, Nat.sub_add_cancel hle_c]
      exact Nat.lt_of_add_lt_add_right (h1.symm ▸ Nat.add_comm c m ▸ Nat.add_lt_add_right hbc m)
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : m - b + c = m - (b + (m - c)) + m := by
      apply Nat.add_right_cancel (m := b + (m - c))
      have h1 : (m - b + c) + (b + (m - c)) = (m - b + b) + (c + (m - c)) := by rw [Nat.add_assoc (m - b), ← Nat.add_assoc c b, Nat.add_comm c b, Nat.add_assoc b c, ← Nat.add_assoc (m - b)]
      rw [h1, Nat.sub_add_cancel hle_b, Nat.add_comm c (m - c), Nat.sub_add_cancel hle_c, Nat.add_assoc (m - (b + (m - c))), Nat.add_comm m (b + (m - c)), ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    rw [Nat.add_assoc a, hsub, ← Nat.add_assoc, Nat.add_mod_right]
  · have hcb : c ≤ b := Nat.le_of_not_lt hbc
    have hbc_eq : b + (m - c) = (b - c) + m := by
      calc b + (m - c) = ((b - c) + c) + (m - c) := by rw [Nat.sub_add_cancel hcb]
        _ = (b - c) + (c + (m - c)) := Nat.add_assoc _ _ _
        _ = (b - c) + m := by rw [Nat.add_comm c (m - c), Nat.sub_add_cancel hle_c]
    have hge : m ≤ b + (m - c) := hbc_eq ▸ Nat.le_add_left m (b - c)
    have hdiff : b + (m - c) - m = b - c := hbc_eq ▸ Nat.add_sub_cancel (b - c) m
    have hlt_bc : b - c < m := Nat.lt_of_le_of_lt (Nat.sub_le b c) hb
    rw [Nat.mod_eq_sub_mod hge, hdiff, Nat.mod_eq_of_lt hlt_bc]
    have hsub : m - b + c = m - (b - c) := by
      apply Nat.add_right_cancel (m := b - c)
      rw [Nat.add_assoc (m - b), Nat.add_comm c (b - c), Nat.sub_add_cancel hcb, Nat.sub_add_cancel hle_b, Nat.sub_add_cancel (Nat.le_of_lt hlt_bc)]
    rw [Nat.add_assoc a, hsub]
def DihedralG (m : Nat) (hm : 0 < m) : FinGroup (2 * m) where
  add x y :=
    let b1 := x.val / m; let a1 := x.val % m; let b2 := y.val / m; let a2 := y.val % m
    let b := if b1 == b2 then 0 else 1; let a := if b1 == 0 then (a1 + a2) % m else (a1 + (m - a2)) % m
    ⟨b * m + a, mul_add_lt (nat_ite01_lt2 (b1 == b2)) (nat_ite_mod_lt hm (b1 == 0))⟩
  neg x :=
    let b := x.val / m; let a := x.val % m; let a' := if b == 0 then (m - a) % m else a
    ⟨b * m + a', mul_add_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm 2 m ▸ x.isLt)) (nat_ite_mod_lt hm (b == 0))⟩
  zero := ⟨0, mul2_pos hm⟩
  add_assoc a b c := by
    apply Fin.ext
    have hb1 : a.val / m < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 m ▸ a.isLt)
    have hb2 : b.val / m < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 m ▸ b.isLt)
    have hb3 : c.val / m < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 m ▸ c.isLt)
    have ha2 : b.val % m < m := Nat.mod_lt _ hm; have ha3 : c.val % m < m := Nat.mod_lt _ hm
    dsimp only
    rw [div_add_mod_eq hm (nat_ite_mod_lt hm _), mod_add_mod_eq (nat_ite_mod_lt hm _), div_add_mod_eq hm (nat_ite_mod_lt hm _), mod_add_mod_eq (nat_ite_mod_lt hm _)]
    have h00 : ∀ x y z : Nat, ((x + y) % m + z) % m = (x + (y + z) % m) % m := fun x y z => by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rcases nat_lt2_cases hb1 with e1 | e1 <;> rcases nat_lt2_cases hb2 with e2 | e2 <;> rcases nat_lt2_cases hb3 with e3 | e3 <;>
      simp only [e1, e2, e3, beq_self_eq_true, ↓reduceIte, show ((0 : Nat) == 1) = false by decide, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
    · rw [h00]
    · rw [h00]
    · rw [h00]
    · rw [h00]
    · exact congrArg (m + ·) (dih_h10 ha2 ha3)
    · exact dih_h10 ha2 ha3
    · exact dih_h11 ha2 ha3
    · exact congrArg (m + ·) (dih_h11 ha2 ha3)
  zero_add a := by
    apply Fin.ext
    have hb : a.val / m < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 m ▸ a.isLt)
    dsimp only; rw [Nat.zero_div m, Nat.zero_mod m]; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod]
    have hdm := Nat.div_add_mod a.val m
    rcases nat_lt2_cases hb with e | e
    · simp only [e, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; rw [e, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
    · simp only [e, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]; rw [e, Nat.mul_one] at hdm; exact hdm
  add_neg a := by
    apply Fin.ext
    have hb : a.val / m < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 m ▸ a.isLt)
    have ha : a.val % m < m := Nat.mod_lt _ hm; dsimp only
    rcases nat_lt2_cases hb with e | e
    · simp only [e, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      rw [Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.mod_mod]; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_mod_mod]
      rw [Nat.add_sub_of_le (Nat.le_of_lt ha), Nat.mod_self]
    · simp only [e, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      have h1div : (m + a.val % m) / m = 1 := by have := div_add_mod_eq hm ha (q := 1); simp only [Nat.one_mul] at this; exact this
      have h1mod : (m + a.val % m) % m = a.val % m := by have := mod_add_mod_eq ha (q := 1); simp only [Nat.one_mul] at this; exact this
      rw [h1div, h1mod]; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; rw [Nat.add_sub_of_le (Nat.le_of_lt ha), Nat.mod_self]
def S3Group : FinGroup 6 := DihedralG 3 lt_0_3
def D4Group : FinGroup 8 := DihedralG 4 lt_0_4
def D5Group : FinGroup 10 := DihedralG 5 lt_0_5
def D6Group : FinGroup 12 := DihedralG 6 lt_0_6
def thetaF9 : Fin 9 → Fin 9
  | ⟨0, _⟩ => ⟨0, lt_0_9⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨6, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨7, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | ⟨6, _⟩ => ⟨1, by decide⟩ | ⟨7, _⟩ => ⟨8, by decide⟩ | ⟨8, _⟩ => ⟨5, by decide⟩
def etaF9 : Fin 9 → Fin 9
  | ⟨0, _⟩ => ⟨0, lt_0_9⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨6, by decide⟩ | ⟨4, _⟩ => ⟨8, by decide⟩ | ⟨5, _⟩ => ⟨7, by decide⟩ | ⟨6, _⟩ => ⟨3, by decide⟩ | ⟨7, _⟩ => ⟨5, by decide⟩ | ⟨8, _⟩ => ⟨4, by decide⟩
def thetaZ11 : Fin 11 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩  | ⟨1, _⟩ => ⟨2, by decide⟩  | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨6, by decide⟩  | ⟨4, _⟩ => ⟨8, by decide⟩  | ⟨5, _⟩ => ⟨10, by decide⟩ | ⟨6, _⟩ => ⟨3, by decide⟩  | ⟨7, _⟩ => ⟨9, by decide⟩  | ⟨8, _⟩ => ⟨4, by decide⟩ | ⟨9, _⟩ => ⟨7, by decide⟩  | ⟨10, _⟩ => ⟨5, by decide⟩
def etaZ11 : Fin 11 → Fin 11 := fun x => ⟨(7 * x.val) % 11, Nat.mod_lt _ (by decide)⟩
def IsTwoSidedGroup {n : Nat} (G : FinGroup n) : Prop :=
  (∀ a, G.add a G.zero = a) ∧ (∀ a, G.add (G.neg a) a = G.zero)
def q8Mul : Fin 8 → Fin 8 → Fin 8
  | ⟨0, _⟩, y => y | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩, ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩, ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩, ⟨5, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩, ⟨6, _⟩ => ⟨7, by decide⟩ | ⟨1, _⟩, ⟨7, _⟩ => ⟨6, by decide⟩ | ⟨2, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩, ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨6, by decide⟩ | ⟨2, _⟩, ⟨5, _⟩ => ⟨7, by decide⟩ | ⟨2, _⟩, ⟨6, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩, ⟨7, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩, ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩, ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩, ⟨4, _⟩ => ⟨7, by decide⟩ | ⟨3, _⟩, ⟨5, _⟩ => ⟨6, by decide⟩ | ⟨3, _⟩, ⟨6, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩, ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩, ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩, ⟨2, _⟩ => ⟨7, by decide⟩ | ⟨4, _⟩, ⟨3, _⟩ => ⟨6, by decide⟩ | ⟨4, _⟩, ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩, ⟨5, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩, ⟨6, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩, ⟨7, _⟩ => ⟨3, by decide⟩ | ⟨5, _⟩, ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩, ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨5, _⟩, ⟨2, _⟩ => ⟨6, by decide⟩ | ⟨5, _⟩, ⟨3, _⟩ => ⟨7, by decide⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩, ⟨5, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩, ⟨6, _⟩ => ⟨3, by decide⟩ | ⟨5, _⟩, ⟨7, _⟩ => ⟨2, by decide⟩ | ⟨6, _⟩, ⟨0, _⟩ => ⟨6, by decide⟩ | ⟨6, _⟩, ⟨1, _⟩ => ⟨7, by decide⟩ | ⟨6, _⟩, ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨6, _⟩, ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨6, _⟩, ⟨4, _⟩ => ⟨3, by decide⟩ | ⟨6, _⟩, ⟨5, _⟩ => ⟨2, by decide⟩ | ⟨6, _⟩, ⟨6, _⟩ => ⟨1, by decide⟩ | ⟨6, _⟩, ⟨7, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩, ⟨0, _⟩ => ⟨7, by decide⟩ | ⟨7, _⟩, ⟨1, _⟩ => ⟨6, by decide⟩ | ⟨7, _⟩, ⟨2, _⟩ => ⟨5, by decide⟩ | ⟨7, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨7, _⟩, ⟨4, _⟩ => ⟨2, by decide⟩ | ⟨7, _⟩, ⟨5, _⟩ => ⟨3, by decide⟩ | ⟨7, _⟩, ⟨6, _⟩ => ⟨0, by decide⟩ | ⟨7, _⟩, ⟨7, _⟩ => ⟨1, by decide⟩
def q8Inv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | ⟨6, _⟩ => ⟨7, by decide⟩ | ⟨7, _⟩ => ⟨6, by decide⟩
def Q8Group : FinGroup 8 where
  add := q8Mul
  neg := q8Inv
  zero := ⟨0, by decide⟩
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
def v4Xor (x y : Nat) : Nat := (x ^^^ y) % 4
def a4Rot (c v : Nat) : Nat := if v == 0 then 0 else ((v - 1 + c) % 3) + 1
theorem a4_v_assoc : ∀ (c1 c2 : Fin 3) (v1 v2 v3 : Fin 4),
    v4Xor (v4Xor v1.val (a4Rot c1.val v2.val)) (a4Rot ((c1.val + c2.val) % 3) v3.val) =
    v4Xor v1.val (a4Rot c1.val (v4Xor v2.val (a4Rot c2.val v3.val))) := by decide
theorem v4Xor_lt4 (a b : Nat) : v4Xor a b < 4 := Nat.mod_lt _ lt_0_4
def A4Group : FinGroup 12 where
  add x y :=
    let c1 := x.val / 4; let v1 := x.val % 4; let c2 := y.val / 4; let v2 := y.val % 4
    ⟨((c1 + c2) % 3) * 4 + v4Xor v1 (a4Rot c1 v2), mul_add_lt (Nat.mod_lt _ lt_0_3) (v4Xor_lt4 _ _)⟩
  neg x :=
    let c := x.val / 4; let v := x.val % 4; let ci := (3 - c) % 3
    ⟨ci * 4 + a4Rot ci v % 4, mul_add_lt (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_4)⟩
  zero := ⟨0, lt_0_12⟩
  add_assoc a b c := by
    apply Fin.ext
    have hc1 : a.val / 4 < 3 := Nat.div_lt_of_lt_mul (Nat.mul_comm 3 4 ▸ a.isLt)
    have hc2 : b.val / 4 < 3 := Nat.div_lt_of_lt_mul (Nat.mul_comm 3 4 ▸ b.isLt)
    have hv1 : a.val % 4 < 4 := Nat.mod_lt _ lt_0_4; have hv2 : b.val % 4 < 4 := Nat.mod_lt _ lt_0_4; have hv3 : c.val % 4 < 4 := Nat.mod_lt _ lt_0_4
    dsimp only; rw [div_add_mod_eq lt_0_4 (v4Xor_lt4 _ _), mod_add_mod_eq (v4Xor_lt4 _ _), div_add_mod_eq lt_0_4 (v4Xor_lt4 _ _), mod_add_mod_eq (v4Xor_lt4 _ _)]
    have hC : ((a.val / 4 + b.val / 4) % 3 + c.val / 4) % 3 = (a.val / 4 + (b.val / 4 + c.val / 4) % 3) % 3 := by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rw [hC, a4_v_assoc ⟨a.val / 4, hc1⟩ ⟨b.val / 4, hc2⟩ ⟨a.val % 4, hv1⟩ ⟨b.val % 4, hv2⟩ ⟨c.val % 4, hv3⟩]
  zero_add := by decide
  add_neg := by decide
def dic3AddVal (x y : Nat) : Nat :=
  let k1 := x / 6; let i1 := x % 6; let k2 := y / 6; let i2 := y % 6
  if k1 == 0 then k2 * 6 + (i1 + i2) % 6 else (1 - k2) * 6 + (i1 + 6 - i2 + 3 * k2) % 6
theorem dic3AddVal_lt12 : ∀ x y : Fin 12, dic3AddVal x.val y.val < 12 := by decide
theorem dic3_assoc_val : ∀ x y z : Fin 12,
    dic3AddVal (dic3AddVal x.val y.val) z.val = dic3AddVal x.val (dic3AddVal y.val z.val) := by decide
def Dic3Group : FinGroup 12 where
  add x y := ⟨dic3AddVal x.val y.val, dic3AddVal_lt12 x y⟩
  neg x :=
    let k := x.val / 6; let i := x.val % 6
    if k == 0 then ⟨(6 - i) % 6, Nat.lt_of_lt_of_le (Nat.mod_lt _ lt_0_6) (Nat.le_add_right 6 6)⟩
    else ⟨6 + (i + 3) % 6, Nat.add_lt_add_left (Nat.mod_lt _ lt_0_6) 6⟩
  zero := ⟨0, lt_0_12⟩
  add_assoc a b c := Fin.ext (dic3_assoc_val a b c)
  zero_add := by decide
  add_neg := by decide
def f21Pow2 (c : Nat) : Nat := if c == 0 then 1 else if c == 1 then 2 else 4
theorem f21_pow2_mul : ∀ c1 c2 : Fin 3, (f21Pow2 c1.val * f21Pow2 c2.val) % 7 = f21Pow2 ((c1.val + c2.val) % 3) := by decide
theorem f21_a_assoc (c1 c2 : Fin 3) (a1 a2 a3 : Nat) :
    ((a1 + f21Pow2 c1.val * a2) % 7 + f21Pow2 ((c1.val + c2.val) % 3) * a3) % 7 =
    (a1 + f21Pow2 c1.val * ((a2 + f21Pow2 c2.val * a3) % 7)) % 7 := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod a1, Nat.add_mod a1 (f21Pow2 c1.val * _), Nat.mul_mod (f21Pow2 c1.val), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, ← Nat.mul_assoc]
  have h1 : (f21Pow2 c1.val * a2 + f21Pow2 ((c1.val + c2.val) % 3) * a3) % 7 = (f21Pow2 c1.val * a2 + f21Pow2 c1.val * f21Pow2 c2.val * a3) % 7 := by
    rw [Nat.add_mod, Nat.add_mod (f21Pow2 c1.val * a2), Nat.mul_mod (f21Pow2 c1.val * f21Pow2 c2.val), f21_pow2_mul c1 c2, Nat.mul_mod_mod]
  rw [h1]
def F21Group : FinGroup 21 where
  add x y :=
    let c1 := x.val / 7; let a1 := x.val % 7; let c2 := y.val / 7; let a2 := y.val % 7
    ⟨((c1 + c2) % 3) * 7 + (a1 + f21Pow2 c1 * a2) % 7, mul_add_lt (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_7)⟩
  neg x :=
    let c := x.val / 7; let a := x.val % 7; let ci := (3 - c) % 3
    ⟨ci * 7 + (28 - f21Pow2 ci * a) % 7, mul_add_lt (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_7)⟩
  zero := ⟨0, lt_0_21⟩
  add_assoc a b c := by
    apply Fin.ext
    have hc1 : a.val / 7 < 3 := Nat.div_lt_of_lt_mul (Nat.mul_comm 3 7 ▸ a.isLt)
    have hc2 : b.val / 7 < 3 := Nat.div_lt_of_lt_mul (Nat.mul_comm 3 7 ▸ b.isLt)
    dsimp only; rw [div_add_mod_eq lt_0_7 (Nat.mod_lt _ lt_0_7), mod_add_mod_eq (Nat.mod_lt _ lt_0_7), div_add_mod_eq lt_0_7 (Nat.mod_lt _ lt_0_7), mod_add_mod_eq (Nat.mod_lt _ lt_0_7)]
    have hC : ((a.val / 7 + b.val / 7) % 3 + c.val / 7) % 3 = (a.val / 7 + (b.val / 7 + c.val / 7) % 3) % 3 := by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rw [hC, f21_a_assoc ⟨a.val / 7, hc1⟩ ⟨b.val / 7, hc2⟩ (a.val % 7) (b.val % 7) (c.val % 7)]
  zero_add := by decide
  add_neg := by decide
theorem heis3_z_mod : ∀ (x1 x2 y2 y3 : Fin 3),
    (x1.val * y2.val + (x1.val + x2.val) % 3 * y3.val) % 3 = (x2.val * y3.val + x1.val * ((y2.val + y3.val) % 3)) % 3 := by decide
theorem heis3_pack_lt27 {x y z : Nat} (hx : x < 3) (hy : y < 3) (hz : z < 3) : 9 * x + 3 * y + z < 27 :=
  Nat.add_assoc (9 * x) (3 * y) z ▸ mul_add_lt' hx (mul_add_lt' hy hz)
theorem heis3_pack_div9 (x y z : Nat) (_hx : x < 3) (hy : y < 3) (hz : z < 3) : (9 * x + 3 * y + z) / 9 = x := by
  rw [Nat.add_assoc, Nat.mul_add_div lt_0_9, Nat.div_eq_of_lt (mul_add_lt' hy hz), Nat.add_zero]
theorem heis3_pack_div3 (x y z : Nat) (_hx : x < 3) (hy : y < 3) (hz : z < 3) : ((9 * x + 3 * y + z) / 3) % 3 = y := by
  have h1 : 9 * x + 3 * y = 3 * (3 * x + y) := by rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [h1, Nat.mul_add_div lt_0_3, Nat.div_eq_of_lt hz, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
theorem heis3_pack_mod3 (x y z : Nat) (_hx : x < 3) (_hy : y < 3) (hz : z < 3) : (9 * x + 3 * y + z) % 3 = z := by
  have h1 : 9 * x + 3 * y = 3 * (3 * x + y) := by rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
theorem heis3_mod3_drop_mid (a b c : Nat) : (a + b % 3 + c) % 3 = (a + b + c) % 3 := by
  rw [← Nat.mod_add_mod (a + b % 3), Nat.add_mod_mod, Nat.mod_add_mod]
theorem heis3_mod3_drop_two (a b c : Nat) : (a % 3 + b % 3 + c) % 3 = (a + b + c) % 3 := by
  rw [← Nat.mod_add_mod (a % 3 + b % 3), Nat.mod_add_mod a, Nat.add_mod_mod a, Nat.mod_add_mod]
theorem heis3_assoc_coords (x1 y1 z1 x2 y2 z2 x3 y3 z3 : Fin 3) :
    let ab := 9 * ((x1.val + x2.val) % 3) + 3 * ((y1.val + y2.val) % 3) + (z1.val + z2.val + x1.val * y2.val) % 3
    let bc := 9 * ((x2.val + x3.val) % 3) + 3 * ((y2.val + y3.val) % 3) + (z2.val + z3.val + x2.val * y3.val) % 3
    9 * ((ab / 9 + x3.val) % 3) + 3 * (((ab / 3) % 3 + y3.val) % 3) + (ab % 3 + z3.val + ab / 9 * y3.val) % 3 =
    9 * ((x1.val + bc / 9) % 3) + 3 * ((y1.val + (bc / 3) % 3) % 3) + (z1.val + bc % 3 + x1.val * ((bc / 3) % 3)) % 3 := by
  dsimp only
  have hlt1 := Nat.mod_lt (x1.val + x2.val) lt_0_3; have hlt2 := Nat.mod_lt (y1.val + y2.val) lt_0_3; have hlt3 := Nat.mod_lt (z1.val + z2.val + x1.val * y2.val) lt_0_3
  have hlt4 := Nat.mod_lt (x2.val + x3.val) lt_0_3; have hlt5 := Nat.mod_lt (y2.val + y3.val) lt_0_3; have hlt6 := Nat.mod_lt (z2.val + z3.val + x2.val * y3.val) lt_0_3
  rw [heis3_pack_div9 _ _ _ hlt1 hlt2 hlt3, heis3_pack_div3 _ _ _ hlt1 hlt2 hlt3, heis3_pack_mod3 _ _ _ hlt1 hlt2 hlt3, heis3_pack_div9 _ _ _ hlt4 hlt5 hlt6, heis3_pack_div3 _ _ _ hlt4 hlt5 hlt6, heis3_pack_mod3 _ _ _ hlt4 hlt5 hlt6]
  have hX : ((x1.val + x2.val) % 3 + x3.val) % 3 = (x1.val + (x2.val + x3.val) % 3) % 3 := by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hY : ((y1.val + y2.val) % 3 + y3.val) % 3 = (y1.val + (y2.val + y3.val) % 3) % 3 := by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hZ : ((z1.val + z2.val + x1.val * y2.val) % 3 + z3.val + (x1.val + x2.val) % 3 * y3.val) % 3 = (z1.val + (z2.val + z3.val + x2.val * y3.val) % 3 + x1.val * ((y2.val + y3.val) % 3)) % 3 := by
    have hreL : ∀ u v w p q : Nat, (u + v + p) + (w + q) = (u + v + w) + (p + q) := fun u v w p q => by
      rw [Nat.add_assoc (u + v), Nat.add_comm p (w + q), Nat.add_assoc w q p, Nat.add_comm q p, ← Nat.add_assoc (u + v)]
    have hreR : ∀ u v w p q : Nat, (u + (v + w + p)) + q = (u + v + w) + (p + q) := fun u v w p q => by
      rw [← Nat.add_assoc u (v + w) p, ← Nat.add_assoc u v w, Nat.add_assoc]
    rw [Nat.add_assoc ((z1.val + z2.val + x1.val * y2.val) % 3), Nat.mod_add_mod, hreL, heis3_mod3_drop_mid, hreR, Nat.add_mod, Nat.add_mod (z1.val + z2.val + z3.val), heis3_z_mod x1 x2 y2 y3]
  rw [hX, hY, hZ]
def Heis3Group : FinGroup 27 where
  add a b :=
    let x1 := a.val / 9; let y1 := (a.val / 3) % 3; let z1 := a.val % 3; let x2 := b.val / 9; let y2 := (b.val / 3) % 3; let z2 := b.val % 3
    ⟨9 * ((x1 + x2) % 3) + 3 * ((y1 + y2) % 3) + (z1 + z2 + x1 * y2) % 3, heis3_pack_lt27 (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_3)⟩
  neg a :=
    let x := a.val / 9; let y := (a.val / 3) % 3; let z := a.val % 3
    ⟨9 * ((3 - x) % 3) + 3 * ((3 - y) % 3) + (6 - z + x * y) % 3, heis3_pack_lt27 (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_3) (Nat.mod_lt _ lt_0_3)⟩
  zero := ⟨0, lt_0_27⟩
  add_assoc a b c := by
    apply Fin.ext; exact heis3_assoc_coords
      ⟨a.val / 9, Nat.div_lt_of_lt_mul (Nat.mul_comm 3 9 ▸ a.isLt)⟩ ⟨(a.val / 3) % 3, Nat.mod_lt _ lt_0_3⟩ ⟨a.val % 3, Nat.mod_lt _ lt_0_3⟩
      ⟨b.val / 9, Nat.div_lt_of_lt_mul (Nat.mul_comm 3 9 ▸ b.isLt)⟩ ⟨(b.val / 3) % 3, Nat.mod_lt _ lt_0_3⟩ ⟨b.val % 3, Nat.mod_lt _ lt_0_3⟩
      ⟨c.val / 9, Nat.div_lt_of_lt_mul (Nat.mul_comm 3 9 ▸ c.isLt)⟩ ⟨(c.val / 3) % 3, Nat.mod_lt _ lt_0_3⟩ ⟨c.val % 3, Nat.mod_lt _ lt_0_3⟩
  zero_add := by decide
  add_neg := by decide
def etaHeis3 : Fin 27 → Fin 27 := fun a =>
  let x := a.val / 9; let y := (a.val / 3) % 3; let z := a.val % 3
  ⟨9 * ((x + y) % 3) + 3 * x + (2 * z + 2 * x * x + x * y) % 3, heis3_pack_lt27 (Nat.mod_lt _ lt_0_3) (Nat.div_lt_of_lt_mul (Nat.mul_comm 3 9 ▸ a.isLt)) (Nat.mod_lt _ lt_0_3)⟩
def thetaHeis3 (x : Fin 27) : Fin 27 :=
  match x.val with
  | 0  => ⟨0, by decide⟩  | 1  => ⟨3, by decide⟩  | 2  => ⟨6, by decide⟩ | 3  => ⟨2, by decide⟩  | 4  => ⟨5, by decide⟩  | 5  => ⟨8, by decide⟩ | 6  => ⟨1, by decide⟩  | 7  => ⟨18, by decide⟩ | 8  => ⟨15, by decide⟩ | 9  => ⟨19, by decide⟩ | 10 => ⟨25, by decide⟩ | 11 => ⟨22, by decide⟩ | 12 => ⟨7, by decide⟩  | 13 => ⟨26, by decide⟩ | 14 => ⟨20, by decide⟩ | 15 => ⟨21, by decide⟩ | 16 => ⟨24, by decide⟩ | 17 => ⟨14, by decide⟩
  | 18 => ⟨4, by decide⟩  | 19 => ⟨10, by decide⟩ | 20 => ⟨17, by decide⟩ | 21 => ⟨23, by decide⟩ | 22 => ⟨13, by decide⟩ | 23 => ⟨11, by decide⟩ | 24 => ⟨12, by decide⟩ | 25 => ⟨16, by decide⟩ | 26 => ⟨9, by decide⟩ | _  => ⟨0, by decide⟩
end
end QLDF.MCOQLS
namespace QLDF.SpectrumHadamard
open QLDF.Algebra QLDF.QuantumLatin
@[expose] public section
def isNQR23 (d : Nat) : Bool :=
  !(d == 0 || d == 1 || d == 2 || d == 3 || d == 4 || d == 6 ||
    d == 8 || d == 9 || d == 12 || d == 13 || d == 16 || d == 18)
def b23Flag (i j : Fin 23) : Bool := isNQR23 ((j.val + 23 - i.val) % 23)
def sigma23 (r : Fin 23) : Fin 23 :=
  if r.val = 1 then ⟨2, by decide⟩ else if r.val = 2 then ⟨1, by decide⟩ else r
section B23Proof
variable {K : Type} [StarField K]
def matB23 (a : K) : Fin 23 → Fin 23 → K :=
  fun i j => if b23Flag i j then a else 1
def qls23 (s23 a : K) : Fin 23 → Fin 23 → Vec K 23 :=
  phiHadamard s23 (matB23 a) (fun r j => matB23 a (sigma23 r) j)
end B23Proof
def isNQR7 (d : Nat) : Bool := !(d == 0 || d == 1 || d == 2 || d == 4)
def b7Flag (i j : Fin 7) : Bool := isNQR7 ((j.val + 7 - i.val) % 7)
def permB7 : Fin 7 → Fin 7
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨6, by decide⟩ | ⟨6, _⟩ => ⟨4, by decide⟩ | x => x
section B7Proof
variable {K : Type} [StarField K]
def matB7 (a : K) : Fin 7 → Fin 7 → K := fun i j => if b7Flag i j then a else 1
def qls7Bjorck (s7 a : K) : Fin 7 → Fin 7 → Vec K 7 :=
  phiHadamard s7 (matB7 a) (fun r j => StarRing.star (matB7 a (permB7 r) j))
end B7Proof
def p7Exp : Fin 7 → Fin 7 → Nat
  | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 4 | ⟨1, _⟩, ⟨3, _⟩ => 5 | ⟨1, _⟩, ⟨4, _⟩ => 3 | ⟨1, _⟩, ⟨5, _⟩ => 3 | ⟨1, _⟩, ⟨6, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 4 | ⟨2, _⟩, ⟨2, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => 3 | ⟨2, _⟩, ⟨4, _⟩ => 5 | ⟨2, _⟩, ⟨5, _⟩ => 3 | ⟨2, _⟩, ⟨6, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => 5 | ⟨3, _⟩, ⟨2, _⟩ => 3 | ⟨3, _⟩, ⟨3, _⟩ => 1 | ⟨3, _⟩, ⟨4, _⟩ => 4 | ⟨3, _⟩, ⟨5, _⟩ => 1 | ⟨3, _⟩, ⟨6, _⟩ => 3
  | ⟨4, _⟩, ⟨1, _⟩ => 3 | ⟨4, _⟩, ⟨2, _⟩ => 5 | ⟨4, _⟩, ⟨3, _⟩ => 4 | ⟨4, _⟩, ⟨4, _⟩ => 1 | ⟨4, _⟩, ⟨5, _⟩ => 1 | ⟨4, _⟩, ⟨6, _⟩ => 3 | ⟨5, _⟩, ⟨1, _⟩ => 3 | ⟨5, _⟩, ⟨2, _⟩ => 3 | ⟨5, _⟩, ⟨3, _⟩ => 1 | ⟨5, _⟩, ⟨4, _⟩ => 1 | ⟨5, _⟩, ⟨5, _⟩ => 4 | ⟨5, _⟩, ⟨6, _⟩ => 5 | ⟨6, _⟩, ⟨1, _⟩ => 1 | ⟨6, _⟩, ⟨2, _⟩ => 1 | ⟨6, _⟩, ⟨3, _⟩ => 3 | ⟨6, _⟩, ⟨4, _⟩ => 3 | ⟨6, _⟩, ⟨5, _⟩ => 5 | ⟨6, _⟩, ⟨6, _⟩ => 4 | _, _ => 0
def permP7 : Fin 7 → Fin 7
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | x => x
section P7Proof
variable {K : Type} [StarField K]
def matP7 (w : K) : Fin 7 → Fin 7 → K := fun i j => npowK w (p7Exp i j)
def qls7Petrescu (s7 w : K) : Fin 7 → Fin 7 → Vec K 7 :=
  phiHadamard s7 (matP7 w) (fun r j => StarRing.star (matP7 w (permP7 r) j))
end P7Proof
end
end QLDF.SpectrumHadamard
namespace QLDF.SpectrumClosures
open QLDF.Algebra QLDF.QuantumLatin
@[expose] public section
variable {K : Type} [StarField K]
def d5_11_P (z : K) : Fin 4 → K
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => z | ⟨2, _⟩ => 1 | ⟨3, _⟩ => npowK z 3
def d5_11_V (z a b : K) : Fin 4 → Fin 4 → K
  | ⟨0, _⟩, ⟨0, _⟩ => a | ⟨0, _⟩, ⟨1, _⟩ => a | ⟨0, _⟩, ⟨3, _⟩ => b | ⟨1, _⟩, ⟨0, _⟩ => b | ⟨1, _⟩, ⟨1, _⟩ => b * npowK z 3 | ⟨1, _⟩, ⟨3, _⟩ => -(a * (z + npowK z 4) * npowK z 4) | ⟨2, _⟩, ⟨0, _⟩ => a | ⟨2, _⟩, ⟨1, _⟩ => a * z | ⟨2, _⟩, ⟨3, _⟩ => b * npowK z 3 | ⟨3, _⟩, ⟨2, _⟩ => 1 | _, _ => 0
def d5_11 (z a b : K) : Fin 5 → Fin 5 → Vec K 4 :=
  cyclicSchurPunctured (d5_11_P z) (d5_11_V z a b)
def mult5 : Fin 4 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 3
def invMult5 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, lt_0_4⟩ | ⟨1, _⟩ => ⟨1, lt_1_4⟩ | ⟨2, _⟩ => ⟨3, lt_3_4⟩ | ⟨3, _⟩ => ⟨2, lt_2_4⟩
def dft4Inv (I : K) (h : Fin 4 → K) (k : Fin 4) : K :=
  StarField.inv (ofNatK 4) * finSum 4 (fun j => npowK I (k.val * j.val) * h j)
def d5_20_P (z : K) : Fin 4 → K := fun r => npowK z (mult5 r)
def d5_20_V (I : K) (h : Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun d r => dft4Inv I h ⟨((invMult5 d).val + r.val) % 4, Nat.mod_lt _ lt_0_4⟩
def realO4_V (c1 s1 c3 s3 r0 r1 : K) : Fin 4 → Vec K 4
  | ⟨0, _⟩ => fun t => match t with | ⟨0,_⟩ => r1*c1 | ⟨1,_⟩ => -(r1*s1) | ⟨2,_⟩ => r0*c3 | ⟨3,_⟩ => -(r0*s3)
  | ⟨1, _⟩ => fun t => match t with | ⟨0,_⟩ => -(r0*c3) | ⟨1,_⟩ => r0*s3 | ⟨2,_⟩ => r1*c1 | ⟨3,_⟩ => -(r1*s1)
  | ⟨2, _⟩ => fun t => match t with | ⟨0,_⟩ => -(r0*c3) | ⟨1,_⟩ => -(r0*s3) | ⟨2,_⟩ => r1*c1 | ⟨3,_⟩ => r1*s1
  | ⟨3, _⟩ => fun t => match t with | ⟨0,_⟩ => r1*c1 | ⟨1,_⟩ => r1*s1 | ⟨2,_⟩ => r0*c3 | ⟨3,_⟩ => r0*s3
def p4Apply (I : K) (j : Nat) (v : Vec K 5) (t : Fin 5) : K :=
  if t.val = 0 then v t
  else if t.val = 1 then npowK I j * v t
  else if t.val = 2 then npowK (-(1 : K)) j * v t
  else if t.val = 3 then npowK (-I) j * v t
  else v t
def embed5 (v : Vec K 5) : Vec K 7 := fun r => if hr : r.val < 5 then v ⟨r.val, hr⟩ else 0
def embed2 (v : Vec K 2) : Vec K 7 := fun r => if hr : r.val < 5 then 0 else v ⟨r.val - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) r.isLt⟩
def comp34QLS7 (I : K)
    (v u a : Fin 3 → Vec K 5) (w2 w3 : Vec K 5)
    (e f : Fin 2 → Vec K 2) : Fin 7 → Fin 7 → Vec K 7 :=
  fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then
        if i.val = j.val then embed5 (a ⟨i.val, hi⟩)
        else if (j.val + 3 - i.val) % 3 = 1 then embed2 (e ⟨0, by decide⟩)
        else embed2 (e ⟨1, by decide⟩)
      else embed5 (p4Apply I (j.val - 3) (v ⟨i.val, hi⟩))
    else
      if hj : j.val < 3 then embed5 (p4Apply I (i.val - 3) (u ⟨j.val, hj⟩))
      else
        let d := ((j.val - 3) + 4 - (i.val - 3)) % 4
        if d = 0 then embed2 (f ⟨0, by decide⟩)
        else if d = 1 then embed5 (p4Apply I (j.val - 3) w3)
        else if d = 2 then embed5 (p4Apply I (j.val - 3) w2)
        else embed2 (f ⟨1, by decide⟩)
def v7OpenSet : List Nat := [24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45]
def v7CoveredByBridge (c : Nat) : Bool :=
  let v1 := [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,28,29,30,31,32]
  let v2 := [3, 5, 6, 7, 8]
  v1.any fun a => v2.any fun b => a + b == c
def v9OpenSet : List Nat := [34, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74]
def v9CoveredByBridge54 (c : Nat) : Bool :=
  let s5 := [5, 7, 12, 21, 24, 25]
  let v1 := s5.flatMap fun a => s5.map fun b => a + b - 5
  let v2 := [8, 10, 12, 15, 17, 19, 20, 22, 24, 26, 27, 28, 34, 36]
  v1.any fun a => v2.any fun b => a + b == c
end
end QLDF.SpectrumClosures
namespace Challenge
open QLDF.Algebra
open QLDF.QuantumLatin
open QLDF.MCISQLSCrystals
open QLDF.MCOQLS
open QLDF.SpectrumHadamard
open QLDF.SpectrumClosures
@[expose] public section
abbrev Stmt_QLS23_Card528 : Prop := ∀ {K : Type} [StarField K] {s23 a : K}, StarRing.star s23 * s23 = ofNatK 23 → s23 ≠ 0 → StarRing.star a * a = 1 → ofNatK 6 * (a * a) + ofNatK 11 * a + ofNatK 6 = 0 →
  ofNatK (K := K) 5 ≠ 0 → ofNatK (K := K) 11 ≠ 0 → ofNatK (K := K) 23 ≠ 0 → IsQLS (qls23 s23 a) ∧ HasCardinality (qls23 s23 a) 528
abbrev Stmt_QLS7_Card41 : Prop := ∀ {K : Type} [StarField K] {s7 a : K}, StarRing.star s7 * s7 = ofNatK 7 → s7 ≠ 0 → StarRing.star a * a = 1 → ofNatK 2 * (a * a) + ofNatK 3 * a + ofNatK 2 = 0 →
  ofNatK (K := K) 3 ≠ 0 → ofNatK (K := K) 7 ≠ 0 → IsQLS (qls7Bjorck s7 a) ∧ HasCardinality (qls7Bjorck s7 a) 41
abbrev Stmt_QLS7_Card45 : Prop := ∀ {K : Type} [StarField K] {s7 w : K}, StarRing.star s7 * s7 = ofNatK 7 → s7 ≠ 0 → StarRing.star w * w = 1 → w * w + -w + 1 = 0 → ofNatK (K := K) 2 ≠ 0 → ofNatK (K := K) 3 ≠ 0 →
  IsQLS (qls7Petrescu s7 w) ∧ HasCardinality (qls7Petrescu s7 w) 45
abbrev Stmt_D5_Card11 : Prop := ∀ {K : Type} [StarField K] (z a b : K), npowK z 5 = 1 → StarRing.star z = npowK z 4 → 1 + z + npowK z 2 + npowK z 3 + npowK z 4 = 0 → StarRing.star a = a → StarRing.star b = b →
  a * a = (b * b) * (z + npowK z 4) → ofNatK 2 * (a * a) + b * b = 1 → IsPuncturedArray (d5_11 z a b) ∧ IsQLS (diagExt (d5_11 z a b))
abbrev Stmt_D5_Card20 : Prop := ∀ {K : Type} [StarField K] (I z : K), ofNatK (K := K) 4 ≠ 0 → I * I = -(1 : K) → StarRing.star I = -I → npowK z 5 = 1 → StarRing.star z = npowK z 4 →
  ∀ (h hd : Fin 4 → K), (∀ k : Fin 4, StarRing.star (h k) * h k = 1) → (∀ k : Fin 4, StarRing.star (hd k) * hd k = 1) → (∀ k : Fin 4, npowK z (5 - mult5 k) * dft4Inv I h k = dft4Inv I hd k) → IsPuncturedArray (cyclicSchurPunctured (d5_20_P z) (d5_20_V I h))
abbrev Stmt_QLS7_RealO4_And_Comp34 : Prop := (∀ {K : Type} [StarField K] (c1 s1 c3 s3 r0 r1 : K), StarRing.star c1 = c1 → StarRing.star s1 = s1 → StarRing.star c3 = c3 → StarRing.star s3 = s3 →
  StarRing.star r0 = r0 → StarRing.star r1 = r1 → c1 * c1 + s1 * s1 = 1 → c3 * c3 + s3 * s3 = 1 → r0 * r0 + r1 * r1 = 1 → (r0 * r0) * (c3 * c3) + (r1 * r1) * (c1 * c1) = (r0 * r0) * (s3 * s3) + (r1 * r1) * (s1 * s1) →
  IsONB (realO4_V c1 s1 c3 s3 r0 r1)) ∧ (∀ {K : Type} [StarField K] (I : K), I * I = -(1 : K) → StarRing.star I = -I →
  ∀ (v u a : Fin 3 → Vec K 5) (w2 w3 : Vec K 5) (e f : Fin 2 → Vec K 2), IsONB e → IsONB f → (∀ k : Fin 3, IsONB (fun t : Fin 5 => if t.val = 0 then a k else p4Apply I (t.val - 1) (v k))) → (∀ k : Fin 3, IsONB (fun t : Fin 5 => if t.val = 0 then a k else p4Apply I (t.val - 1) (u k))) → IsONB (fun t : Fin 5 => match t with
  | ⟨0,_⟩ => u ⟨0, lt_0_3⟩ | ⟨1,_⟩ => u ⟨1, lt_1_3⟩ | ⟨2,_⟩ => u ⟨2, lt_2_3⟩
  | ⟨3,_⟩ => p4Apply I 2 w2   | ⟨4,_⟩ => p4Apply I 1 w3) → IsONB (fun t : Fin 5 => match t with
  | ⟨0,_⟩ => v ⟨0, lt_0_3⟩ | ⟨1,_⟩ => v ⟨1, lt_1_3⟩ | ⟨2,_⟩ => v ⟨2, lt_2_3⟩ | ⟨3,_⟩ => w2               | ⟨4,_⟩ => w3) → IsQLS (comp34QLS7 I v u a w2 w3 e f))
abbrev Stmt_Bridge_IsQLS : Prop := ∀ {K : Type} [StarField K] {k : Nat} {A B : Fin (k + 1) → Fin (k + 1) → Vec K (k + 1)} {C : Fin k → Fin k → Vec K k} {D : Fin (k + 1) → Fin (k + 1) → Vec K k},
  IsQLS A → IsQLS B → IsQLS C → IsPuncturedArray D →
  ∀ (ph : Fin (k + 1) → K), (∀ i, StarRing.star (ph i) * ph i = 1) → (∀ i : Fin (k + 1), B i ⟨k, Nat.lt_succ_self k⟩ = smulVec (ph i) (A ⟨k, Nat.lt_succ_self k⟩ i)) → IsQLS (bridgeQLS A B C D)
abbrev Stmt_Spectrum_All101 : Prop := v7OpenSet.all (fun c => v7CoveredByBridge c || c == 37 || c == 39 || c == 38 || c == 40 || c == 42 || c == 41 || c == 45) = true ∧ v9OpenSet.all v9CoveredByBridge54 = true ∧
  (∀ c : Nat, 11 ≤ c → c ≤ 119 → c ≠ 12 → ∃ v1 v2 : Nat, (6 ≤ v1 ∧ v1 ≤ 66 ∧ v1 ≠ 7) ∧ (v2 = 5 ∨ v2 = 30 ∨ v2 = 53) ∧ v1 + v2 = c) ∧ 19 + 13 + 68 + 1 = 101
abbrev Stmt_MCISQLS_7_Family : Prop := ∀ {K : Type} [StarField K] (a b c : K), StarRing.star a = a → StarRing.star b = b → StarRing.star c = c → a ≠ 0 → b ≠ 0 → c ≠ 0 → ofNatK 3 * (a * a) + b * b + c * c = 1 → (a - b) * c = a * (a + b) →
  IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 lt_0_7) (matM7 a b c))
abbrev Stmt_MCISQLS_7_RatK : Prop := IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 7 lt_0_7) (matM7 (ofNatK (K := RatK) 2 * StarField.inv (ofNatK 7)) (1 * StarField.inv (ofNatK 7))
  (ofNatK (K := RatK) 6 * StarField.inv (ofNatK 7))))
abbrev Stmt_MCISQLS_7_Genus0_Curve : Prop := ∀ {K : Type} [StarField K] (t : K), StarRing.star t = t → t ≠ 0 → t - 1 ≠ 0 → t + 1 ≠ 0 → ofNatK 2 * (t * t) - t + 1 ≠ 0 → let invD := StarField.inv (ofNatK 2 * (t * t) - t + 1)
  IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 lt_0_7) (matM7 (t * (t - 1) * invD) ((t - 1) * invD) (t * (t + 1) * invD)))
abbrev Stmt_MCISQLS_8_Complex : Prop := ∀ {K : Type} [StarField K] (I s5 s6 : K), I * I = -(1 : K) → StarRing.star I = -I → s5 * s5 = ofNatK 5 → StarRing.star s5 = s5 → s6 * s6 = ofNatK 6 → StarRing.star s6 = s6 → ofNatK (K := K) 6 ≠ 0 →
  IsMCISQLS (groupTensor (FinAbGroup.cyclic 8 lt_0_8) (matM8 I s5 s6))
abbrev Stmt_MCISQLS_9_Golden : Prop := ∀ {K : Type} [StarField K] (s5 : K), s5 * s5 = ofNatK 5 → StarRing.star s5 = s5 → ofNatK (K := K) 6 ≠ 0 → IsMCISQLS (groupTensor FinAbGroup.z3xz3 (matM9 s5))
abbrev Stmt_MCISQLS_MultiplicativeClosure : Prop := ∀ {K : Type} [StarField K] {n m : Nat} (hm : 0 < m) {A : Fin n → Fin n → Vec K n} {B C : Fin m → Fin m → Vec K m}, IsMCISQLS A → IsMCISQLS B → IsMCQLS C →
  IsMCISQLS (blockTensorMCISQLS hm A B C)
abbrev Stmt_MCOQLS_Obstructions_And_Witnesses : Prop := (∀ (k : Nat) (hk : 0 < k) (θ η : Fin (2 * k) → Fin (2 * k)), ¬ IsConstruction32Pair (ZModG (2 * k) (mul2_pos hk)) (mul2_pos hk) θ η) ∧
  (∀ θ η : Fin 3 → Fin 3, ¬ IsConstruction32Pair (ZModG 3 lt_0_3) lt_0_3 θ η) ∧ (∀ θ η : Fin 4 → Fin 4, ¬ IsConstruction32Pair Z2xZ2 lt_0_4 θ η) ∧
  (∀ θ η : Fin 5 → Fin 5, ¬ IsConstruction32Pair (ZModG 5 lt_0_5) lt_0_5 θ η) ∧ IsConstruction32Pair Z3xZ3 lt_0_9 thetaF9 etaF9 ∧ IsConstruction32Pair (ZModG 11 lt_0_11) lt_0_11 thetaZ11 etaZ11
abbrev Stmt_MCISQLS_11_Flat : Prop := (∀ {K : Type} [StarField K], ofNatK (K := K) 3 ≠ 0 → IsMCISQLS (groupTensor (FinAbGroup.cyclic 11 lt_0_11) (matM11 (K := K)))) ∧
  IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 11 lt_0_11) (matM11 (K := RatK)))
abbrev Stmt_MCOQLS_NonAbelian_Frontier : Prop := (∀ {n : Nat} {G : FinGroup n}, IsTwoSidedGroup G → ∀ {η : Fin n → Fin n}, IsGroupAut G η → (IsOrthomorphism G η ↔ ∀ x : Fin n, η x = x → x = G.zero)) ∧
  (∀ θ η : Fin 6 → Fin 6, ¬ IsConstruction32Pair S3Group lt_0_6 θ η) ∧ (∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair D4Group lt_0_8 θ η) ∧ (∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair Q8Group lt_0_8 θ η) ∧
  (∀ θ η : Fin 10 → Fin 10, ¬ IsConstruction32Pair D5Group lt_0_10 θ η) ∧ (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair A4Group lt_0_12 θ η) ∧ (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair D6Group lt_0_12 θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair Dic3Group lt_0_12 θ η) ∧ (∀ θ η : Fin 21 → Fin 21, ¬ IsConstruction32Pair F21Group lt_0_21 θ η) ∧ (∃ a b : Fin 27, Heis3Group.add a b ≠ Heis3Group.add b a) ∧
  IsConstruction32Pair Heis3Group lt_0_27 thetaHeis3 etaHeis3
end
end Challenge
namespace Palomar
open Challenge
@[expose] public section
theorem theorem_qls23_card_528 : Stmt_QLS23_Card528 := by sorry
theorem theorem_qls7_card_41 : Stmt_QLS7_Card41 := by sorry
theorem theorem_qls7_card_45 : Stmt_QLS7_Card45 := by sorry
theorem theorem_d5_card_11 : Stmt_D5_Card11 := by sorry
theorem theorem_d5_card_20 : Stmt_D5_Card20 := by sorry
theorem theorem_qls7_real_o4_and_comp34 : Stmt_QLS7_RealO4_And_Comp34 := by sorry
theorem theorem_bridge_isQLS : Stmt_Bridge_IsQLS := by sorry
theorem theorem_spectrum_all_101 : Stmt_Spectrum_All101 := by sorry
theorem theorem_mcisqls_7_family : Stmt_MCISQLS_7_Family := by sorry
theorem theorem_mcisqls_7_ratK : Stmt_MCISQLS_7_RatK := by sorry
theorem theorem_mcisqls_7_genus0_curve : Stmt_MCISQLS_7_Genus0_Curve := by sorry
theorem theorem_mcisqls_8_complex : Stmt_MCISQLS_8_Complex := by sorry
theorem theorem_mcisqls_9_golden : Stmt_MCISQLS_9_Golden := by sorry
theorem theorem_mcisqls_multiplicative_closure : Stmt_MCISQLS_MultiplicativeClosure := by sorry
theorem theorem_mcoqls_obstructions_and_witnesses : Stmt_MCOQLS_Obstructions_And_Witnesses := by sorry
theorem theorem_mcisqls_11_flat : Stmt_MCISQLS_11_Flat := by sorry
theorem theorem_mcoqls_nonabelian_frontier : Stmt_MCOQLS_NonAbelian_Frontier := by sorry
end
end Palomar
