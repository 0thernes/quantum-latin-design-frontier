module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Solution

/-!
# Constructive Non-Vacuity Witnesses (`NonVacuity.lean`)

Constructs explicit, concrete `StarField` instances (via generic quadratic extensions
`QuadK K d conjNeg` over `RatK = ℚ`) proving that EVERY universal `StarField` hypothesis
bundle in `Challenge.lean` / `Solution.lean` is inhabited by an explicit algebraic field:

1. `ℚ(√(-23))` inhabits `Stmt_QLS23_Card528` (`s23 = √(-23)`, `a = (-11 + √(-23))/12`).
2. `ℚ(√(-7))` inhabits `Stmt_QLS7_Card41` (`s7 = √(-7)`, `a = (-3 + √(-7))/4`).
3. `ℚ(√(-3))` inhabits `Stmt_QLS7_Card45` (`s7 = 2 + √(-3)`, `w = (1 + √(-3))/2`).
4. `ℚ = RatK` inhabits `Stmt_MCISQLS_7_Family` (`a = 2/7, b = 1/7, c = 6/7`).
5. `ℚ(√5)` inhabits `Stmt_MCISQLS_9_Golden` (`s5 = √5`).
6. `ℚ(√5, √6, i)` inhabits `Stmt_MCISQLS_8_Complex` (`I = i`, `s5 = √5`, `s6 = √6`).
7. `ℚ(i)` inhabits `qls4_c16` (`t1 = (3 + 4i)/5`, `t2 = (5 + 12i)/13`, Pythagorean unit circle!).
-/

namespace NonVacuity

open QLDF.Algebra
open QLDF.QuantumLatin
open QLDF.MCISQLSCrystals
open QLDF.SpectrumHadamard
open QLDF.SpectrumClosures

@[expose] public section

/-! ### 1. Generic Quadratic Extension `QuadK K d conjNeg` -/

/-- Quadratic extension `K[√d]` with `star (a, b) = (star a, ± star b)`. -/
structure QuadK (K : Type) (d : K) (conjNeg : Bool) where
  re : K
  im : K

namespace QuadK

variable {K : Type} [StarField K] {d : K} {conjNeg : Bool}

def zero : QuadK K d conjNeg := ⟨0, 0⟩
def one : QuadK K d conjNeg := ⟨1, 0⟩
def embed (x : K) : QuadK K d conjNeg := ⟨x, 0⟩
def gen : QuadK K d conjNeg := ⟨0, 1⟩

def add (x y : QuadK K d conjNeg) : QuadK K d conjNeg :=
  ⟨x.re + y.re, x.im + y.im⟩

def neg (x : QuadK K d conjNeg) : QuadK K d conjNeg :=
  ⟨-x.re, -x.im⟩

def mul (x y : QuadK K d conjNeg) : QuadK K d conjNeg :=
  ⟨x.re * y.re + d * (x.im * y.im), x.re * y.im + x.im * y.re⟩

def starQ (x : QuadK K d conjNeg) : QuadK K d conjNeg :=
  ⟨StarRing.star x.re, if conjNeg then -(StarRing.star x.im) else StarRing.star x.im⟩

def norm (x : QuadK K d conjNeg) : K :=
  x.re * x.re + -(d * (x.im * x.im))

def inv (x : QuadK K d conjNeg) : QuadK K d conjNeg :=
  let n := StarField.inv (norm x)
  ⟨x.re * n, (-x.im) * n⟩

omit [StarField K] in
@[ext] theorem ext {x y : QuadK K d conjNeg} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

abbrev mk_starRing (hd_star : StarRing.star d = d) : StarRing (QuadK K d conjNeg) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  star := starQ
  add_assoc a b c := by
    ext <;> exact StarRing.add_assoc _ _ _
  add_comm a b := by
    ext <;> exact StarRing.add_comm _ _
  zero_add a := by
    ext <;> exact StarRing.zero_add _
  add_neg a := by
    ext <;> exact StarRing.add_neg _
  mul_assoc a b c := by
    ext
    · change (a.re * b.re + d * (a.im * b.im)) * c.re + d * ((a.re * b.im + a.im * b.re) * c.im) =
             a.re * (b.re * c.re + d * (b.im * c.im)) + d * (a.im * (b.re * c.im + b.im * c.re))
      rw [right_distrib_k, right_distrib_k, StarRing.left_distrib, StarRing.left_distrib,
          StarRing.left_distrib, StarRing.left_distrib]
      have t1 : a.re * b.re * c.re = a.re * (b.re * c.re) := StarRing.mul_assoc _ _ _
      have t2 : d * (a.im * b.im) * c.re = d * (a.im * (b.im * c.re)) := by
        rw [StarRing.mul_assoc, StarRing.mul_assoc]
      have t3 : d * (a.re * b.im * c.im) = a.re * (d * (b.im * c.im)) := by
        rw [StarRing.mul_assoc a.re, StarRing.mul_comm d, StarRing.mul_assoc,
            StarRing.mul_comm (b.im * c.im) d]
      have t4 : d * (a.im * b.re * c.im) = d * (a.im * (b.re * c.im)) := by
        rw [StarRing.mul_assoc]
      rw [t1, t2, t3, t4, StarRing.add_assoc, ← StarRing.add_assoc (d * (a.im * (b.im * c.re))),
          StarRing.add_comm (d * (a.im * (b.im * c.re))) (a.re * (d * (b.im * c.im))),
          StarRing.add_assoc (a.re * (d * (b.im * c.im))),
          StarRing.add_comm (d * (a.im * (b.im * c.re))), ← StarRing.add_assoc]
    · change (a.re * b.re + d * (a.im * b.im)) * c.im + (a.re * b.im + a.im * b.re) * c.re =
             a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + d * (b.im * c.im))
      rw [right_distrib_k, right_distrib_k, StarRing.left_distrib, StarRing.left_distrib]
      have t1 : a.re * b.re * c.im = a.re * (b.re * c.im) := StarRing.mul_assoc _ _ _
      have t2 : d * (a.im * b.im) * c.im = a.im * (d * (b.im * c.im)) := by
        rw [StarRing.mul_comm d (a.im * b.im), StarRing.mul_assoc a.im, StarRing.mul_assoc a.im,
            StarRing.mul_comm b.im d, StarRing.mul_assoc d]
      have t3 : a.re * b.im * c.re = a.re * (b.im * c.re) := StarRing.mul_assoc _ _ _
      have t4 : a.im * b.re * c.re = a.im * (b.re * c.re) := StarRing.mul_assoc _ _ _
      rw [t1, t2, t3, t4, add_four_swap, StarRing.add_comm (a.im * (d * (b.im * c.im)))]
  mul_comm a b := by
    ext
    · change a.re * b.re + d * (a.im * b.im) = b.re * a.re + d * (b.im * a.im)
      rw [StarRing.mul_comm a.re b.re, StarRing.mul_comm a.im b.im]
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
      rw [StarRing.mul_comm a.re b.im, StarRing.mul_comm a.im b.re, StarRing.add_comm]
  one_mul a := by
    ext
    · change 1 * a.re + d * (0 * a.im) = a.re
      rw [StarRing.one_mul, zero_mul_k, mul_zero_k, add_zero_k]
    · change 1 * a.im + 0 * a.re = a.im
      rw [StarRing.one_mul, zero_mul_k, add_zero_k]
  left_distrib a b c := by
    ext
    · change a.re * (b.re + c.re) + d * (a.im * (b.im + c.im)) =
             (a.re * b.re + d * (a.im * b.im)) + (a.re * c.re + d * (a.im * c.im))
      rw [StarRing.left_distrib, StarRing.left_distrib, StarRing.left_distrib, add_four_swap]
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
             (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      rw [StarRing.left_distrib, StarRing.left_distrib, add_four_swap]
  star_zero := by
    ext
    · exact StarRing.star_zero
    · cases conjNeg
      · change StarRing.star (0 : K) = 0; exact StarRing.star_zero
      · change -(StarRing.star (0 : K)) = 0; rw [StarRing.star_zero, neg_zero_k]
  star_one := by
    ext
    · exact StarRing.star_one
    · cases conjNeg
      · change StarRing.star (0 : K) = 0; exact StarRing.star_zero
      · change -(StarRing.star (0 : K)) = 0; rw [StarRing.star_zero, neg_zero_k]
  star_add a b := by
    ext
    · exact StarRing.star_add a.re b.re
    · cases conjNeg
      · change StarRing.star (a.im + b.im) = StarRing.star a.im + StarRing.star b.im
        exact StarRing.star_add a.im b.im
      · change -(StarRing.star (a.im + b.im)) = -(StarRing.star a.im) + -(StarRing.star b.im)
        rw [StarRing.star_add, neg_add_distrib_k]
  star_mul a b := by
    ext
    · cases conjNeg
      · change StarRing.star (a.re * b.re + d * (a.im * b.im)) =
               StarRing.star a.re * StarRing.star b.re + d * (StarRing.star a.im * StarRing.star b.im)
        rw [StarRing.star_add, StarRing.star_mul, StarRing.star_mul, StarRing.star_mul, hd_star]
      · change StarRing.star (a.re * b.re + d * (a.im * b.im)) =
               StarRing.star a.re * StarRing.star b.re + d * (-(StarRing.star a.im) * -(StarRing.star b.im))
        rw [StarRing.star_add, StarRing.star_mul, StarRing.star_mul, StarRing.star_mul, hd_star,
            neg_mul_k (StarRing.star a.im), mul_neg_k (StarRing.star a.im), neg_neg_k]
    · cases conjNeg
      · change StarRing.star (a.re * b.im + a.im * b.re) =
               StarRing.star a.re * StarRing.star b.im + StarRing.star a.im * StarRing.star b.re
        rw [StarRing.star_add, StarRing.star_mul, StarRing.star_mul]
      · change -(StarRing.star (a.re * b.im + a.im * b.re)) =
               StarRing.star a.re * -(StarRing.star b.im) + -(StarRing.star a.im) * StarRing.star b.re
        rw [StarRing.star_add, StarRing.star_mul, StarRing.star_mul, neg_add_distrib_k, mul_neg_k, neg_mul_k]
  star_star a := by
    ext
    · exact StarRing.star_star a.re
    · cases conjNeg
      · change StarRing.star (StarRing.star a.im) = a.im; exact StarRing.star_star a.im
      · change -(StarRing.star (-(StarRing.star a.im))) = a.im
        rw [star_neg_k, StarRing.star_star, neg_neg_k]

abbrev mk_starField (hd_star : StarRing.star d = d)
    (hns : ∀ a b : K, a * a + -(d * (b * b)) = 0 → a = 0 ∧ b = 0) :
    StarField (QuadK K d conjNeg) :=
  letI : StarRing (QuadK K d conjNeg) := mk_starRing hd_star
  { toStarRing := inferInstance
    inv := inv
    one_ne_zero := fun h => StarField.one_ne_zero (congrArg QuadK.re h)
    mul_inv := fun x hx => by
      have hn : norm x ≠ 0 := fun hz => by
        have ⟨h1, h2⟩ := hns x.re x.im hz
        exact hx (ext h1 h2)
      ext
      · change x.re * (x.re * StarField.inv (norm x)) + d * (x.im * ((-x.im) * StarField.inv (norm x))) = 1
        rw [← StarRing.mul_assoc, neg_mul_k x.im, mul_neg_k x.im, mul_neg_k d,
            ← StarRing.mul_assoc x.im x.im, ← StarRing.mul_assoc d (x.im * x.im), ← neg_mul_k, ← right_distrib_k]
        exact StarField.mul_inv (norm x) hn
      · change x.re * ((-x.im) * StarField.inv (norm x)) + x.im * (x.re * StarField.inv (norm x)) = 0
        rw [← StarRing.mul_assoc, ← StarRing.mul_assoc, mul_neg_k, neg_mul_k,
            StarRing.mul_comm x.im x.re, neg_add_k]
    inv_zero := by
      ext
      · change 0 * StarField.inv (norm (zero (K := K) (d := d) (conjNeg := conjNeg))) = 0
        exact zero_mul_k _
      · change (-0) * StarField.inv (norm (zero (K := K) (d := d) (conjNeg := conjNeg))) = 0
        rw [neg_zero_k, zero_mul_k]
    star_inv := fun x => by
      have hns_eq : norm (starQ x) = StarRing.star (norm x) := by
        cases conjNeg <;>
          simp [norm, starQ, StarRing.star_add, star_neg_k, StarRing.star_mul, hd_star,
                neg_mul_k, mul_neg_k, neg_neg_k]
      ext
      · change StarRing.star (x.re * StarField.inv (norm x)) =
               StarRing.star x.re * StarField.inv (norm (starQ x))
        rw [StarRing.star_mul, StarField.star_inv, hns_eq]
      · cases conjNeg
        · change StarRing.star ((-x.im) * StarField.inv (norm x)) =
                 (-(StarRing.star x.im)) * StarField.inv (norm (starQ x))
          rw [StarRing.star_mul, star_neg_k, StarField.star_inv, hns_eq]
        · change -(StarRing.star ((-x.im) * StarField.inv (norm x))) =
                 (-(-(StarRing.star x.im))) * StarField.inv (norm (starQ x))
          rw [StarRing.star_mul, star_neg_k, StarField.star_inv, hns_eq,
              neg_mul_k, neg_neg_k, neg_neg_k] }

theorem embed_add (hd : StarRing.star d = d) (x y : K) :
    letI := mk_starRing (conjNeg := conjNeg) hd
    embed (d := d) (conjNeg := conjNeg) (x + y) = embed x + embed y := by
  ext
  · rfl
  · exact (StarRing.zero_add 0).symm

theorem embed_ofNat (hd : StarRing.star d = d) (n : Nat) :
    letI := mk_starRing (conjNeg := conjNeg) hd
    ofNatK (K := QuadK K d conjNeg) n = embed (ofNatK n) := by
  letI := mk_starRing (conjNeg := conjNeg) hd
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [ofNatK, ih]
    exact (embed_add hd (ofNatK k) 1).symm

theorem embed_ne_zero {x : K} (hx : x ≠ 0) :
    embed (d := d) (conjNeg := conjNeg) x ≠ zero :=
  fun h => hx (congrArg QuadK.re h)

end QuadK

/-! ### 2. Arithmetic Non-Square Proofs over `Int` and `RatK` -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := by grind
    rw [← h3]; exact Int.mul_nonneg h2 h2

private theorem int_sq_add_pos_sq_zero {k : Int} (hk : 0 < k) {x y : Int}
    (h : x * x + k * (y * y) = 0) : x = 0 ∧ y = 0 := by
  have hx : 0 ≤ x * x := int_sq_nonneg x
  have hy : 0 ≤ y * y := int_sq_nonneg y
  have hky : 0 ≤ k * (y * y) := Int.mul_nonneg (by omega) hy
  have hx0 : x * x = 0 := by omega
  have hky0 : k * (y * y) = 0 := by omega
  have hy0 : y * y = 0 := (Int.mul_eq_zero.mp hky0).resolve_left (by omega)
  exact ⟨(Int.mul_eq_zero.mp hx0).elim id id, (Int.mul_eq_zero.mp hy0).elim id id⟩

theorem ratK_hns_neg (k : Nat) (hk : 0 < k) :
    ∀ a b : RatK, a * a + -(-(ofNatK k) * (b * b)) = 0 → a = 0 ∧ b = 0 := by
  intro a b
  refine Quotient.inductionOn₂ a b fun x y h => ?_
  rw [RatK.ofNatK_eq] at h
  have heq := Quotient.exact h
  change ((x.num * x.num) * ((1 * (y.den * y.den))) +
          (-((-(k : Int)) * (y.num * y.num))) * (x.den * x.den)) * 1 =
         0 * ((x.den * x.den) * (1 * (y.den * y.den))) at heq
  have hsq : (x.num * y.den) * (x.num * y.den) + (k : Int) * ((y.num * x.den) * (y.num * x.den)) = 0 := by
    grind
  have ⟨h1, h2⟩ := int_sq_add_pos_sq_zero (by omega : (0 : Int) < k) hsq
  have hx0 : x.num = 0 := (Int.mul_eq_zero.mp h1).resolve_right y.den_ne
  have hy0 : y.num = 0 := (Int.mul_eq_zero.mp h2).resolve_right x.den_ne
  constructor <;> apply Quotient.sound
  · change x.num * 1 = 0 * x.den; omega
  · change y.num * 1 = 0 * y.den; omega

theorem nat_sq_eq_mul_prime (p : Nat) (hp : 1 < p)
    (hmod : ∀ r : Fin p, (r.val * r.val) % p = 0 → r.val = 0) :
    ∀ n m : Nat, n * n = p * (m * m) → n = 0 ∧ m = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    by_cases hn0 : n = 0
    · subst hn0
      have hm2 : m * m = 0 := by
        rcases Nat.mul_eq_zero.mp h.symm with h0 | h0
        · omega
        · exact h0
      exact ⟨rfl, (Nat.mul_eq_zero.mp hm2).elim id id⟩
    · have hnr : (n % p * (n % p)) % p = 0 := by
        have h1 : (n * n) % p = 0 := by rw [h, Nat.mul_mod_right]
        rw [← Nat.mul_mod]; exact h1
      have hdiv_n : n % p = 0 := hmod ⟨n % p, Nat.mod_lt n (by omega)⟩ hnr
      let n' := n / p
      have hn_eq : n = p * n' := by
        have hd := Nat.div_add_mod n p
        dsimp only [n']; omega
      have hm_eq : m * m = p * (n' * n') := by
        have h1 : p * (p * (n' * n')) = p * (m * m) := by
          have : (p * n') * (p * n') = p * (p * (n' * n')) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm n' p n', ← Nat.mul_assoc]
          rw [← this, ← hn_eq]; exact h
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h1.symm
      have hmr : (m % p * (m % p)) % p = 0 := by
        have h1 : (m * m) % p = 0 := by rw [hm_eq, Nat.mul_mod_right]
        rw [← Nat.mul_mod]; exact h1
      have hdiv_m : m % p = 0 := hmod ⟨m % p, Nat.mod_lt m (by omega)⟩ hmr
      let m' := m / p
      have hm_eq2 : m = p * m' := by
        have hd := Nat.div_add_mod m p
        dsimp only [m']; omega
      have hsub : n' * n' = p * (m' * m') := by
        have h1 : p * (p * (m' * m')) = p * (n' * n') := by
          have : (p * m') * (p * m') = p * (p * (m' * m')) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm m' p m', ← Nat.mul_assoc]
          rw [← this, ← hm_eq2]; exact hm_eq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h1.symm
      have hlt : n' < n := Nat.div_lt_self (by omega) hp
      have ⟨hn'0, _⟩ := ih n' hlt m' hsub
      rw [hn'0, Nat.mul_zero] at hn_eq
      exact absurd hn_eq hn0

theorem ratK_hns_pos_sqfree (p : Nat) (hp : 1 < p)
    (hmod : ∀ r : Fin p, (r.val * r.val) % p = 0 → r.val = 0) :
    ∀ a b : RatK, a * a + -(ofNatK p * (b * b)) = 0 → a = 0 ∧ b = 0 := by
  intro a b
  refine Quotient.inductionOn₂ a b fun x y h => ?_
  rw [RatK.ofNatK_eq] at h
  have heq := Quotient.exact h
  change ((x.num * x.num) * (1 * (y.den * y.den)) +
          (-((p : Int) * (y.num * y.num))) * (x.den * x.den)) * 1 =
         0 * ((x.den * x.den) * (1 * (y.den * y.den))) at heq
  have hsq : (x.num * y.den) * (x.num * y.den) = (p : Int) * ((y.num * x.den) * (y.num * x.den)) := by
    grind
  have hnat : (x.num * y.den).natAbs * (x.num * y.den).natAbs =
              p * ((y.num * x.den).natAbs * (y.num * x.den).natAbs) := by
    have h1 : (((x.num * y.den).natAbs * (x.num * y.den).natAbs : Nat) : Int) = (x.num * y.den) * (x.num * y.den) := by
      rw [← Int.natAbs_mul]; exact Int.natAbs_of_nonneg (int_sq_nonneg _)
    have h2 : (((y.num * x.den).natAbs * (y.num * x.den).natAbs : Nat) : Int) = (y.num * x.den) * (y.num * x.den) := by
      rw [← Int.natAbs_mul]; exact Int.natAbs_of_nonneg (int_sq_nonneg _)
    have h3 : ((p * ((y.num * x.den).natAbs * (y.num * x.den).natAbs) : Nat) : Int) =
              (p : Int) * ((y.num * x.den) * (y.num * x.den)) := by
      rw [Int.natCast_mul, h2]
    omega
  have ⟨h1, h2⟩ := nat_sq_eq_mul_prime p hp hmod _ _ hnat
  have h1z : x.num * y.den = 0 := Int.natAbs_eq_zero.mp h1
  have h2z : y.num * x.den = 0 := Int.natAbs_eq_zero.mp h2
  have hx0 : x.num = 0 := (Int.mul_eq_zero.mp h1z).resolve_right y.den_ne
  have hy0 : y.num = 0 := (Int.mul_eq_zero.mp h2z).resolve_right x.den_ne
  constructor <;> apply Quotient.sound
  · change x.num * 1 = 0 * x.den; omega
  · change y.num * 1 = 0 * y.den; omega

theorem ratK_sq_nonneg_sum4 {a b c d : RatK} (p q r : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : a * a + ofNatK p * (b * b) + ofNatK q * (c * c) + ofNatK r * (d * d) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.inductionOn₂ c d (fun z w h => ?_)) h
  rw [RatK.ofNatK_eq, RatK.ofNatK_eq, RatK.ofNatK_eq] at h
  have heq := Quotient.exact h
  change (((((x.num * x.num) * (1 * (y.den * y.den)) +
             ((p : Int) * (y.num * y.num)) * (x.den * x.den)) * (1 * (z.den * z.den)) +
            ((q : Int) * (z.num * z.num)) * ((x.den * x.den) * (1 * (y.den * y.den)))) * (1 * (w.den * w.den)) +
           ((r : Int) * (w.num * w.num)) * (((x.den * x.den) * (1 * (y.den * y.den))) * (1 * (z.den * z.den)))) * 1) =
         0 * ((((x.den * x.den) * (1 * (y.den * y.den))) * (1 * (z.den * z.den))) * (1 * (w.den * w.den))) at heq
  let X := x.num * y.den * z.den * w.den
  let Y := y.num * x.den * z.den * w.den
  let Z := z.num * x.den * y.den * w.den
  let W := w.num * x.den * y.den * z.den
  have hsum : X * X + (p : Int) * (Y * Y) + (q : Int) * (Z * Z) + (r : Int) * (W * W) = 0 := by
    dsimp only [X, Y, Z, W]; grind
  have hX0 := int_sq_nonneg X; have hY0 := int_sq_nonneg Y
  have hZ0 := int_sq_nonneg Z; have hW0 := int_sq_nonneg W
  have hpY : 0 ≤ (p : Int) * (Y * Y) := Int.mul_nonneg (by omega) hY0
  have hqZ : 0 ≤ (q : Int) * (Z * Z) := Int.mul_nonneg (by omega) hZ0
  have hrW : 0 ≤ (r : Int) * (W * W) := Int.mul_nonneg (by omega) hW0
  have eX : X = 0 := (Int.mul_eq_zero.mp (by omega : X * X = 0)).elim id id
  have eY : Y = 0 := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp (by omega : (p : Int) * (Y * Y) = 0)).resolve_left (by omega))).elim id id
  have eZ : Z = 0 := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp (by omega : (q : Int) * (Z * Z) = 0)).resolve_left (by omega))).elim id id
  have eW : W = 0 := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp (by omega : (r : Int) * (W * W) = 0)).resolve_left (by omega))).elim id id
  have hx0 : x.num = 0 := ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eX).resolve_right w.den_ne)).resolve_right z.den_ne)).resolve_right y.den_ne)
  have hy0 : y.num = 0 := ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eY).resolve_right w.den_ne)).resolve_right z.den_ne)).resolve_right x.den_ne)
  have hz0 : z.num = 0 := ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eZ).resolve_right w.den_ne)).resolve_right y.den_ne)).resolve_right x.den_ne)
  have hw0 : w.num = 0 := ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eW).resolve_right z.den_ne)).resolve_right y.den_ne)).resolve_right x.den_ne)
  refine ⟨Quotient.sound (by change x.num * 1 = 0 * x.den; omega),
          Quotient.sound (by change y.num * 1 = 0 * y.den; omega),
          Quotient.sound (by change z.num * 1 = 0 * z.den; omega),
          Quotient.sound (by change w.num * 1 = 0 * w.den; omega)⟩

/-! ### 3. Concrete Fields `ℚ(i)`, `ℚ(√(-3))`, `ℚ(√(-7))`, `ℚ(√(-23))`, `ℚ(√5)`, `ℚ(√5,√6,i)` -/

abbrev QI := QuadK RatK (-(1 : RatK)) true
abbrev Qm3 := QuadK RatK (-(ofNatK (K := RatK) 3)) true
abbrev Qm7 := QuadK RatK (-(ofNatK (K := RatK) 7)) true
abbrev Qm23 := QuadK RatK (-(ofNatK (K := RatK) 23)) true
abbrev Q5 := QuadK RatK (ofNatK (K := RatK) 5) false

instance : StarField QI := QuadK.mk_starField (by rfl) (ratK_hns_neg 1 (by decide))
instance : StarField Qm3 := QuadK.mk_starField (by rfl) (ratK_hns_neg 3 (by decide))
instance : StarField Qm7 := QuadK.mk_starField (by rfl) (ratK_hns_neg 7 (by decide))
instance : StarField Qm23 := QuadK.mk_starField (by rfl) (ratK_hns_neg 23 (by decide))
instance : StarField Q5 := QuadK.mk_starField (by rfl) (ratK_hns_pos_sqfree 5 (by decide) (by decide))

theorem q5_not_sq6 : ∀ a b : Q5, a * a + -(ofNatK (K := Q5) 6 * (b * b)) = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have h6 : ofNatK (K := Q5) 6 = QuadK.embed (ofNatK (K := RatK) 6) := QuadK.embed_ofNat rfl 6
  have h6re : (ofNatK (K := Q5) 6).re = ofNatK 6 := congrArg QuadK.re h6
  have h6im : (ofNatK (K := Q5) 6).im = 0 := congrArg QuadK.im h6
  have hre : a.re * a.re + ofNatK 5 * (a.im * a.im) + -(ofNatK 6 * (b.re * b.re + ofNatK 5 * (b.im * b.im))) = 0 := by
    have h1 := congrArg QuadK.re h
    change (a.re * a.re + ofNatK 5 * (a.im * a.im)) +
           -((ofNatK (K := Q5) 6).re * (b.re * b.re + ofNatK 5 * (b.im * b.im)) +
             ofNatK 5 * ((ofNatK (K := Q5) 6).im * (b.re * b.im + b.im * b.re))) = 0 at h1
    rw [h6re, h6im, zero_mul_k, mul_zero_k, add_zero_k] at h1
    exact h1
  -- Reduce to `b = 0` or `(a / b)^2 = 6` in `ℚ(√5)`!
  by_cases hb : b = 0
  · subst hb
    have hre0 : a.re * a.re + ofNatK 5 * (a.im * a.im) = 0 := by
      have : (0 : Q5).re = 0 ∧ (0 : Q5).im = 0 := ⟨rfl, rfl⟩
      simpa [this.1, this.2, zero_mul_k, mul_zero_k, add_zero_k, neg_zero_k] using hre
    have hsq0 : a.re * a.re + ofNatK 5 * (a.im * a.im) + ofNatK 1 * (0 * 0) + ofNatK 1 * (0 * 0) = 0 := by
      simpa [zero_mul_k, mul_zero_k, add_zero_k] using hre0
    have ⟨h1, h2, _, _⟩ := ratK_sq_nonneg_sum4 5 1 1 (by decide) (by decide) (by decide) hsq0
    exact ⟨QuadK.ext h1 h2, rfl⟩
  · exfalso
    let q : Q5 := a * StarField.inv b
    have hq2 : q * q = ofNatK (K := Q5) 6 := by
      have hab : a * a = ofNatK (K := Q5) 6 * (b * b) := eq_of_sub_eq_zero h
      have hbinv := StarField.mul_inv b hb
      calc q * q = (a * a) * (StarField.inv b * StarField.inv b) := mul_four_swap a (StarField.inv b) a (StarField.inv b)
        _ = ofNatK 6 * ((b * StarField.inv b) * (b * StarField.inv b)) := by
              rw [hab, StarRing.mul_assoc, mul_four_swap b b (StarField.inv b) (StarField.inv b)]
        _ = ofNatK 6 := by rw [hbinv, StarRing.one_mul, mul_one_k]
    have h6 : ofNatK (K := Q5) 6 = QuadK.embed (ofNatK (K := RatK) 6) := QuadK.embed_ofNat rfl 6
    rw [h6] at hq2
    have hq_re : q.re * q.re + ofNatK 5 * (q.im * q.im) = ofNatK 6 := congrArg QuadK.re hq2
    have hq_im : q.re * q.im + q.im * q.re = 0 := congrArg QuadK.im hq2
    have h2qr : ofNatK (K := RatK) 2 * (q.re * q.im) = 0 := by
      have : ofNatK (K := RatK) 2 * (q.re * q.im) = q.re * q.im + q.im * q.re := by
        change (0 + 1 + 1) * (q.re * q.im) = q.re * q.im + q.im * q.re
        rw [StarRing.zero_add, right_distrib_k, StarRing.one_mul, StarRing.mul_comm q.im q.re]
      rw [this]; exact hq_im
    have hqr0 : q.re * q.im = 0 := (mul_eq_zero_iff.mp h2qr).resolve_left (RatK.ofNatK_ne_zero (by decide))
    rcases mul_eq_zero_iff.mp hqr0 with hr0 | hi0
    · rw [hr0, zero_mul_k, StarRing.zero_add] at hq_re
      -- `5 * q.im^2 = 6` -> `(5 * q.im)^2 = 30`, impossible mod 3 (`2 ∣ 30`, `30` squarefree)!
      have h30 : (ofNatK 5 * q.im) * (ofNatK 5 * q.im) + -(ofNatK 30 * (1 * 1)) = 0 := by
        have h25 : ofNatK (K := RatK) 5 * (ofNatK 5 * (q.im * q.im)) = ofNatK 30 := by
          rw [hq_re]; apply Quotient.sound; change (5 * 6) * 1 = 30 * (1 * 1); decide
        have h55 : (ofNatK 5 * q.im) * (ofNatK 5 * q.im) = ofNatK 5 * (ofNatK 5 * (q.im * q.im)) := by
          rw [mul_four_swap, StarRing.mul_assoc]
        rw [h55, h25, mul_one_k, mul_one_k, StarRing.add_neg]
      have ⟨_, h10⟩ := ratK_hns_pos_sqfree 30 (by decide) (by decide) _ _ h30
      exact StarField.one_ne_zero h10
    · rw [hi0, zero_mul_k, mul_zero_k, add_zero_k] at hq_re
      have h6z : q.re * q.re + -(ofNatK 6 * (1 * 1)) = 0 := by
        rw [hq_re, mul_one_k, mul_one_k, StarRing.add_neg]
      have ⟨_, h10⟩ := ratK_hns_pos_sqfree 6 (by decide) (by decide) _ _ h6z
      exact StarField.one_ne_zero h10

abbrev Q56 := QuadK Q5 (ofNatK (K := Q5) 6) false

instance : StarField Q56 := QuadK.mk_starField (star_ofNatK 6) q5_not_sq6

theorem q56_hns_neg1 : ∀ a b : Q56, a * a + -(-(1 : Q56) * (b * b)) = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have hab : a * a + b * b = 0 := by
    simpa [neg_mul_k, StarRing.one_mul, neg_neg_k] using h
  have h1 : a.re * a.re + ofNatK 6 * (a.im * a.im) + (b.re * b.re + ofNatK 6 * (b.im * b.im)) = 0 :=
    congrArg QuadK.re hab
  have h6 : ofNatK (K := Q5) 6 = QuadK.embed (ofNatK (K := RatK) 6) := QuadK.embed_ofNat rfl 6
  have h6re : (ofNatK (K := Q5) 6).re = ofNatK 6 := congrArg QuadK.re h6
  have h6im : (ofNatK (K := Q5) 6).im = 0 := congrArg QuadK.im h6
  have h2 := congrArg QuadK.re h1
  change ((a.re.re * a.re.re + ofNatK 5 * (a.re.im * a.re.im)) +
          ((ofNatK (K := Q5) 6).re * (a.im.re * a.im.re + ofNatK 5 * (a.im.im * a.im.im)) +
           ofNatK 5 * ((ofNatK (K := Q5) 6).im * (a.im.re * a.im.im + a.im.im * a.im.re)))) +
         ((b.re.re * b.re.re + ofNatK 5 * (b.re.im * b.re.im)) +
          ((ofNatK (K := Q5) 6).re * (b.im.re * b.im.re + ofNatK 5 * (b.im.im * b.im.im)) +
           ofNatK 5 * ((ofNatK (K := Q5) 6).im * (b.im.re * b.im.im + b.im.im * b.im.re)))) = 0 at h2
  rw [h6re, h6im] at h2
  -- Extract sum of 8 nonnegative rational squares = 0!
  have h8 :
      ((a.re.re * a.re.re + ofNatK 5 * (a.re.im * a.re.im)) +
       (ofNatK 6 * (a.im.re * a.im.re) + ofNatK 30 * (a.im.im * a.im.im))) +
      ((b.re.re * b.re.re + ofNatK 5 * (b.re.im * b.re.im)) +
       (ofNatK 6 * (b.im.re * b.im.re) + ofNatK 30 * (b.im.im * b.im.im))) = 0 := by
    have h65 : ofNatK (K := RatK) 6 * ofNatK 5 = ofNatK 30 := by
      rw [RatK.ofNatK_eq, RatK.ofNatK_eq, RatK.ofNatK_eq]
      apply Quotient.sound; change (6 * 5 : Int) * 1 = 30 * (1 * 1); decide
    simpa [zero_mul_k, mul_zero_k, add_zero_k, StarRing.left_distrib, ← StarRing.mul_assoc, h65] using h2
  -- Split the 8-term sum into two nonneg halves via `Quotient.inductionOn`? Even simpler: helper for 2+2!
  -- Wait: use `ratK_sq_nonneg_sum4` twice after showing each half = 0? No, just prove each of 8 = 0 directly via a 2-sum lemma!
  -- Actually: `sA + sB = 0` where `sA ≥ 0, sB ≥ 0` over `RatK`! Let's prove `a.re.re = 0 ...` using `QuadK.ext`!
  -- Define `ratNonneg (r : RatK) : Prop`!
  have hpos_sum : ∀ {x y : RatK},
      (∃ (u v : Int) (hv : v ≠ 0), x = RatK.mk u v hv ∧ 0 ≤ u * v) →
      (∃ (u v : Int) (hv : v ≠ 0), y = RatK.mk u v hv ∧ 0 ≤ u * v) →
      x + y = 0 → x = 0 ∧ y = 0 := by
    intro x y ⟨u1, v1, hv1, hx, h1p⟩ ⟨u2, v2, hv2, hy, h2p⟩ hxy
    subst hx; subst hy
    have heq := Quotient.exact hxy
    change (u1 * v2 + u2 * v1) * 1 = 0 * (v1 * v2) at heq
    have hv1sq : 0 < v1 * v1 := by
      have h0 := int_sq_nonneg v1
      have hne : v1 * v1 ≠ 0 := Int.mul_ne_zero hv1 hv1
      omega
    have hv2sq : 0 < v2 * v2 := by
      have h0 := int_sq_nonneg v2
      have hne : v2 * v2 ≠ 0 := Int.mul_ne_zero hv2 hv2
      omega
    have hmul : (u1 * v1) * (v2 * v2) + (u2 * v2) * (v1 * v1) = 0 := by grind
    have ht1 : 0 ≤ (u1 * v1) * (v2 * v2) := Int.mul_nonneg h1p (by omega)
    have ht2 : 0 ≤ (u2 * v2) * (v1 * v1) := Int.mul_nonneg h2p (by omega)
    have hu1 : u1 = 0 := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp (by omega : (u1 * v1) * (v2 * v2) = 0)).resolve_right (by omega))).resolve_right hv1
    have hu2 : u2 = 0 := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp (by omega : (u2 * v2) * (v1 * v1) = 0)).resolve_right (by omega))).resolve_right hv2
    exact ⟨Quotient.sound (by change u1 * 1 = 0 * v1; omega),
           Quotient.sound (by change u2 * 1 = 0 * v2; omega)⟩
  have hnn_sq : ∀ (k : Nat) (x : RatK),
      ∃ (u v : Int) (hv : v ≠ 0), ofNatK k * (x * x) = RatK.mk u v hv ∧ 0 ≤ u * v := by
    intro k x
    refine Quotient.inductionOn x fun r => ?_
    refine ⟨(k : Int) * (r.num * r.num), 1 * (r.den * r.den), Int.mul_ne_zero (by decide) (Int.mul_ne_zero r.den_ne r.den_ne), ?_, ?_⟩
    · rw [RatK.ofNatK_eq]; rfl
    · have h1 := int_sq_nonneg r.num
      have h2 := int_sq_nonneg r.den
      have h3 : 0 ≤ (k : Int) * (r.num * r.num) := Int.mul_nonneg (by omega) h1
      exact Int.mul_nonneg h3 (by omega)
  have hnn_add : ∀ {x y : RatK},
      (∃ (u v : Int) (hv : v ≠ 0), x = RatK.mk u v hv ∧ 0 ≤ u * v) →
      (∃ (u v : Int) (hv : v ≠ 0), y = RatK.mk u v hv ∧ 0 ≤ u * v) →
      ∃ (u v : Int) (hv : v ≠ 0), x + y = RatK.mk u v hv ∧ 0 ≤ u * v := by
    intro x y ⟨u1, v1, hv1, hx, h1p⟩ ⟨u2, v2, hv2, hy, h2p⟩
    subst hx; subst hy
    refine ⟨u1 * v2 + u2 * v1, v1 * v2, Int.mul_ne_zero hv1 hv2, rfl, ?_⟩
    have hv1sq := int_sq_nonneg v1
    have hv2sq := int_sq_nonneg v2
    have ht1 : 0 ≤ (u1 * v1) * (v2 * v2) := Int.mul_nonneg h1p hv2sq
    have ht2 : 0 ≤ (u2 * v2) * (v1 * v1) := Int.mul_nonneg h2p hv1sq
    have hid : (u1 * v2 + u2 * v1) * (v1 * v2) = (u1 * v1) * (v2 * v2) + (u2 * v2) * (v1 * v1) := by grind
    omega
  have hnn1 : ∀ x : RatK, ∃ (u v : Int) (hv : v ≠ 0), x * x = RatK.mk u v hv ∧ 0 ≤ u * v := fun x => by
    have ⟨u, v, hv, heq, hle⟩ := hnn_sq 1 x
    have h1 : ofNatK (K := RatK) 1 * (x * x) = x * x := by
      change (0 + 1) * (x * x) = x * x; rw [StarRing.zero_add, StarRing.one_mul]
    rw [h1] at heq; exact ⟨u, v, hv, heq, hle⟩
  have hnnA := hnn_add (hnn_add (hnn1 a.re.re) (hnn_sq 5 a.re.im)) (hnn_add (hnn_sq 6 a.im.re) (hnn_sq 30 a.im.im))
  have hnnB := hnn_add (hnn_add (hnn1 b.re.re) (hnn_sq 5 b.re.im)) (hnn_add (hnn_sq 6 b.im.re) (hnn_sq 30 b.im.im))
  have ⟨hA0, hB0⟩ := hpos_sum hnnA hnnB h8
  have hA4 : a.re.re * a.re.re + ofNatK 5 * (a.re.im * a.re.im) + ofNatK 6 * (a.im.re * a.im.re) + ofNatK 30 * (a.im.im * a.im.im) = 0 := by
    rw [StarRing.add_assoc]; exact hA0
  have hB4 : b.re.re * b.re.re + ofNatK 5 * (b.re.im * b.re.im) + ofNatK 6 * (b.im.re * b.im.re) + ofNatK 30 * (b.im.im * b.im.im) = 0 := by
    rw [StarRing.add_assoc]; exact hB0
  have ⟨a1, a2, a3, a4⟩ := ratK_sq_nonneg_sum4 5 6 30 (by decide) (by decide) (by decide) hA4
  have ⟨b1, b2, b3, b4⟩ := ratK_sq_nonneg_sum4 5 6 30 (by decide) (by decide) (by decide) hB4
  exact ⟨QuadK.ext (QuadK.ext a1 a2) (QuadK.ext a3 a4), QuadK.ext (QuadK.ext b1 b2) (QuadK.ext b3 b4)⟩

abbrev Q56I := QuadK Q56 (-(1 : Q56)) true

instance : StarField Q56I := QuadK.mk_starField (by rw [star_neg_k, StarRing.star_one]) q56_hns_neg1

/-! ### 4. Concrete Non-Vacuity Instantiations of All Headline Theorems -/

private theorem ratSound {x y : PreRat} (h : x.num * y.den = y.num * x.den) :
    Quotient.mk preRatSetoid x = Quotient.mk preRatSetoid y :=
  Quotient.sound h

private theorem ratK_ofNat_embed_ne {d : RatK} {cn : Bool} (hd : StarRing.star d = d)
    {n : Nat} (hn : n ≠ 0) :
    letI := QuadK.mk_starRing (d := d) (conjNeg := cn) hd
    ofNatK (K := QuadK RatK d cn) n ≠ 0 := by
  letI := QuadK.mk_starRing (d := d) (conjNeg := cn) hd
  rw [QuadK.embed_ofNat hd n]
  exact QuadK.embed_ne_zero (RatK.ofNatK_ne_zero hn)

/-- Concrete `QLS(23)` of exact cardinality `528` instantiated over `ℚ(√(-23))`! -/
theorem nonvacuity_qls23_card_528 :
    ∃ (s23 a : Qm23), IsQLS (qls23 s23 a) ∧ HasCardinality (qls23 s23 a) 528 := by
  let s23 : Qm23 := QuadK.gen
  let a : Qm23 := ⟨RatK.mk (-11) 12 (by decide), RatK.mk 1 12 (by decide)⟩
  refine ⟨s23, a, Solution.theorem_qls23_card_528 (K := Qm23) (s23 := s23) (a := a) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · apply QuadK.ext
    · change 0 * 0 + -(ofNatK 23) * ((-1) * 1) = (ofNatK (K := Qm23) 23).re
      rw [QuadK.embed_ofNat (d := -(ofNatK 23)) (conjNeg := true) rfl 23]
      simp [QuadK.embed, zero_mul_k, StarRing.zero_add, mul_neg_k, neg_neg_k, mul_one_k]
    · change 0 * 1 + (-1) * 0 = (ofNatK (K := Qm23) 23).im
      rw [QuadK.embed_ofNat (d := -(ofNatK 23)) (conjNeg := true) rfl 23]
      simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]
  · intro h; exact StarField.one_ne_zero (congrArg QuadK.im h)
  · apply QuadK.ext
    · change RatK.mk (-11) 12 (by decide) * RatK.mk (-11) 12 (by decide) +
             -(ofNatK 23) * (-(RatK.mk 1 12 (by decide)) * RatK.mk 1 12 (by decide)) = 1
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change RatK.mk (-11) 12 (by decide) * RatK.mk 1 12 (by decide) +
             -(RatK.mk 1 12 (by decide)) * RatK.mk (-11) 12 (by decide) = 0
      apply ratSound; decide
  · have h6 := QuadK.embed_ofNat (d := -(ofNatK (K := RatK) 23)) (conjNeg := true) rfl 6
    have h11 := QuadK.embed_ofNat (d := -(ofNatK (K := RatK) 23)) (conjNeg := true) rfl 11
    rw [h6, h11]
    apply QuadK.ext
    · change (ofNatK 6 * (RatK.mk (-11) 12 (by decide) * RatK.mk (-11) 12 (by decide) +
               -(ofNatK 23) * (RatK.mk 1 12 (by decide) * RatK.mk 1 12 (by decide))) +
              -(ofNatK 23) * (0 * (RatK.mk (-11) 12 (by decide) * RatK.mk 1 12 (by decide) +
               RatK.mk 1 12 (by decide) * RatK.mk (-11) 12 (by decide)))) +
             (ofNatK 11 * RatK.mk (-11) 12 (by decide) + -(ofNatK 23) * (0 * RatK.mk 1 12 (by decide))) +
             ofNatK 6 = 0
      rw [RatK.ofNatK_eq, RatK.ofNatK_eq, RatK.ofNatK_eq]; apply ratSound; decide
    · change (ofNatK 6 * (RatK.mk (-11) 12 (by decide) * RatK.mk 1 12 (by decide) +
               RatK.mk 1 12 (by decide) * RatK.mk (-11) 12 (by decide)) +
              0 * (RatK.mk (-11) 12 (by decide) * RatK.mk (-11) 12 (by decide) +
               -(ofNatK 23) * (RatK.mk 1 12 (by decide) * RatK.mk 1 12 (by decide)))) +
             (ofNatK 11 * RatK.mk 1 12 (by decide) + 0 * RatK.mk (-11) 12 (by decide)) + 0 = 0
      rw [RatK.ofNatK_eq, RatK.ofNatK_eq, RatK.ofNatK_eq]; apply ratSound; decide
  · exact ratK_ofNat_embed_ne rfl (by decide)
  · exact ratK_ofNat_embed_ne rfl (by decide)
  · exact ratK_ofNat_embed_ne rfl (by decide)

/-- Concrete `QLS(7)` of exact cardinality `41` instantiated over `ℚ(√(-7))`! -/
theorem nonvacuity_qls7_card_41 :
    ∃ (s7 a : Qm7), IsQLS (qls7Bjorck s7 a) ∧ HasCardinality (qls7Bjorck s7 a) 41 := by
  let s7 : Qm7 := QuadK.gen
  let a : Qm7 := ⟨RatK.mk (-3) 4 (by decide), RatK.mk 1 4 (by decide)⟩
  refine ⟨s7, a, Solution.theorem_qls7_card_41 (K := Qm7) (s7 := s7) (a := a) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · apply QuadK.ext
    · change 0 * 0 + -(ofNatK 7) * ((-1) * 1) = (ofNatK (K := Qm7) 7).re
      rw [QuadK.embed_ofNat (d := -(ofNatK 7)) (conjNeg := true) rfl 7]
      simp [QuadK.embed, zero_mul_k, StarRing.zero_add, mul_neg_k, neg_neg_k, mul_one_k]
    · change 0 * 1 + (-1) * 0 = (ofNatK (K := Qm7) 7).im
      rw [QuadK.embed_ofNat (d := -(ofNatK 7)) (conjNeg := true) rfl 7]
      simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]
  · intro h; exact StarField.one_ne_zero (congrArg QuadK.im h)
  · apply QuadK.ext
    · change RatK.mk (-3) 4 (by decide) * RatK.mk (-3) 4 (by decide) +
             -(ofNatK 7) * (-(RatK.mk 1 4 (by decide)) * RatK.mk 1 4 (by decide)) = 1
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change RatK.mk (-3) 4 (by decide) * RatK.mk 1 4 (by decide) +
             -(RatK.mk 1 4 (by decide)) * RatK.mk (-3) 4 (by decide) = 0
      apply ratSound; decide
  · have h2 := QuadK.embed_ofNat (d := -(ofNatK (K := RatK) 7)) (conjNeg := true) rfl 2
    have h3 := QuadK.embed_ofNat (d := -(ofNatK (K := RatK) 7)) (conjNeg := true) rfl 3
    rw [h2, h3]
    apply QuadK.ext
    · change (ofNatK 2 * (RatK.mk (-3) 4 (by decide) * RatK.mk (-3) 4 (by decide) +
               -(ofNatK 7) * (RatK.mk 1 4 (by decide) * RatK.mk 1 4 (by decide))) +
              -(ofNatK 7) * (0 * (RatK.mk (-3) 4 (by decide) * RatK.mk 1 4 (by decide) +
               RatK.mk 1 4 (by decide) * RatK.mk (-3) 4 (by decide)))) +
             (ofNatK 3 * RatK.mk (-3) 4 (by decide) + -(ofNatK 7) * (0 * RatK.mk 1 4 (by decide))) +
             ofNatK 2 = 0
      rw [RatK.ofNatK_eq, RatK.ofNatK_eq, RatK.ofNatK_eq]; apply ratSound; decide
    · change (ofNatK 2 * (RatK.mk (-3) 4 (by decide) * RatK.mk 1 4 (by decide) +
               RatK.mk 1 4 (by decide) * RatK.mk (-3) 4 (by decide)) +
              0 * (RatK.mk (-3) 4 (by decide) * RatK.mk (-3) 4 (by decide) +
               -(ofNatK 7) * (RatK.mk 1 4 (by decide) * RatK.mk 1 4 (by decide)))) +
             (ofNatK 3 * RatK.mk 1 4 (by decide) + 0 * RatK.mk (-3) 4 (by decide)) + 0 = 0
      rw [RatK.ofNatK_eq, RatK.ofNatK_eq, RatK.ofNatK_eq]; apply ratSound; decide
  · exact ratK_ofNat_embed_ne rfl (by decide)
  · exact ratK_ofNat_embed_ne rfl (by decide)

/-- Concrete `QLS(7)` of exact cardinality `45` instantiated over `ℚ(√(-3))` (`s7 = 2 + √(-3)`)! -/
theorem nonvacuity_qls7_card_45 :
    ∃ (s7 w : Qm3), IsQLS (qls7Petrescu s7 w) ∧ HasCardinality (qls7Petrescu s7 w) 45 := by
  let s7 : Qm3 := ⟨RatK.ofInt 2, RatK.ofInt 1⟩
  let w : Qm3 := ⟨RatK.mk 1 2 (by decide), RatK.mk 1 2 (by decide)⟩
  refine ⟨s7, w, Solution.theorem_qls7_card_45 (K := Qm3) (s7 := s7) (w := w) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · apply QuadK.ext
    · change RatK.ofInt 2 * RatK.ofInt 2 + -(ofNatK 3) * (-(RatK.ofInt 1) * RatK.ofInt 1) = (ofNatK (K := Qm3) 7).re
      rw [QuadK.embed_ofNat (d := -(ofNatK 3)) (conjNeg := true) rfl 7, RatK.ofNatK_eq, RatK.ofNatK_eq]
      apply ratSound; decide
    · change RatK.ofInt 2 * RatK.ofInt 1 + -(RatK.ofInt 1) * RatK.ofInt 2 = (ofNatK (K := Qm3) 7).im
      rw [QuadK.embed_ofNat (d := -(ofNatK 3)) (conjNeg := true) rfl 7]
      apply ratSound; decide
  · intro h; exact StarField.one_ne_zero (congrArg QuadK.im h)
  · apply QuadK.ext
    · change RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) +
             -(ofNatK 3) * (-(RatK.mk 1 2 (by decide)) * RatK.mk 1 2 (by decide)) = 1
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) +
             -(RatK.mk 1 2 (by decide)) * RatK.mk 1 2 (by decide) = 0
      apply ratSound; decide
  · apply QuadK.ext
    · change (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) +
              -(ofNatK 3) * (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide))) +
             -(RatK.mk 1 2 (by decide)) + 1 = 0
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) +
              RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide)) +
             -(RatK.mk 1 2 (by decide)) + 0 = 0
      apply ratSound; decide
  · exact ratK_ofNat_embed_ne rfl (by decide)
  · exact ratK_ofNat_embed_ne rfl (by decide)

/-- Concrete `MCISQLS(7)` instantiated over `RatK = ℚ`! -/
theorem nonvacuity_mcisqls_7_ratK : Challenge.Stmt_MCISQLS_7_RatK :=
  Solution.theorem_mcisqls_7_ratK

/-- Concrete `MCISQLS(9)` Golden-Ratio crystal instantiated over `ℚ(√5)`! -/
theorem nonvacuity_mcisqls_9_golden :
    ∃ (s5 : Q5), IsMCISQLS (groupTensor FinAbGroup.z3xz3 (matM9 s5)) := by
  let s5 : Q5 := QuadK.gen
  refine ⟨s5, Solution.theorem_mcisqls_9_golden (K := Q5) s5 ?_ rfl (ratK_ofNat_embed_ne rfl (by decide))⟩
  apply QuadK.ext
  · change 0 * 0 + ofNatK 5 * (1 * 1) = (ofNatK (K := Q5) 5).re
    rw [QuadK.embed_ofNat (d := ofNatK 5) (conjNeg := false) rfl 5]
    simp [QuadK.embed, zero_mul_k, StarRing.zero_add, mul_one_k]
  · change 0 * 1 + 1 * 0 = (ofNatK (K := Q5) 5).im
    rw [QuadK.embed_ofNat (d := ofNatK 5) (conjNeg := false) rfl 5]
    simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]

/-- Concrete `MCISQLS(8)` Complex crystal instantiated over `ℚ(√5, √6, i)`! -/
theorem nonvacuity_mcisqls_8_complex :
    ∃ (I s5 s6 : Q56I), IsMCISQLS (groupTensor (FinAbGroup.cyclic 8 (by decide)) (matM8 I s5 s6)) := by
  let I : Q56I := QuadK.gen
  let s5 : Q56I := QuadK.embed (QuadK.embed QuadK.gen)
  let s6 : Q56I := QuadK.embed QuadK.gen
  have hs5_q5 : (QuadK.gen : Q5) * QuadK.gen = ofNatK 5 := by
    apply QuadK.ext
    · change 0 * 0 + ofNatK 5 * (1 * 1) = (ofNatK (K := Q5) 5).re
      rw [QuadK.embed_ofNat (d := ofNatK 5) (conjNeg := false) rfl 5]
      simp [QuadK.embed, zero_mul_k, StarRing.zero_add, mul_one_k]
    · change 0 * 1 + 1 * 0 = (ofNatK (K := Q5) 5).im
      rw [QuadK.embed_ofNat (d := ofNatK 5) (conjNeg := false) rfl 5]
      simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]
  have hs6_q56 : (QuadK.gen : Q56) * QuadK.gen = ofNatK 6 := by
    apply QuadK.ext
    · change 0 * 0 + ofNatK 6 * (1 * 1) = (ofNatK (K := Q56) 6).re
      rw [QuadK.embed_ofNat (d := ofNatK 6) (conjNeg := false) (star_ofNatK 6) 6]
      simp [QuadK.embed, zero_mul_k, StarRing.zero_add, mul_one_k]
    · change 0 * 1 + 1 * 0 = (ofNatK (K := Q56) 6).im
      rw [QuadK.embed_ofNat (d := ofNatK 6) (conjNeg := false) (star_ofNatK 6) 6]
      simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]
  refine ⟨I, s5, s6, Solution.theorem_mcisqls_8_complex (K := Q56I) I s5 s6 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · apply QuadK.ext
    · change 0 * 0 + -(1 : Q56) * (1 * 1) = -(1 : Q56)
      simp [zero_mul_k, StarRing.zero_add, mul_one_k]
    · change 0 * 1 + 1 * 0 = -(0 : Q56)
      simp [zero_mul_k, mul_zero_k, StarRing.zero_add, neg_zero_k]
  · apply QuadK.ext
    · change StarRing.star (0 : Q56) = -(0 : Q56); rw [StarRing.star_zero, neg_zero_k]
    · change -(StarRing.star (1 : Q56)) = -(1 : Q56); rw [StarRing.star_one]
  · apply QuadK.ext
    · change QuadK.embed (QuadK.gen : Q5) * QuadK.embed QuadK.gen + -(1 : Q56) * (0 * 0) =
             (ofNatK (K := Q56I) 5).re
      rw [QuadK.embed_ofNat (d := -(1 : Q56)) (conjNeg := true) (by rw [star_neg_k, StarRing.star_one]) 5,
          QuadK.embed_ofNat (d := ofNatK 6) (conjNeg := false) (star_ofNatK 6) 5]
      apply QuadK.ext
      · change (QuadK.gen : Q5) * QuadK.gen + ofNatK 6 * (0 * 0) + (-(1 : Q56) * (0 * 0)).re = ofNatK 5
        simp only [hs5_q5, mul_zero_k, add_zero_k]
        change ofNatK (K := Q5) 5 + 0 = ofNatK 5; exact add_zero_k _
      · change (QuadK.gen : Q5) * 0 + 0 * QuadK.gen + (-(1 : Q56) * (0 * 0)).im = 0
        simp only [zero_mul_k, mul_zero_k, add_zero_k]
        change (0 : Q5) + 0 = 0; exact add_zero_k _
    · change QuadK.embed (QuadK.gen : Q5) * 0 + 0 * QuadK.embed (QuadK.gen : Q5) = (ofNatK (K := Q56I) 5).im
      rw [QuadK.embed_ofNat (d := -(1 : Q56)) (conjNeg := true) (by rw [star_neg_k, StarRing.star_one]) 5]
      simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]
  · apply QuadK.ext
    · change StarRing.star (QuadK.embed (d := ofNatK 6) (conjNeg := false) (QuadK.gen : Q5)) =
             QuadK.embed QuadK.gen
      apply QuadK.ext
      · apply QuadK.ext <;> rfl
      · change StarRing.star (0 : Q5) = 0; exact StarRing.star_zero
    · change -(StarRing.star (0 : Q56)) = 0; rw [StarRing.star_zero, neg_zero_k]
  · apply QuadK.ext
    · change (QuadK.gen : Q56) * QuadK.gen + -(1 : Q56) * (0 * 0) = (ofNatK (K := Q56I) 6).re
      rw [QuadK.embed_ofNat (d := -(1 : Q56)) (conjNeg := true) (by rw [star_neg_k, StarRing.star_one]) 6]
      simp [QuadK.embed, hs6_q56, mul_zero_k, add_zero_k]
    · change (QuadK.gen : Q56) * 0 + 0 * (QuadK.gen : Q56) = (ofNatK (K := Q56I) 6).im
      rw [QuadK.embed_ofNat (d := -(1 : Q56)) (conjNeg := true) (by rw [star_neg_k, StarRing.star_one]) 6]
      simp [QuadK.embed, zero_mul_k, mul_zero_k, StarRing.zero_add]
  · apply QuadK.ext
    · change StarRing.star (QuadK.gen : Q56) = QuadK.gen
      apply QuadK.ext
      · change StarRing.star (0 : Q5) = 0; exact StarRing.star_zero
      · change StarRing.star (1 : Q5) = 1; exact StarRing.star_one
    · change -(StarRing.star (0 : Q56)) = 0; rw [StarRing.star_zero, neg_zero_k]
  · rw [QuadK.embed_ofNat (d := -(1 : Q56)) (conjNeg := true) (by rw [star_neg_k, StarRing.star_one]) 6,
        QuadK.embed_ofNat (d := ofNatK 6) (conjNeg := false) (star_ofNatK 6) 6]
    exact QuadK.embed_ne_zero (QuadK.embed_ne_zero (ratK_ofNat_embed_ne rfl (by decide)))

/-- Concrete `MCQLS(4)` instantiated over `ℚ(i)` using Pythagorean primes `(3+4i)/5` & `(5+12i)/13`! -/
theorem nonvacuity_qls4_c16 :
    ∃ (I t1 t2 : QI), IsQLS (qls4_c16 I t1 t2) := by
  let I : QI := QuadK.gen
  let t1 : QI := ⟨RatK.mk 3 5 (by decide), RatK.mk 4 5 (by decide)⟩
  let t2 : QI := ⟨RatK.mk 5 13 (by decide), RatK.mk 12 13 (by decide)⟩
  refine ⟨I, t1, t2, qls4_c16_isQLS I t1 t2 ?_ ?_ ?_ ?_ ?_⟩
  · exact ratK_ofNat_embed_ne rfl (by decide)
  · apply QuadK.ext
    · change 0 * 0 + -(1 : RatK) * (1 * 1) = -(1 : RatK); apply ratSound; decide
    · change 0 * 1 + 1 * 0 = -(0 : RatK); apply ratSound; decide
  · apply QuadK.ext
    · change (0 : RatK) = -(0 : RatK); apply ratSound; decide
    · rfl
  · apply QuadK.ext
    · change RatK.mk 3 5 (by decide) * RatK.mk 3 5 (by decide) +
             -(1 : RatK) * (-(RatK.mk 4 5 (by decide)) * RatK.mk 4 5 (by decide)) = 1
      apply ratSound; decide
    · change RatK.mk 3 5 (by decide) * RatK.mk 4 5 (by decide) +
             -(RatK.mk 4 5 (by decide)) * RatK.mk 3 5 (by decide) = 0
      apply ratSound; decide
  · apply QuadK.ext
    · change RatK.mk 5 13 (by decide) * RatK.mk 5 13 (by decide) +
             -(1 : RatK) * (-(RatK.mk 12 13 (by decide)) * RatK.mk 12 13 (by decide)) = 1
      apply ratSound; decide
    · change RatK.mk 5 13 (by decide) * RatK.mk 12 13 (by decide) +
             -(RatK.mk 12 13 (by decide)) * RatK.mk 5 13 (by decide) = 0
      apply ratSound; decide

/-! ### 5. Constructive 4-Step Quadratic Tower `ℚ ⊂ Q5 ⊂ Q5b ⊂ Q5ba ⊂ Q5baI` for `D_5(11)`! -/

theorem QuadK.norm_mul {K : Type} [StarField K] {d : K} {cn : Bool}
    (x y : QuadK K d cn) :
    QuadK.norm (QuadK.mul x y) = QuadK.norm x * QuadK.norm y := by
  simp only [QuadK.norm, QuadK.mul]
  have sq_add : ∀ u v : K, (u + v) * (u + v) = u * u + v * v + (u * v + v * u) := by
    intro u v
    rw [StarRing.left_distrib, right_distrib_k, right_distrib_k,
        StarRing.add_assoc, ← StarRing.add_assoc (v * u),
        StarRing.add_comm (v * u + u * v) (v * v),
        ← StarRing.add_assoc, StarRing.add_comm (v * u) (u * v)]
  rw [sq_add, sq_add]
  have cross_eq :
      (x.re * y.re) * (d * (x.im * y.im)) + (d * (x.im * y.im)) * (x.re * y.re) =
      d * ((x.re * y.im) * (x.im * y.re) + (x.im * y.re) * (x.re * y.im)) := by
    have h1 : (x.re * y.re) * (d * (x.im * y.im)) = d * ((x.re * y.im) * (x.im * y.re)) := by
      rw [StarRing.mul_comm (x.re * y.re) (d * (x.im * y.im)), StarRing.mul_assoc d]
      congr 1
      calc (x.im * y.im) * (x.re * y.re) = (x.im * x.re) * (y.im * y.re) := mul_four_swap _ _ _ _
        _ = (x.re * x.im) * (y.im * y.re) := by rw [StarRing.mul_comm x.im x.re]
        _ = (x.re * y.im) * (x.im * y.re) := mul_four_swap _ _ _ _
    have h2 : (d * (x.im * y.im)) * (x.re * y.re) = d * ((x.im * y.re) * (x.re * y.im)) := by
      rw [StarRing.mul_comm (d * (x.im * y.im)) (x.re * y.re), h1, StarRing.mul_comm (x.re * y.im)]
    rw [StarRing.left_distrib, h1, h2]
  rw [StarRing.left_distrib, neg_add_distrib_k, ← cross_eq]
  have cancel_cross : ∀ P Q R : K, (P + R) + (Q + -R) = P + Q := by
    intro P Q R
    rw [add_four_swap, StarRing.add_neg, add_zero_k]
  rw [cancel_cross]
  rw [right_distrib_k, StarRing.left_distrib (x.re * x.re), neg_mul_k,
      StarRing.left_distrib (d * (x.im * x.im)), mul_neg_k, mul_neg_k,
      neg_add_distrib_k, neg_neg_k, StarRing.left_distrib, neg_add_distrib_k]
  rw [add_four_swap (x.re * y.re * (x.re * y.re)),
      StarRing.add_comm (-(d * (x.im * x.im) * (y.re * y.re)))]
  congr 1
  · congr 1
    · exact mul_four_swap x.re y.re x.re y.re
    · congr 1
      calc d * ((x.re * y.im) * (x.re * y.im))
          = d * ((x.re * x.re) * (y.im * y.im)) := by rw [mul_four_swap]
        _ = (x.re * x.re) * (d * (y.im * y.im)) := by
              rw [StarRing.mul_comm d, StarRing.mul_assoc, StarRing.mul_comm (y.im * y.im) d]
  · congr 1
    · calc (d * (x.im * y.im)) * (d * (x.im * y.im))
          = (d * d) * ((x.im * y.im) * (x.im * y.im)) := mul_four_swap _ _ _ _
        _ = (d * d) * ((x.im * x.im) * (y.im * y.im)) := by rw [mul_four_swap x.im y.im x.im y.im]
        _ = (d * (x.im * x.im)) * (d * (y.im * y.im)) := (mul_four_swap _ _ _ _).symm
    · congr 1
      calc d * ((x.im * y.re) * (x.im * y.re))
          = d * ((x.im * x.im) * (y.re * y.re)) := by rw [mul_four_swap]
        _ = (d * (x.im * x.im)) * (y.re * y.re) := (StarRing.mul_assoc _ _ _).symm

private theorem q5_norm_mul (x y : Q5) : QuadK.norm (x * y) = QuadK.norm x * QuadK.norm y :=
  QuadK.norm_mul x y

/-- `d1 = √5 / 5 ∈ Q5`. -/
def q5_d1 : Q5 := ⟨0, RatK.mk 1 5 (by decide)⟩

private theorem q5_sq_re_not_neg (x : Q5) (r : RatK)
    (hr : ∃ (u v : Int) (hv : v ≠ 0), r = RatK.mk u v hv ∧ 0 < u * v)
    (h : x.re * x.re + ofNatK 5 * (x.im * x.im) = -r) : False := by
  have hsum : (x.re * x.re + ofNatK 5 * (x.im * x.im)) + r = 0 := by
    rw [h, neg_add_k]
  rcases hr with ⟨u, v, hv, rfl, hpos⟩
  refine Quotient.inductionOn₂ x.re x.im (fun a b hs => ?_) hsum
  rw [RatK.ofNatK_eq] at hs
  have heq := Quotient.exact hs
  change (((a.num * a.num) * (1 * (b.den * b.den)) +
           ((5 : Int) * (b.num * b.num)) * (a.den * a.den)) * v +
          u * ((a.den * a.den) * (1 * (b.den * b.den)))) * 1 =
         0 * (((a.den * a.den) * (1 * (b.den * b.den))) * v) at heq
  let A := a.num * b.den * v
  let B := b.num * a.den * v
  let D := a.den * b.den
  have hA := int_sq_nonneg A
  have hB := int_sq_nonneg B
  have hD : 0 < D * D := by
    have h0 := int_sq_nonneg D
    have hne : D * D ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero a.den_ne b.den_ne) (Int.mul_ne_zero a.den_ne b.den_ne)
    omega
  have hid : A * A + 5 * (B * B) + (u * v) * (D * D) = 0 := by
    dsimp only [A, B, D]; grind
  have h5B : 0 ≤ 5 * (B * B) := Int.mul_nonneg (by decide) hB
  have huvD : 0 < (u * v) * (D * D) := Int.mul_pos hpos hD
  omega

theorem q5_hns_d1 : ∀ u v : Q5, u * u + -(q5_d1 * (v * v)) = 0 → u = 0 ∧ v = 0 := by
  intro u v h
  by_cases hv : v = 0
  · subst hv
    have hu2 : u * u = 0 := by simpa [zero_mul_k, mul_zero_k, neg_zero_k, add_zero_k] using h
    exact ⟨(mul_eq_zero_iff.mp hu2).elim id id, rfl⟩
  · exfalso
    let q : Q5 := u * StarField.inv v
    have hq2 : q * q = q5_d1 := by
      have huv : u * u = q5_d1 * (v * v) := eq_of_sub_eq_zero h
      have hvinv := StarField.mul_inv v hv
      calc q * q = (u * u) * (StarField.inv v * StarField.inv v) := mul_four_swap _ _ _ _
        _ = q5_d1 * ((v * StarField.inv v) * (v * StarField.inv v)) := by
              rw [huv, StarRing.mul_assoc, mul_four_swap v v (StarField.inv v) (StarField.inv v)]
        _ = q5_d1 := by rw [hvinv, StarRing.one_mul, mul_one_k]
    have hre : q.re * q.re + ofNatK 5 * (q.im * q.im) = 0 := congrArg QuadK.re hq2
    have hsum4 : q.re * q.re + ofNatK 5 * (q.im * q.im) + ofNatK 1 * (0 * 0) + ofNatK 1 * (0 * 0) = 0 := by
      simpa [zero_mul_k, mul_zero_k, add_zero_k] using hre
    have ⟨hr0, hi0, _, _⟩ := ratK_sq_nonneg_sum4 5 1 1 (by decide) (by decide) (by decide) hsum4
    have him : q.re * q.im + q.im * q.re = RatK.mk 1 5 (by decide) := congrArg QuadK.im hq2
    rw [hr0, hi0, zero_mul_k, StarRing.zero_add] at him
    have h15 := Quotient.exact him
    change (0 : Int) * 5 = 1 * 1 at h15
    omega

abbrev Q5b := QuadK Q5 q5_d1 false

instance : StarField Q5b := QuadK.mk_starField rfl q5_hns_d1

/-- `a² = (5 - √5)/10 = 1/2 - (1/10)√5 ∈ Q5`. -/
def q5_a2 : Q5 := ⟨RatK.mk 1 2 (by decide), RatK.mk (-1) 10 (by decide)⟩
def q5b_d2 : Q5b := QuadK.embed q5_a2

private theorem q5_two_ne_zero : ofNatK (K := Q5) 2 ≠ 0 :=
  ratK_ofNat_embed_ne rfl (by decide)

theorem q5b_hns_d2 : ∀ u v : Q5b, u * u + -(q5b_d2 * (v * v)) = 0 → u = 0 ∧ v = 0 := by
  intro u v h
  by_cases hv : v = 0
  · subst hv
    have hu2 : u * u = 0 := by simpa [zero_mul_k, mul_zero_k, neg_zero_k, add_zero_k] using h
    exact ⟨(mul_eq_zero_iff.mp hu2).elim id id, rfl⟩
  · exfalso
    let q : Q5b := u * StarField.inv v
    have hq2 : q * q = q5b_d2 := by
      have huv : u * u = q5b_d2 * (v * v) := eq_of_sub_eq_zero h
      have hvinv := StarField.mul_inv v hv
      calc q * q = (u * u) * (StarField.inv v * StarField.inv v) := mul_four_swap _ _ _ _
        _ = q5b_d2 * ((v * StarField.inv v) * (v * StarField.inv v)) := by
              rw [huv, StarRing.mul_assoc, mul_four_swap v v (StarField.inv v) (StarField.inv v)]
        _ = q5b_d2 := by rw [hvinv, StarRing.one_mul, mul_one_k]
    have hq_re : q.re * q.re + q5_d1 * (q.im * q.im) = q5_a2 := congrArg QuadK.re hq2
    have hq_im : q.re * q.im + q.im * q.re = 0 := congrArg QuadK.im hq2
    have h2qr : ofNatK (K := Q5) 2 * (q.re * q.im) = 0 := by
      have : ofNatK (K := Q5) 2 * (q.re * q.im) = q.re * q.im + q.im * q.re := by
        change (0 + 1 + 1) * (q.re * q.im) = q.re * q.im + q.im * q.re
        rw [StarRing.zero_add, right_distrib_k, StarRing.one_mul, StarRing.mul_comm q.im q.re]
      rw [this]; exact hq_im
    have hqr0 : q.re * q.im = 0 := (mul_eq_zero_iff.mp h2qr).resolve_left q5_two_ne_zero
    have hna2 : QuadK.norm q5_a2 = RatK.mk 1 5 (by decide) := by
      change RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) +
             -(ofNatK 5 * (RatK.mk (-1) 10 (by decide) * RatK.mk (-1) 10 (by decide))) = RatK.mk 1 5 (by decide)
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    have hnd1 : QuadK.norm q5_d1 = RatK.mk (-1) 5 (by decide) := by
      change (0 : RatK) * 0 + -(ofNatK 5 * (RatK.mk 1 5 (by decide) * RatK.mk 1 5 (by decide))) = RatK.mk (-1) 5 (by decide)
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    rcases mul_eq_zero_iff.mp hqr0 with hr0 | hi0
    · rw [hr0, zero_mul_k, StarRing.zero_add] at hq_re
      have hn := congrArg QuadK.norm hq_re
      rw [q5_norm_mul, q5_norm_mul, hnd1, hna2] at hn
      have hneg1 : QuadK.norm q.im * QuadK.norm q.im + -(-(ofNatK 1) * (1 * 1)) = 0 := by
        have hm5 : RatK.mk (-5) 1 (by decide) * (RatK.mk (-1) 5 (by decide) * (QuadK.norm q.im * QuadK.norm q.im)) =
                   RatK.mk (-5) 1 (by decide) * RatK.mk 1 5 (by decide) := congrArg (fun t => RatK.mk (-5) 1 (by decide) * t) hn
        have hL : RatK.mk (-5) 1 (by decide) * RatK.mk (-1) 5 (by decide) = 1 := by apply ratSound; decide
        have hR : RatK.mk (-5) 1 (by decide) * RatK.mk 1 5 (by decide) = -(1 : RatK) := by apply ratSound; decide
        rw [← StarRing.mul_assoc, hL, StarRing.one_mul, hR] at hm5
        have h11 : -(-(ofNatK (K := RatK) 1) * (1 * 1)) = 1 := by
          rw [RatK.ofNatK_eq]; apply ratSound; decide
        rw [hm5, h11, neg_add_k]
      have ⟨_, h10⟩ := ratK_hns_neg 1 (by decide) _ _ hneg1
      exact StarField.one_ne_zero h10
    · rw [hi0, zero_mul_k, mul_zero_k, add_zero_k] at hq_re
      have hn := congrArg QuadK.norm hq_re
      rw [q5_norm_mul, hna2] at hn
      have h5sq : (ofNatK 5 * QuadK.norm q.re) * (ofNatK 5 * QuadK.norm q.re) + -(ofNatK 5 * (1 * 1)) = 0 := by
        have h25 : ofNatK (K := RatK) 5 * (ofNatK 5 * (QuadK.norm q.re * QuadK.norm q.re)) = ofNatK 5 := by
          rw [hn, RatK.ofNatK_eq]; apply ratSound; decide
        have h55 : (ofNatK 5 * QuadK.norm q.re) * (ofNatK 5 * QuadK.norm q.re) =
                   ofNatK 5 * (ofNatK 5 * (QuadK.norm q.re * QuadK.norm q.re)) := by
          rw [mul_four_swap, StarRing.mul_assoc]
        rw [h55, h25, mul_one_k, mul_one_k, StarRing.add_neg]
      have ⟨_, h10⟩ := ratK_hns_pos_sqfree 5 (by decide) (by decide) _ _ h5sq
      exact StarField.one_ne_zero h10

abbrev Q5ba := QuadK Q5b q5b_d2 false

instance : StarField Q5ba := QuadK.mk_starField rfl q5b_hns_d2

private theorem q5b_two_ne_zero : ofNatK (K := Q5b) 2 ≠ 0 := by
  rw [QuadK.embed_ofNat rfl 2]
  exact QuadK.embed_ne_zero q5_two_ne_zero

theorem q5ba_hns_neg1 : ∀ u v : Q5ba, u * u + -(-(1 : Q5ba) * (v * v)) = 0 → u = 0 ∧ v = 0 := by
  intro u v h
  by_cases hv : v = 0
  · subst hv
    have hu2 : u * u = 0 := by simpa [zero_mul_k, mul_zero_k, neg_zero_k, add_zero_k] using h
    exact ⟨(mul_eq_zero_iff.mp hu2).elim id id, rfl⟩
  · exfalso
    let q : Q5ba := u * StarField.inv v
    have hq2 : q * q = -(1 : Q5ba) := by
      have huv : u * u = -(1 : Q5ba) * (v * v) := eq_of_sub_eq_zero h
      have hvinv := StarField.mul_inv v hv
      calc q * q = (u * u) * (StarField.inv v * StarField.inv v) := mul_four_swap _ _ _ _
        _ = -(1 : Q5ba) * ((v * StarField.inv v) * (v * StarField.inv v)) := by
              rw [huv, StarRing.mul_assoc, mul_four_swap v v (StarField.inv v) (StarField.inv v)]
        _ = -(1 : Q5ba) := by rw [hvinv, StarRing.one_mul, mul_one_k]
    have hq_re : q.re * q.re + q5b_d2 * (q.im * q.im) = -(1 : Q5b) := congrArg QuadK.re hq2
    have hq_im : q.re * q.im + q.im * q.re = 0 := congrArg QuadK.im hq2
    have h2qr : ofNatK (K := Q5b) 2 * (q.re * q.im) = 0 := by
      have : ofNatK (K := Q5b) 2 * (q.re * q.im) = q.re * q.im + q.im * q.re := by
        change (0 + 1 + 1) * (q.re * q.im) = q.re * q.im + q.im * q.re
        rw [StarRing.zero_add, right_distrib_k, StarRing.one_mul, StarRing.mul_comm q.im q.re]
      rw [this]; exact hq_im
    have hqr0 : q.re * q.im = 0 := (mul_eq_zero_iff.mp h2qr).resolve_left q5b_two_ne_zero
    -- Helper: if `z² = QuadK.embed c` in `Q5b` where `c.re < 0` and `c.im ≤ 0`, contradiction!
    have kill_q5b : ∀ (z : Q5b) (c : Q5),
        z * z = QuadK.embed c →
        (∃ (u v : Int) (hv : v ≠ 0), c.re = -(RatK.mk u v hv) ∧ 0 < u * v) →
        (c.im = 0 ∨ ∃ (u v : Int) (hv : v ≠ 0), c.im = -(RatK.mk u v hv) ∧ 0 < u * v) →
        False := by
      intro z c hz hc_re hc_im
      have hz_re : z.re * z.re + q5_d1 * (z.im * z.im) = c := congrArg QuadK.re hz
      have hz_im : z.re * z.im + z.im * z.re = 0 := congrArg QuadK.im hz
      have h2z : ofNatK (K := Q5) 2 * (z.re * z.im) = 0 := by
        have : ofNatK (K := Q5) 2 * (z.re * z.im) = z.re * z.im + z.im * z.re := by
          change (0 + 1 + 1) * (z.re * z.im) = z.re * z.im + z.im * z.re
          rw [StarRing.zero_add, right_distrib_k, StarRing.one_mul, StarRing.mul_comm z.im z.re]
        rw [this]; exact hz_im
      have hz0 : z.re * z.im = 0 := (mul_eq_zero_iff.mp h2z).resolve_left q5_two_ne_zero
      rcases mul_eq_zero_iff.mp hz0 with zr0 | zi0
      · rw [zr0, zero_mul_k, StarRing.zero_add] at hz_re
        -- `q5_d1 * z.im² = c` ⇒ multiply by `s5 = ⟨0, 1⟩`: `z.im² = s5 * c = ⟨5*c.im, c.re⟩`!
        have hm := congrArg (fun t => (QuadK.gen : Q5) * t) hz_re
        have hs5d1 : (QuadK.gen : Q5) * q5_d1 = 1 := by
          apply QuadK.ext
          · change (0 : RatK) * 0 + ofNatK 5 * (1 * RatK.mk 1 5 (by decide)) = 1
            rw [RatK.ofNatK_eq]; apply ratSound; decide
          · change (0 : RatK) * RatK.mk 1 5 (by decide) + 1 * 0 = 0
            apply ratSound; decide
        rw [← StarRing.mul_assoc, hs5d1, StarRing.one_mul] at hm
        have hre : z.im.re * z.im.re + ofNatK 5 * (z.im.im * z.im.im) =
                   0 * c.re + ofNatK 5 * (1 * c.im) := congrArg QuadK.re hm
        rw [zero_mul_k, StarRing.zero_add, StarRing.one_mul] at hre
        rcases hc_im with him0 | ⟨u, v, hv, him_eq, hpos⟩
        · rw [him0, mul_zero_k] at hre
          have hsum4 : z.im.re * z.im.re + ofNatK 5 * (z.im.im * z.im.im) + ofNatK 1 * (0 * 0) + ofNatK 1 * (0 * 0) = 0 := by
            simpa [zero_mul_k, mul_zero_k, add_zero_k] using hre
          have ⟨e1, e2, _, _⟩ := ratK_sq_nonneg_sum4 5 1 1 (by decide) (by decide) (by decide) hsum4
          have himz : z.im = 0 := QuadK.ext e1 e2
          rw [himz, zero_mul_k, mul_zero_k] at hz_re
          rcases hc_re with ⟨u, v, hv, hcre, hpos⟩
          have hcre0 : c.re = 0 := (congrArg QuadK.re hz_re).symm
          rw [hcre0] at hcre
          have h0 : RatK.mk u v hv = 0 := by rw [← neg_neg_k (RatK.mk u v hv), ← hcre, neg_zero_k]
          have hu0 : u = 0 := by
            have heq := Quotient.exact h0
            change u * 1 = 0 * v at heq; omega
          rw [hu0, Int.zero_mul] at hpos; omega
        · rw [him_eq, mul_neg_k] at hre
          exact q5_sq_re_not_neg z.im (ofNatK 5 * RatK.mk u v hv)
            ⟨5 * u, 1 * v, Int.mul_ne_zero (by decide) hv, by rw [RatK.ofNatK_eq]; rfl,
             by have : (5 * u) * (1 * v) = 5 * (u * v) := by grind
                omega⟩ hre
      · rw [zi0, zero_mul_k, mul_zero_k, add_zero_k] at hz_re
        rcases hc_re with ⟨u, v, hv, hcre, hpos⟩
        have hre : z.re.re * z.re.re + ofNatK 5 * (z.re.im * z.re.im) = c.re := congrArg QuadK.re hz_re
        rw [hcre] at hre
        exact q5_sq_re_not_neg z.re (RatK.mk u v hv) ⟨u, v, hv, rfl, hpos⟩ hre
    rcases mul_eq_zero_iff.mp hqr0 with hr0 | hi0
    · rw [hr0, zero_mul_k, StarRing.zero_add] at hq_re
      -- `q5b_d2 * q.im² = -1` ⇒ multiply by `embed ⟨5/2, 1/2⟩`: `q.im² = embed ⟨-5/2, -1/2⟩`!
      let inv_a2 : Q5 := ⟨RatK.mk 5 2 (by decide), RatK.mk 1 2 (by decide)⟩
      have hm := congrArg (fun t => QuadK.embed (d := q5_d1) (conjNeg := false) inv_a2 * t) hq_re
      have hinv_a2_mul : QuadK.embed (d := q5_d1) (conjNeg := false) inv_a2 * q5b_d2 = 1 := by
        apply QuadK.ext
        · apply QuadK.ext
          · change (RatK.mk 5 2 (by decide) * RatK.mk 1 2 (by decide) +
                    ofNatK 5 * (RatK.mk 1 2 (by decide) * RatK.mk (-1) 10 (by decide))) +
                   (q5_d1 * (0 * 0)).re = 1
            rw [zero_mul_k, mul_zero_k]
            change (RatK.mk 5 2 (by decide) * RatK.mk 1 2 (by decide) +
                    ofNatK 5 * (RatK.mk 1 2 (by decide) * RatK.mk (-1) 10 (by decide))) + 0 = 1
            rw [RatK.ofNatK_eq]
            apply ratSound; decide
          · change (RatK.mk 5 2 (by decide) * RatK.mk (-1) 10 (by decide) +
                    RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide)) +
                   (q5_d1 * (0 * 0)).im = 0
            rw [zero_mul_k, mul_zero_k]
            change (RatK.mk 5 2 (by decide) * RatK.mk (-1) 10 (by decide) +
                    RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide)) + 0 = 0
            apply ratSound; decide
        · change inv_a2 * 0 + 0 * q5_a2 = 0; rw [mul_zero_k, zero_mul_k, StarRing.zero_add]
      rw [← StarRing.mul_assoc, hinv_a2_mul, StarRing.one_mul, mul_neg_k, mul_one_k] at hm
      have hneg_em : -(QuadK.embed (d := q5_d1) (conjNeg := false) inv_a2) =
                     QuadK.embed (d := q5_d1) (conjNeg := false) (-inv_a2) := by
        apply QuadK.ext
        · rfl
        · exact neg_zero_k
      rw [hneg_em] at hm
      exact kill_q5b q.im (-inv_a2) hm
        ⟨5, 2, by decide, rfl, by decide⟩
        (Or.inr ⟨1, 2, by decide, rfl, by decide⟩)
    · rw [hi0, zero_mul_k, mul_zero_k, add_zero_k] at hq_re
      have hneg1 : -(1 : Q5b) = QuadK.embed (d := q5_d1) (conjNeg := false) (-(1 : Q5)) := by
        apply QuadK.ext
        · rfl
        · exact neg_zero_k
      rw [hneg1] at hq_re
      exact kill_q5b q.re (-(1 : Q5)) hq_re
        ⟨1, 1, by decide, rfl, by decide⟩
        (Or.inl (by change -(0 : RatK) = 0; exact neg_zero_k))

abbrev Q5baI := QuadK Q5ba (-(1 : Q5ba)) true

instance : StarField Q5baI := QuadK.mk_starField (by rw [star_neg_k, StarRing.star_one]) q5ba_hns_neg1

private theorem quadK_embed_mul {K : Type} [StarField K] {d : K} {cn : Bool}
    (hd : StarRing.star d = d) (x y : K) :
    letI := QuadK.mk_starRing (conjNeg := cn) hd
    QuadK.embed (d := d) (conjNeg := cn) (x * y) = QuadK.embed x * QuadK.embed y := by
  letI := QuadK.mk_starRing (conjNeg := cn) hd
  apply QuadK.ext
  · change x * y = x * y + d * (0 * 0)
    rw [zero_mul_k, mul_zero_k, add_zero_k]
  · change (0 : K) = x * 0 + 0 * y
    rw [mul_zero_k, zero_mul_k, add_zero_k]

private theorem quadK_embed_star {K : Type} [StarField K] {d : K} {cn : Bool}
    (hd : StarRing.star d = d) (x : K) :
    letI := QuadK.mk_starRing (conjNeg := cn) hd
    StarRing.star (QuadK.embed (d := d) (conjNeg := cn) x) = QuadK.embed (StarRing.star x) := by
  letI := QuadK.mk_starRing (conjNeg := cn) hd
  apply QuadK.ext
  · rfl
  · cases cn
    · change StarRing.star (0 : K) = 0; exact StarRing.star_zero
    · change -(StarRing.star (0 : K)) = 0; rw [StarRing.star_zero, neg_zero_k]

/-- Embed `Q5` into `Q5baI`. -/
def emb5 (x : Q5) : Q5baI := QuadK.embed (QuadK.embed (QuadK.embed x))

private theorem emb5_add (x y : Q5) : emb5 (x + y) = emb5 x + emb5 y := by
  dsimp only [emb5]
  rw [QuadK.embed_add (d := q5_d1) (conjNeg := false) rfl,
      QuadK.embed_add (d := q5b_d2) (conjNeg := false) rfl,
      QuadK.embed_add (d := -(1 : Q5ba)) (conjNeg := true) (by rw [star_neg_k, StarRing.star_one])]

private theorem emb5_mul (x y : Q5) : emb5 (x * y) = emb5 x * emb5 y := by
  dsimp only [emb5]
  rw [quadK_embed_mul (d := q5_d1) (cn := false) rfl,
      quadK_embed_mul (d := q5b_d2) (cn := false) rfl,
      quadK_embed_mul (d := -(1 : Q5ba)) (cn := true) (by rw [star_neg_k, StarRing.star_one])]

private theorem emb5_star (x : Q5) : StarRing.star (emb5 x) = emb5 x := by
  dsimp only [emb5]
  rw [quadK_embed_star (d := -(1 : Q5ba)) (cn := true) (by rw [star_neg_k, StarRing.star_one]),
      quadK_embed_star (d := q5b_d2) (cn := false) rfl,
      quadK_embed_star (d := q5_d1) (cn := false) rfl]
  rfl

/-- Generic `StarField` cyclotomic-5 derivation from the golden quadratic `z + z* = ph`, `z * z* = 1`, `ph² = 1 - ph`. -/
private theorem d5_11_cyclotomic_from_quad {K : Type} [StarField K] (z ph : K)
    (hph2 : ph * ph = 1 + -ph) (hz_add : z + StarRing.star z = ph) (hz_mul : z * StarRing.star z = 1) :
    npowK z 5 = 1 ∧ StarRing.star z = npowK z 4 ∧
    1 + z + npowK z 2 + npowK z 3 + npowK z 4 = 0 := by
  have hz2 : z * z = ph * z + -(1 : K) := by
    have h1 := congrArg (fun t => t * z) hz_add
    rw [right_distrib_k, StarRing.mul_comm (StarRing.star z) z, hz_mul] at h1
    have h2 := congrArg (fun t => t + -(1 : K)) h1
    rw [StarRing.add_assoc, StarRing.add_neg, add_zero_k] at h2
    exact h2
  have hz2p : npowK z 2 = ph * z + -(1 : K) := by
    change z * (z * 1) = _; rw [mul_one_k]; exact hz2
  have hz3 : npowK z 3 = (-ph) * z + -ph := by
    change z * npowK z 2 = (-ph) * z + -ph
    rw [hz2p, StarRing.mul_comm z, right_distrib_k, StarRing.mul_assoc ph z z, hz2,
        StarRing.left_distrib, ← StarRing.mul_assoc, hph2, right_distrib_k, StarRing.one_mul,
        neg_mul_k, mul_neg_k, mul_one_k, neg_mul_k, StarRing.one_mul]
    rw [StarRing.add_assoc (z + -(ph * z)), StarRing.add_comm (-ph) (-z), ← StarRing.add_assoc,
        StarRing.add_assoc z, StarRing.add_comm (-(ph * z)) (-z), ← StarRing.add_assoc,
        StarRing.add_neg, StarRing.zero_add]
  have hz4 : npowK z 4 = -z + ph := by
    change z * npowK z 3 = -z + ph
    rw [hz3, StarRing.mul_comm z, right_distrib_k, StarRing.mul_assoc (-ph) z z, hz2,
        StarRing.left_distrib, ← StarRing.mul_assoc, neg_mul_k, hph2, neg_add_distrib_k,
        neg_neg_k, right_distrib_k, neg_mul_k, StarRing.one_mul, mul_neg_k, neg_mul_k,
        mul_one_k, neg_neg_k, neg_mul_k]
    rw [StarRing.add_assoc (-z + ph * z), StarRing.add_comm ph (-(ph * z)), ← StarRing.add_assoc,
        StarRing.add_assoc (-z), StarRing.add_neg, add_zero_k]
  have hz_star_eq4 : StarRing.star z = npowK z 4 := by
    rw [hz4]
    have h1 := congrArg (fun t => -z + t) hz_add
    rw [← StarRing.add_assoc, neg_add_k, StarRing.zero_add] at h1
    exact h1
  have hz5 : npowK z 5 = 1 := by
    change z * npowK z 4 = 1
    rw [← hz_star_eq4, hz_mul]
  have hcyc : 1 + z + npowK z 2 + npowK z 3 + npowK z 4 = 0 := by
    rw [hz2p, hz3, hz4, neg_mul_k]
    have hsum5 : ∀ (u v w : K), 1 + u + (v + -(1 : K)) + (-v + -w) + (-u + w) = 0 := by
      intro u v w
      rw [StarRing.add_assoc (1 + u), StarRing.add_assoc (1 + u),
          add_four_swap v (-1) (-v) (-w), StarRing.add_neg, StarRing.zero_add,
          add_four_swap (-1) (-w) (-u) w, StarRing.add_comm (-w) w, StarRing.add_neg, add_zero_k,
          add_four_swap 1 u (-1) (-u), StarRing.add_neg, StarRing.add_neg, add_zero_k]
    exact hsum5 z (ph * z) ph
  exact ⟨hz5, hz_star_eq4, hcyc⟩

/-- **CONSTRUCTIVE NON-VACUITY OF `D_5(11)` (`Stmt_D5_Card11`):**
    Explicit 4-step quadratic `StarField` tower `Q5baI = ℚ(√5, b, a, i)` inhabiting
    `Solution.theorem_d5_card_11` with ZERO unproved hypotheses! -/
theorem nonvacuity_d5_card_11 :
    ∃ (z a b : Q5baI), IsPuncturedArray (d5_11 z a b) ∧ IsQLS (diagExt (d5_11 z a b)) := by
  let a : Q5baI := QuadK.embed (QuadK.gen : Q5ba)
  let b : Q5baI := QuadK.embed (QuadK.embed (QuadK.gen : Q5b))
  let I : Q5baI := QuadK.gen
  let c5p : Q5 := ⟨RatK.mk 5 2 (by decide), RatK.mk 1 2 (by decide)⟩       -- (5 + √5)/2
  let phiM : Q5 := ⟨RatK.mk (-1) 2 (by decide), RatK.mk 1 2 (by decide)⟩    -- (√5 - 1)/2
  let half : Q5 := ⟨RatK.mk 1 2 (by decide), 0⟩                             -- 1/2
  let w : Q5baI := I * a * emb5 c5p
  let z : Q5baI := emb5 (half * phiM) + emb5 half * w
  -- Base algebra equations in `Q5baI`:
  have hI2 : I * I = -(1 : Q5baI) := by
    apply QuadK.ext
    · change 0 * 0 + -(1 : Q5ba) * (1 * 1) = -(1 : Q5ba)
      simp [zero_mul_k, StarRing.zero_add, mul_one_k]
    · change 0 * 1 + 1 * 0 = -(0 : Q5ba)
      simp [zero_mul_k, mul_zero_k, StarRing.zero_add, neg_zero_k]
  have hI_star : StarRing.star I = -I := by
    apply QuadK.ext
    · change StarRing.star (0 : Q5ba) = -(0 : Q5ba); rw [StarRing.star_zero, neg_zero_k]
    · change -(StarRing.star (1 : Q5ba)) = -(1 : Q5ba); rw [StarRing.star_one]
  have ha_star : StarRing.star a = a := by
    apply QuadK.ext
    · apply QuadK.ext
      · change StarRing.star (0 : Q5b) = 0; exact StarRing.star_zero
      · change StarRing.star (1 : Q5b) = 1; exact StarRing.star_one
    · change -(StarRing.star (0 : Q5ba)) = 0; rw [StarRing.star_zero, neg_zero_k]
  have hb_star : StarRing.star b = b := by
    apply QuadK.ext
    · apply QuadK.ext
      · apply QuadK.ext
        · change StarRing.star (0 : Q5) = 0; exact StarRing.star_zero
        · change StarRing.star (1 : Q5) = 1; exact StarRing.star_one
      · change StarRing.star (0 : Q5b) = 0; exact StarRing.star_zero
    · change -(StarRing.star (0 : Q5ba)) = 0; rw [StarRing.star_zero, neg_zero_k]
  have ha2 : a * a = emb5 q5_a2 := by
    apply QuadK.ext
    · change (QuadK.gen : Q5ba) * QuadK.gen + -(1 : Q5ba) * (0 * 0) = QuadK.embed q5b_d2
      rw [zero_mul_k, mul_zero_k, add_zero_k]
      apply QuadK.ext
      · change 0 * 0 + q5b_d2 * (1 * 1) = q5b_d2
        simp [zero_mul_k, StarRing.zero_add, mul_one_k]
      · change 0 * 1 + 1 * 0 = 0
        simp [zero_mul_k, mul_zero_k, StarRing.zero_add]
    · change (QuadK.gen : Q5ba) * 0 + 0 * QuadK.gen = 0
      simp [zero_mul_k, mul_zero_k, StarRing.zero_add]
  have hb2 : b * b = emb5 q5_d1 := by
    apply QuadK.ext
    · apply QuadK.ext
      · change ((QuadK.gen : Q5b) * QuadK.gen + q5b_d2 * (0 * 0)) + (-(1 : Q5ba) * (0 * 0)).re = QuadK.embed q5_d1
        simp only [mul_zero_k, add_zero_k]
        change (QuadK.gen : Q5b) * QuadK.gen + 0 = QuadK.embed q5_d1
        rw [add_zero_k]
        apply QuadK.ext
        · change 0 * 0 + q5_d1 * (1 * 1) = q5_d1; simp [zero_mul_k, StarRing.zero_add, mul_one_k]
        · change 0 * 1 + 1 * 0 = 0; simp [zero_mul_k, mul_zero_k, StarRing.zero_add]
      · change ((QuadK.gen : Q5b) * 0 + 0 * QuadK.gen) + (-(1 : Q5ba) * (0 * 0)).im = 0
        simp only [zero_mul_k, mul_zero_k, add_zero_k]
        change (0 : Q5b) + 0 = 0; exact add_zero_k _
    · change QuadK.embed (QuadK.gen : Q5b) * 0 + 0 * QuadK.embed (QuadK.gen : Q5b) = 0
      simp [zero_mul_k, mul_zero_k, StarRing.zero_add]
  -- Identities inside `Q5` (all checked by `ratSound; decide`!):
  have hq5_a2_c5p : q5_a2 * c5p = 1 := by
    apply QuadK.ext
    · change RatK.mk 1 2 (by decide) * RatK.mk 5 2 (by decide) +
             ofNatK 5 * (RatK.mk (-1) 10 (by decide) * RatK.mk 1 2 (by decide)) = 1
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) +
             RatK.mk (-1) 10 (by decide) * RatK.mk 5 2 (by decide) = 0
      apply ratSound; decide
  have hq5_phiM_sq : phiM * phiM + phiM = 1 := by
    apply QuadK.ext
    · change (RatK.mk (-1) 2 (by decide) * RatK.mk (-1) 2 (by decide) +
              ofNatK 5 * (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide))) +
             RatK.mk (-1) 2 (by decide) = 1
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change (RatK.mk (-1) 2 (by decide) * RatK.mk 1 2 (by decide) +
              RatK.mk 1 2 (by decide) * RatK.mk (-1) 2 (by decide)) +
             RatK.mk 1 2 (by decide) = 0
      -- Wait: `(φ_m)^2 + φ_m = ((√5-1)/2)^2 + (√5-1)/2 = (6-2√5)/4 + (√5-1)/2 = 1`!
      apply ratSound; decide
  have hq5_half2 : half + half = 1 := by
    apply QuadK.ext
    · change RatK.mk 1 2 (by decide) + RatK.mk 1 2 (by decide) = 1; apply ratSound; decide
    · change (0 : RatK) + 0 = 0; exact add_zero_k _
  have hq5_zstar : (half * phiM) * (half * phiM) + half * half * c5p = 1 := by
    apply QuadK.ext
    · change ((RatK.mk 1 2 (by decide) * RatK.mk (-1) 2 (by decide) + ofNatK 5 * (0 * RatK.mk 1 2 (by decide))) *
              (RatK.mk 1 2 (by decide) * RatK.mk (-1) 2 (by decide) + ofNatK 5 * (0 * RatK.mk 1 2 (by decide))) +
              ofNatK 5 * ((RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) + 0 * RatK.mk (-1) 2 (by decide)) *
                          (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) + 0 * RatK.mk (-1) 2 (by decide)))) +
             ((RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) + ofNatK 5 * (0 * 0)) * RatK.mk 5 2 (by decide) +
              ofNatK 5 * ((RatK.mk 1 2 (by decide) * 0 + 0 * RatK.mk 1 2 (by decide)) * RatK.mk 1 2 (by decide))) = 1
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change ((RatK.mk 1 2 (by decide) * RatK.mk (-1) 2 (by decide) + ofNatK 5 * (0 * RatK.mk 1 2 (by decide))) *
              (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) + 0 * RatK.mk (-1) 2 (by decide)) +
              (RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) + 0 * RatK.mk (-1) 2 (by decide)) *
              (RatK.mk 1 2 (by decide) * RatK.mk (-1) 2 (by decide) + ofNatK 5 * (0 * RatK.mk 1 2 (by decide)))) +
             ((RatK.mk 1 2 (by decide) * RatK.mk 1 2 (by decide) + ofNatK 5 * (0 * 0)) * RatK.mk 1 2 (by decide) +
              (RatK.mk 1 2 (by decide) * 0 + 0 * RatK.mk 1 2 (by decide)) * RatK.mk 5 2 (by decide)) = 0
      rw [RatK.ofNatK_eq]; apply ratSound; decide
  have hq5_d1_phiM : q5_d1 * phiM = q5_a2 := by
    apply QuadK.ext
    · change 0 * RatK.mk (-1) 2 (by decide) + ofNatK 5 * (RatK.mk 1 5 (by decide) * RatK.mk 1 2 (by decide)) =
             RatK.mk 1 2 (by decide)
      rw [RatK.ofNatK_eq]; apply ratSound; decide
    · change 0 * RatK.mk 1 2 (by decide) + RatK.mk 1 5 (by decide) * RatK.mk (-1) 2 (by decide) =
             RatK.mk (-1) 10 (by decide)
      apply ratSound; decide
  have hq5_norm : ofNatK 2 * q5_a2 + q5_d1 = 1 := by
    rw [QuadK.embed_ofNat rfl 2]
    apply QuadK.ext
    · change (ofNatK 2 * RatK.mk 1 2 (by decide) + ofNatK 5 * (0 * RatK.mk (-1) 10 (by decide))) + 0 = 1
      rw [RatK.ofNatK_eq, RatK.ofNatK_eq]; apply ratSound; decide
    · change (ofNatK 2 * RatK.mk (-1) 10 (by decide) + 0 * RatK.mk 1 2 (by decide)) + RatK.mk 1 5 (by decide) = 0
      rw [RatK.ofNatK_eq]; apply ratSound; decide
  -- Derived quadratic identities for `w` and `z` in `Q5baI`:
  have hw_star : StarRing.star w = -w := by
    dsimp only [w]
    rw [StarRing.star_mul, StarRing.star_mul, hI_star, ha_star, emb5_star, neg_mul_k, neg_mul_k]
  have hw2 : w * w = -(emb5 c5p) := by
    dsimp only [w]
    calc (I * a * emb5 c5p) * (I * a * emb5 c5p)
        = ((I * a) * (I * a)) * (emb5 c5p * emb5 c5p) := mul_four_swap _ _ _ _
      _ = ((I * I) * (a * a)) * (emb5 c5p * emb5 c5p) := by rw [mul_four_swap I a I a]
      _ = (-(1 : Q5baI) * emb5 q5_a2) * (emb5 c5p * emb5 c5p) := by rw [hI2, ha2]
      _ = -(emb5 (q5_a2 * c5p) * emb5 c5p) := by
            rw [neg_mul_k, StarRing.one_mul, neg_mul_k, ← StarRing.mul_assoc, ← emb5_mul]
      _ = -(emb5 c5p) := by rw [hq5_a2_c5p]; change -(1 * emb5 c5p) = -(emb5 c5p); rw [StarRing.one_mul]
  have hz_star_add : z + StarRing.star z = emb5 phiM := by
    have hz_s : StarRing.star z = emb5 (half * phiM) + -(emb5 half * w) := by
      dsimp only [z]
      rw [StarRing.star_add, emb5_star, StarRing.star_mul, emb5_star, hw_star, mul_neg_k]
    rw [hz_s]; dsimp only [z]
    rw [add_four_swap, StarRing.add_neg, add_zero_k, ← emb5_add, ← right_distrib_k, hq5_half2, StarRing.one_mul]
  have hz_star_mul : z * StarRing.star z = 1 := by
    have hz_s : StarRing.star z = emb5 (half * phiM) + -(emb5 half * w) := by
      dsimp only [z]
      rw [StarRing.star_add, emb5_star, StarRing.star_mul, emb5_star, hw_star, mul_neg_k]
    rw [hz_s]; dsimp only [z]
    have diff_sq : ∀ p q : Q5baI, (p + q) * (p + -q) = p * p + -(q * q) := by
      intro p q
      rw [StarRing.left_distrib, right_distrib_k, right_distrib_k, mul_neg_k, mul_neg_k]
      rw [StarRing.add_assoc, ← StarRing.add_assoc (q * p), StarRing.mul_comm q p,
          StarRing.add_comm (p * q) (-(p * q)), neg_add_k, StarRing.zero_add]
    rw [diff_sq, ← emb5_mul, mul_four_swap (emb5 half) w (emb5 half) w, hw2, mul_neg_k, neg_neg_k,
        ← emb5_mul, ← emb5_mul, ← emb5_add, hq5_zstar]
    rfl
  -- Quadratic equation `z² = φ_m * z - 1` via generic `StarField` lemma (zero `QuadK` unfolding!):
  let ph : Q5baI := emb5 phiM
  have hph2 : ph * ph = 1 + -ph := by
    have h1 : emb5 (phiM * phiM + phiM) = 1 := by rw [hq5_phiM_sq]; rfl
    rw [emb5_add, emb5_mul] at h1
    have h2 := congrArg (fun t => t + -ph) h1
    rw [StarRing.add_assoc, StarRing.add_neg, add_zero_k] at h2
    exact h2
  have ⟨hz5, hz_star_eq4, hcyc⟩ := d5_11_cyclotomic_from_quad z ph hph2 hz_star_add hz_star_mul
  have hab_rel : a * a = b * b * (z + npowK z 4) := by
    rw [← hz_star_eq4, hz_star_add, ha2, hb2, ← emb5_mul, hq5_d1_phiM]
  have hnorm_rel : ofNatK 2 * (a * a) + b * b = 1 := by
    rw [ha2, hb2]
    have h2e : ofNatK (K := Q5baI) 2 = emb5 (ofNatK (K := Q5) 2) := by
      dsimp only [emb5]
      rw [QuadK.embed_ofNat (by rw [star_neg_k, StarRing.star_one]) 2,
          QuadK.embed_ofNat rfl 2, QuadK.embed_ofNat rfl 2]
    rw [h2e, ← emb5_mul, ← emb5_add, hq5_norm]
    rfl
  exact ⟨z, a, b, Solution.theorem_d5_card_11 z a b hz5 hz_star_eq4 hcyc ha_star hb_star hab_rel hnorm_rel⟩

end

end NonVacuity
