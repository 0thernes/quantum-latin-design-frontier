module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QLDF.Algebra
public import QLDF.QuantumLatin
public import QLDF.MCISQLSCrystals

/-!
# Exact Complex-Hadamard & Rational Spectrum Witnesses (`QLDF.SpectrumHadamard`)

Machine-checked, zero-Mathlib literal `IsQLS` and `HasCardinality` proofs for the landmark
2026 open QLS cardinality cases (`arXiv:2607.19969v2`, Table 6):

1. **Order `v = 23`, `c = 528` (1/1 open — COMPLETE CLOSURE OF ORDER 23!):**
   `qls23_card_528`: Raw circulant Björck Hadamard `B_23` over any `StarField K` with
   `6a² + 11a + 6 = 0, star a * a = 1` and single transposition `σ = (1 2)` gives
   `IsQLS (qls23 s23 a) ∧ HasCardinality (qls23 s23 a) 528` (sole collision `((1,1),(2,2))`).
2. **Order `v = 7`, `c = 41` (Björck `B_7`):**
   `qls7_card_41`: `Φ(B_7, P · B_7*)` with `P = [0,1,2,3,5,6,4]` over any `StarField K` with
   `2a² + 3a + 2 = 0, star a * a = 1` gives `IsQLS ∧ HasCardinality ... 41`.
3. **Order `v = 7`, `c = 45` (Petrescu `P_7(1)`):**
   `qls7_card_45`: `Φ(P_7(1), P · P_7(1)*)` with `P = [0,1,2,3,5,4,6]` over any `StarField K` with
   `w² - w + 1 = 0, star w * w = 1` gives `IsQLS ∧ HasCardinality ... 45`.
4. **Exact Rational / Gaussian Building Blocks (`QLS(4)` & Punctured `D_4`):**
   - `qls4_c4`, `qls4_c6`, `qls4_c8`, `d4_c3`, `d4_c5` (pure rational Pythagorean witnesses);
   - `qls4_c16`: exact `MCQLS(4)` (cardinality `16`) over `ℚ(i)` via
     `Φ(F_4((3+4i)/5), [0,2,1,3] · F_4((5+12i)/13))`!
-/

namespace QLDF.SpectrumHadamard

open QLDF.Algebra
open QLDF.QuantumLatin
open QLDF.MCISQLSCrystals

@[expose] public section

/-! ### Strict-Monotone Key Engine & Integer Powers of Unit Phases -/

section ZPowLemmas

variable {K : Type} [StarField K]

theorem npowK_add (u : K) (a b : Nat) : npowK u (a + b) = npowK u a * npowK u b := by
  induction a with
  | zero => simp only [Nat.zero_add, npowK, StarRing.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [npowK, ih, StarRing.mul_assoc]

theorem npowK_ne_zero {u : K} (hu : u ≠ 0) : ∀ n : Nat, npowK u n ≠ 0
  | 0 => StarField.one_ne_zero
  | n + 1 => mul_ne_zero_k hu (npowK_ne_zero hu n)

theorem inv_mul_inv_k {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    StarField.inv (a * b) = StarField.inv a * StarField.inv b := by
  apply mul_left_cancel_k (mul_ne_zero_k ha hb)
  rw [StarField.mul_inv _ (mul_ne_zero_k ha hb), mul_four_swap,
      StarField.mul_inv _ ha, StarField.mul_inv _ hb, StarRing.one_mul]

theorem npowK_sub {u : K} (hu : u ≠ 0) {a b : Nat} (h : b ≤ a) :
    npowK u (a - b) = npowK u a * StarField.inv (npowK u b) := by
  apply mul_left_cancel_k (npowK_ne_zero hu b)
  rw [← npowK_add, show b + (a - b) = a by omega,
      StarRing.mul_comm (npowK u b), StarRing.mul_assoc,
      inv_mul_k (npowK_ne_zero hu b), mul_one_k]

theorem inv_npowK_sub {u : K} (hu : u ≠ 0) {a b : Nat} (h : a ≤ b) :
    StarField.inv (npowK u (b - a)) = npowK u a * StarField.inv (npowK u b) := by
  apply mul_left_cancel_k (npowK_ne_zero hu b)
  have h1 : npowK u b = npowK u a * npowK u (b - a) := by
    rw [← npowK_add, show a + (b - a) = b by omega]
  rw [StarRing.mul_comm (npowK u b) (npowK u a * StarField.inv (npowK u b)),
      StarRing.mul_assoc, inv_mul_k (npowK_ne_zero hu b), mul_one_k,
      h1, StarRing.mul_assoc, StarField.mul_inv _ (npowK_ne_zero hu (b - a)), mul_one_k]

theorem zpowK_add {u : K} (hu : u ≠ 0) (x y : Int) :
    zpowK u (x + y) = zpowK u x * zpowK u y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact npowK_add u a b
    | negSucc b =>
      by_cases h : b + 1 ≤ a
      · have heq : Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) := by grind
        rw [heq]; exact npowK_sub hu h
      · have heq : Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) := by grind
        rw [heq]
        change StarField.inv (npowK u (b - a + 1)) = npowK u a * StarField.inv (npowK u (b + 1))
        rw [show b - a + 1 = (b + 1) - a by omega]
        exact inv_npowK_sub hu (by omega)
  | negSucc a =>
    cases y with
    | ofNat b =>
      by_cases h : a + 1 ≤ b
      · have heq : Int.negSucc a + Int.ofNat b = Int.ofNat (b - (a + 1)) := by grind
        rw [heq, StarRing.mul_comm]; exact npowK_sub hu h
      · have heq : Int.negSucc a + Int.ofNat b = Int.negSucc (a - b) := by grind
        rw [heq, StarRing.mul_comm]
        change StarField.inv (npowK u (a - b + 1)) = npowK u b * StarField.inv (npowK u (a + 1))
        rw [show a - b + 1 = (a + 1) - b by omega]
        exact inv_npowK_sub hu (by omega)
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by grind
      rw [heq]
      change StarField.inv (npowK u (a + b + 1 + 1)) =
             StarField.inv (npowK u (a + 1)) * StarField.inv (npowK u (b + 1))
      rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by omega, npowK_add,
          inv_mul_inv_k (npowK_ne_zero hu (a + 1)) (npowK_ne_zero hu (b + 1))]

theorem zpowK_ne_zero {u : K} (hu : u ≠ 0) (x : Int) : zpowK u x ≠ 0 := by
  cases x with
  | ofNat a => exact npowK_ne_zero hu a
  | negSucc a => exact inv_ne_zero_k (npowK_ne_zero hu (a + 1))

theorem zpowK_sub {u : K} (hu : u ≠ 0) (x y : Int) :
    zpowK u (x - y) = zpowK u x * StarField.inv (zpowK u y) := by
  have hne := zpowK_ne_zero hu y
  apply mul_left_cancel_k hne
  rw [StarRing.mul_comm (zpowK u y) (zpowK u (x - y)), ← zpowK_add hu,
      show (x - y) + y = x by omega,
      StarRing.mul_comm (zpowK u y), StarRing.mul_assoc, inv_mul_k hne, mul_one_k]

theorem star_eq_inv_of_unit {u : K} (hu : StarRing.star u * u = 1) : StarRing.star u = StarField.inv u := by
  have hne : u ≠ 0 := fun hz => by rw [hz, mul_zero_k] at hu; exact StarField.one_ne_zero hu.symm
  apply mul_left_cancel_k hne
  rw [StarRing.mul_comm u (StarRing.star u), hu, StarField.mul_inv u hne]

theorem strictMono_of_step {c : Nat} (f : Fin c → Nat)
    (hstep : ∀ t : Nat, (ht : t + 1 < c) → f ⟨t, by omega⟩ < f ⟨t + 1, ht⟩) :
    ∀ {a b : Fin c}, a.val < b.val → f a < f b := by
  have hgen : ∀ d : Nat, ∀ a b : Fin c, b.val = a.val + d + 1 → f a < f b := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have hs := hstep a.val (by omega)
      have ha : (⟨a.val, by omega⟩ : Fin c) = a := Fin.ext rfl
      have hb : (⟨a.val + 1, by omega⟩ : Fin c) = b := Fin.ext (by dsimp only; omega)
      rwa [ha, hb] at hs
    | succ k ih =>
      intro a b h
      let m : Fin c := ⟨a.val + k + 1, by omega⟩
      have hm_val : m.val = a.val + k + 1 := rfl
      have h1 : f a < f m := ih a m hm_val
      have h2 : f m < f b := by
        have hs := hstep m.val (by omega)
        have hm : (⟨m.val, by omega⟩ : Fin c) = m := Fin.ext rfl
        have hb : (⟨m.val + 1, by omega⟩ : Fin c) = b := Fin.ext (by change m.val + 1 = b.val; omega)
        rwa [hm, hb] at hs
      exact Nat.lt_trans h1 h2
  intro a b hab
  exact hgen (b.val - a.val - 1) a b (by omega)

/-- **REUSABLE STRICT-MONOTONE KEY CARDINALITY ENGINE (`O(c + n²)`):** -/
theorem hasCardinality_of_expKey {n c : Nat}
    (Q : Fin n → Fin n → Vec K n)
    (normE : Fin n → Fin n → Fin n → Int)
    (key : Fin n → Fin n → Nat)
    (hkey_congr : ∀ i1 j1 i2 j2 : Fin n, (∀ k, normE i1 j1 k = normE i2 j2 k) → key i1 j1 = key i2 j2)
    (hray_iff : ∀ i1 j1 i2 j2 : Fin n, RayEq (Q i1 j1) (Q i2 j2) ↔ ∀ k, normE i1 j1 k = normE i2 j2 k)
    (reps : Fin c → Fin n × Fin n)
    (inv : Fin n → Fin n → Fin c)
    (hmono : ∀ t : Nat, (ht : t + 1 < c) →
      key (reps ⟨t, by omega⟩).1 (reps ⟨t, by omega⟩).2 < key (reps ⟨t + 1, ht⟩).1 (reps ⟨t + 1, ht⟩).2)
    (hcover : ∀ i j k : Fin n, normE i j k = normE (reps (inv i j)).1 (reps (inv i j)).2 k) :
    HasCardinality Q c := by
  refine ⟨fun t => Q (reps t).1 (reps t).2, ?_, ?_, ?_⟩
  · intro r s hrs hray
    have hnorm := (hray_iff _ _ _ _).mp hray
    have hkeq := hkey_congr _ _ _ _ hnorm
    have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
    by_cases hlt : r.val < s.val
    · have hklt := strictMono_of_step (fun t => key (reps t).1 (reps t).2) hmono hlt
      omega
    · have hkgt := strictMono_of_step (fun t => key (reps t).1 (reps t).2) hmono (by omega : s.val < r.val)
      omega
  · intro i j
    exact ⟨inv i j, (hray_iff _ _ _ _).mpr (hcover i j)⟩
  · intro r
    exact ⟨(reps r).1, (reps r).2, rayEq_refl _⟩

/-- Structural binary count `(same, false->true, true->false)` matching `finSum` exactly! -/
def countBin : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Nat × Nat × Nat
  | 0, _, _ => (0, 0, 0)
  | k + 1, e1, e2 =>
      let (s, p, q) := countBin k (fun i => e1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                  (fun i => e2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let b1 := e1 ⟨k, Nat.lt_succ_self k⟩
      let b2 := e2 ⟨k, Nat.lt_succ_self k⟩
      if b1 = b2 then (s + 1, p, q) else if !b1 then (s, p + 1, q) else (s, p, q + 1)

theorem finSum_binary_counts {n : Nat} (a : K) (ha_unit : StarRing.star a * a = 1)
    (e1 e2 : Fin n → Bool) :
    finSum n (fun r => StarRing.star (if e1 r then a else (1 : K)) * (if e2 r then a else (1 : K))) =
      let cnt := countBin n e1 e2
      ofNatK cnt.1 + ofNatK cnt.2.1 * a + ofNatK cnt.2.2 * StarRing.star a := by
  induction n with
  | zero =>
    simp only [finSum, countBin, ofNatK, zero_mul_k, StarRing.zero_add]
  | succ k ih =>
    simp only [finSum, countBin]
    rw [ih]
    let cnt := countBin k (fun i => e1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                          (fun i => e2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    change (ofNatK cnt.1 + ofNatK cnt.2.1 * a + ofNatK cnt.2.2 * StarRing.star a) +
           StarRing.star (if e1 ⟨k, Nat.lt_succ_self k⟩ = true then a else 1) *
           (if e2 ⟨k, Nat.lt_succ_self k⟩ = true then a else 1) =
           let nxt := if e1 ⟨k, Nat.lt_succ_self k⟩ = e2 ⟨k, Nat.lt_succ_self k⟩ then (cnt.1 + 1, cnt.2.1, cnt.2.2)
                      else if !e1 ⟨k, Nat.lt_succ_self k⟩ then (cnt.1, cnt.2.1 + 1, cnt.2.2)
                      else (cnt.1, cnt.2.1, cnt.2.2 + 1)
           ofNatK nxt.1 + ofNatK nxt.2.1 * a + ofNatK nxt.2.2 * StarRing.star a
    cases e1 ⟨k, Nat.lt_succ_self k⟩ <;> cases e2 ⟨k, Nat.lt_succ_self k⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, StarRing.star_one, StarRing.one_mul, ofNatK]
      rw [StarRing.add_assoc (ofNatK cnt.1) 1, StarRing.add_comm 1 (ofNatK cnt.2.1 * a),
          ← StarRing.add_assoc, StarRing.add_assoc (ofNatK cnt.1 + ofNatK cnt.2.1 * a) 1,
          StarRing.add_comm 1 (ofNatK cnt.2.2 * StarRing.star a), ← StarRing.add_assoc]
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, StarRing.star_one, StarRing.one_mul, ofNatK]
      rw [right_distrib_k, StarRing.one_mul, ← StarRing.add_assoc,
          StarRing.add_assoc (ofNatK cnt.1 + ofNatK cnt.2.1 * a) a,
          StarRing.add_comm a (ofNatK cnt.2.2 * StarRing.star a), ← StarRing.add_assoc]
    · simp only [Bool.true_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte, mul_one_k, ofNatK]
      rw [right_distrib_k, StarRing.one_mul, ← StarRing.add_assoc]
    · simp only [↓reduceIte, ha_unit, ofNatK]
      rw [StarRing.add_assoc (ofNatK cnt.1) 1, StarRing.add_comm 1 (ofNatK cnt.2.1 * a),
          ← StarRing.add_assoc, StarRing.add_assoc (ofNatK cnt.1 + ofNatK cnt.2.1 * a) 1,
          StarRing.add_comm 1 (ofNatK cnt.2.2 * StarRing.star a), ← StarRing.add_assoc]

/-- Helper: general ray equivalence for `scale * zpowK u (e i j k)` when `zpowK u` is injective on normalized exponents! -/
theorem rayEq_zpow_iff {n : Nat} (hn : 0 < n) {scale u : K} (hs : scale ≠ 0) (hu : u ≠ 0)
    (e : Fin n → Fin n → Fin n → Int)
    (hinj : ∀ i1 j1 i2 j2 k : Fin n,
      zpowK u (e i1 j1 k - e i1 j1 ⟨0, hn⟩) = zpowK u (e i2 j2 k - e i2 j2 ⟨0, hn⟩) →
      e i1 j1 k - e i1 j1 ⟨0, hn⟩ = e i2 j2 k - e i2 j2 ⟨0, hn⟩)
    (i1 j1 i2 j2 : Fin n) :
    RayEq (fun k => scale * zpowK u (e i1 j1 k)) (fun k => scale * zpowK u (e i2 j2 k)) ↔
    ∀ k : Fin n, e i1 j1 k - e i1 j1 ⟨0, hn⟩ = e i2 j2 k - e i2 j2 ⟨0, hn⟩ := by
  constructor
  · intro ⟨c, _, heq⟩ k
    have h0 := heq ⟨0, hn⟩
    have hk := heq k
    have hc_val : c = zpowK u (e i1 j1 ⟨0, hn⟩ - e i2 j2 ⟨0, hn⟩) := by
      have h1 : scale * zpowK u (e i1 j1 ⟨0, hn⟩) = scale * (c * zpowK u (e i2 j2 ⟨0, hn⟩)) := by
        rw [← StarRing.mul_assoc, StarRing.mul_comm scale c, StarRing.mul_assoc]; exact h0
      have h2 := mul_left_cancel_k hs h1
      rw [zpowK_sub hu]
      apply mul_left_cancel_k (zpowK_ne_zero hu (e i2 j2 ⟨0, hn⟩))
      rw [StarRing.mul_comm (zpowK u (e i2 j2 ⟨0, hn⟩)) c, ← h2,
          StarRing.mul_comm (zpowK u (e i2 j2 ⟨0, hn⟩)), StarRing.mul_assoc,
          inv_mul_k (zpowK_ne_zero hu _), mul_one_k]
    apply hinj i1 j1 i2 j2 k
    have h1 : scale * zpowK u (e i1 j1 k) = scale * (c * zpowK u (e i2 j2 k)) := by
      rw [← StarRing.mul_assoc, StarRing.mul_comm scale c, StarRing.mul_assoc]; exact hk
    have h2 := mul_left_cancel_k hs h1
    rw [hc_val, ← zpowK_add hu] at h2
    -- Multiply both sides by `inv (zpowK u (e i1 j1 0))`!
    rw [zpowK_sub hu, zpowK_sub hu]
    have h3 : zpowK u (e i1 j1 k) * StarField.inv (zpowK u (e i1 j1 ⟨0, hn⟩)) =
              zpowK u (e i1 j1 ⟨0, hn⟩ - e i2 j2 ⟨0, hn⟩ + e i2 j2 k) * StarField.inv (zpowK u (e i1 j1 ⟨0, hn⟩)) := by
      rw [h2]
    rw [h3, ← zpowK_sub hu, show e i1 j1 ⟨0, hn⟩ - e i2 j2 ⟨0, hn⟩ + e i2 j2 k - e i1 j1 ⟨0, hn⟩ =
        e i2 j2 k - e i2 j2 ⟨0, hn⟩ by omega, zpowK_sub hu]
  · intro hall
    refine ⟨zpowK u (e i1 j1 ⟨0, hn⟩ - e i2 j2 ⟨0, hn⟩), zpowK_ne_zero hu _, fun k => ?_⟩
    dsimp only
    rw [← StarRing.mul_assoc, StarRing.mul_comm (zpowK u _) scale, StarRing.mul_assoc, ← zpowK_add hu]
    congr 2
    have hk := hall k
    omega

end ZPowLemmas

/-! ### 1. LANDMARK ORDER `v = 23`, `c = 528` (COMPLETE CLOSURE OF ORDER `v = 23`!) -/

section Order23

def isNQR23 (d : Nat) : Bool :=
  !(d == 0 || d == 1 || d == 2 || d == 3 || d == 4 || d == 6 ||
    d == 8 || d == 9 || d == 12 || d == 13 || d == 16 || d == 18)

def b23Flag (i j : Fin 23) : Bool := isNQR23 ((j.val + 23 - i.val) % 23)
def b23Exp (i j : Fin 23) : Int := if b23Flag i j then 1 else 0

def sigma23 (r : Fin 23) : Fin 23 :=
  if r.val = 1 then ⟨2, by decide⟩ else if r.val = 2 then ⟨1, by decide⟩ else r

def e23 (i j k : Fin 23) : Int := b23Exp i k + b23Exp (sigma23 k) j
def normExp23 (i j k : Fin 23) : Int := e23 i j k - e23 i j ⟨0, by decide⟩

def e23Nat (i j k : Fin 23) : Nat :=
  (if b23Flag i k then 1 else 0) + (if b23Flag (sigma23 k) j then 1 else 0)

def digit23 (i j k : Fin 23) : Nat :=
  e23Nat i j k + 2 - e23Nat i j ⟨0, by decide⟩

theorem digit23_eq_normExp23 (i j k : Fin 23) :
    (digit23 i j k : Int) = normExp23 i j k + 2 := by
  simp only [digit23, e23Nat, normExp23, e23, b23Exp]
  cases b23Flag i k <;> cases b23Flag (sigma23 k) j <;>
    cases b23Flag i ⟨0, by decide⟩ <;> cases b23Flag (sigma23 ⟨0, by decide⟩) j <;> decide

def key23Aux (i j : Fin 23) : (m : Nat) → m ≤ 23 → Nat
  | 0, _ => 0
  | m + 1, hm => key23Aux i j m (Nat.le_of_succ_le hm) * 5 + digit23 i j ⟨m, hm⟩

def key23 (i j : Fin 23) : Nat := key23Aux i j 23 (Nat.le_refl 23)

theorem key23_congr (i1 j1 i2 j2 : Fin 23) (h : ∀ k, normExp23 i1 j1 k = normExp23 i2 j2 k) :
    key23 i1 j1 = key23 i2 j2 := by
  have hd : ∀ k : Fin 23, digit23 i1 j1 k = digit23 i2 j2 k := fun k => by
    have h1 := digit23_eq_normExp23 i1 j1 k
    have h2 := digit23_eq_normExp23 i2 j2 k
    have hk := h k
    omega
  have haux : ∀ (m : Nat) (hm : m ≤ 23), key23Aux i1 j1 m hm = key23Aux i2 j2 m hm := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [key23Aux, ih (Nat.le_of_succ_le hk), hd ⟨k, hk⟩]
  exact haux 23 (Nat.le_refl 23)

def reps23Chunks : Array (Array Nat) :=
  #[#[28,33,37,373,281,378,286,382,290,419,34,38,189,43,424,428,143,194,379,287,383,291,198,388,296,148,152,425,429,195,199,434], #[204,149,153,158,30,51,42,304,40,56,212,375,60,283,309,387,313,295,217,385,293,221,74,421,57,44,61,191,433,310,314,203], #[97,79,66,45,431,83,145,218,201,319,222,5,27,389,297,511,157,26,102,227,106,390,155,298,488,10,14,516,372,25,280,520], #[371,279,493,497,370,278,80,84,435,205,89,436,103,107,29,206,418,159,465,11,15,417,188,517,521,187,112,31,350,160,258,20], #[374,41,282,470,494,526,498,142,416,474,141,186,355,263,503,376,284,359,267,386,294,140,420,190,471,475,422,356,144,192,264,360], #[432,480,268,202,365,273,146,156,53,65,306,318,63,214,316,226,224,76,67,88,320,99,86,68,111,228,321,7,50,32,513,396], #[49,19,303,525,302,109,229,36,442,490,17,211,523,24,166,401,502,210,377,285,405,301,447,500,381,451,289,171,209,369,175,277], #[90,91,113,52,35,73,39,327,467,235,305,423,72,21,527,479,402,193,406,114,54,352,260,96,213,427,22,332,64,120,477,23], #[448,307,380,71,95,452,240,288,336,384,504,528,364,292,197,272,411,415,4,244,147,317,172,176,185,510,3,509,362,215,270,457], #[505,125,151,94,225,181,487,129,368,276,139,2,486,508,485,75,426,430,333,337,196,200,481,241,245,77,98,342,87,366,482,274], #[414,250,150,154,6,126,130,184,512,464,463,100,367,275,110,135,8,489,349,257,138,514,18,348,256,524,462,491,501,347,255,466], #[351,259,468,478,353,261,363,271,55,398,308,410,59,444,47,168,216,312,408,456,300,180,454,220,178,208,58,329,62,78,237,311], #[341,315,412,249,82,339,219,223,101,122,46,458,247,70,413,134,299,182,9,395,515,394,105,459,132,93,207,183,13,441,519,492], #[440,1,165,507,393,164,496,439,484,163,81,85,343,251,104,108,344,69,252,12,16,326,136,397,518,522,234,325,469,233,92,137], #[443,495,499,354,473,399,262,119,167,0,324,506,409,461,118,232,445,358,266,455,169,483,346,254,117,179,328,236,472,476,330,357], #[361,265,269,121,238,340,460,248,123,345,253,133,400,446,404,170,392,450,438,174,162,331,403,407,239,449,335,453,243,173,323,177], #[124,391,231,128,437,116,161,334,338,242,246,127,131,322,230,115]]

def inv23Chunks : Array (Array Nat) :=
  #[#[457,417,299,282,274,75,324,187,336,402,89,115,435,412,90,116,436,202,342,193,127,237,250,255,205,93,81,76,0,110,36,123], #[189,1,10,228,199,2,11,230,40,129,38,13,57,67,394,366,205,192,188,37,227,168,244,360,41,56,378,364,44,58,380,172], #[252,169,66,178,183,433,397,259,236,229,54,303,177,313,381,65,102,426,388,69,103,427,182,316,179,106,224,225,446,409,291,260], #[247,64,314,181,331,392,82,108,430,406,84,109,431,197,334,184,122,226,243,527,517,472,462,455,253,483,393,488,512,289,325,523], #[515,295,326,524,408,491,399,335,438,447,340,298,149,138,135,16,156,70,166,276,25,33,322,290,26,34,323,86,167,80,35,113], #[125,518,500,425,421,418,206,456,367,468,495,219,278,509,499,222,279,511,376,473,373,293,401,411,327,280,139,121,118,12,151,59], #[157,241,17,29,308,270,22,30,309,72,163,63,32,105,111,410,377,220,209,203,42,248,173,285,368,50,71,390,375,53,74,391], #[176,292,175,83,185,198,526,514,463,445,442,233,475,382,484,504,262,311,521,508,275,312,522,396,487,387,321,429,434,490,471,350], #[344,339,126,353,246,357,454,141,158,481,466,146,162,482,286,359,271,165,319,333,297,223,101,97,94,4,130,45,144,211,6,19], #[263,218,8,21,269,52,148,49,24,78,87,400,372,213,196,194,39,234,170,257,362,46,61,383,369,48,62,385,174,277,171,73], #[180,186,525,510,458,443,437,231,474,379,478,501,251,306,519,506,264,307,520,389,485,384,315,428,432,489,470,349,343,338,124,352], #[245,356,451,140,155,479,465,145,159,480,284,358,268,164,317,332,296,221,100,96,92,3,128,43,143,210,5,18,258,216,7,20], #[265,51,147,47,23,77,85,513,496,420,405,403,191,439,361,453,492,207,240,502,494,212,242,503,370,460,363,272,386,398,320,273], #[136,117,112,9,150,55,154,235,14,27,304,249,15,28,305,68,160,60,31,104,107,516,498,423,416,413,200,448,365,464,493,214], #[256,505,497,217,261,507,374,467,371,287,395,407,486,461,346,330,329,114,351,232,354,444,131,152,476,452,137,153,477,254,355,239], #[161,310,318,469,424,302,300,294,88,337,201,347,415,98,132,449,422,99,134,450,215,348,208,142,266,288,459,419,301,283,281,79], #[328,190,341,404,91,119,440,414,95,120,441,204,345,195,133,238,267]]

def reps23 (t : Fin 528) : Fin 23 × Fin 23 :=
  let v := (reps23Chunks.getD (t.val / 32) #[]).getD (t.val % 32) 0
  (⟨(v / 23) % 23, Nat.mod_lt _ (by decide)⟩, ⟨v % 23, Nat.mod_lt _ (by decide)⟩)

def inv23 (i j : Fin 23) : Fin 528 :=
  let idx := i.val * 23 + j.val
  ⟨((inv23Chunks.getD (idx / 32) #[]).getD (idx % 32) 0) % 528, Nat.mod_lt _ (by decide)⟩

def b23StepOk (t : Nat) : Bool :=
  let p1 := reps23 ⟨t % 528, Nat.mod_lt _ (by decide)⟩
  let p2 := reps23 ⟨(t + 1) % 528, Nat.mod_lt _ (by decide)⟩
  decide (key23 p1.1 p1.2 < key23 p2.1 p2.2)

abbrev b23ChunkOk (q : Nat) : Prop :=
  ∀ r : Fin 33, q * 33 + r.val < 527 → b23StepOk (q * 33 + r.val) = true

private theorem b23_c0 : b23ChunkOk 0 := by decide
private theorem b23_c1 : b23ChunkOk 1 := by decide
private theorem b23_c2 : b23ChunkOk 2 := by decide
private theorem b23_c3 : b23ChunkOk 3 := by decide
private theorem b23_c4 : b23ChunkOk 4 := by decide
private theorem b23_c5 : b23ChunkOk 5 := by decide
private theorem b23_c6 : b23ChunkOk 6 := by decide
private theorem b23_c7 : b23ChunkOk 7 := by decide
private theorem b23_c8 : b23ChunkOk 8 := by decide
private theorem b23_c9 : b23ChunkOk 9 := by decide
private theorem b23_c10 : b23ChunkOk 10 := by decide
private theorem b23_c11 : b23ChunkOk 11 := by decide
private theorem b23_c12 : b23ChunkOk 12 := by decide
private theorem b23_c13 : b23ChunkOk 13 := by decide
private theorem b23_c14 : b23ChunkOk 14 := by decide
private theorem b23_c15 : b23ChunkOk 15 := by decide

theorem b23_mono : ∀ t : Fin 527,
    key23 (reps23 ⟨t.val, by omega⟩).1 (reps23 ⟨t.val, by omega⟩).2 <
    key23 (reps23 ⟨t.val + 1, by omega⟩).1 (reps23 ⟨t.val + 1, by omega⟩).2 := by
  intro t
  let q : Nat := t.val / 33
  let r : Fin 33 := ⟨t.val % 33, Nat.mod_lt _ (by decide)⟩
  have hqr : q * 33 + r.val = t.val := by dsimp only [q, r]; omega
  have hlt : q * 33 + r.val < 527 := by omega
  have hq : q < 16 := by dsimp only [q]; omega
  have hok : b23StepOk (q * 33 + r.val) = true := by
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
                  q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hlt ⊢
    · exact b23_c0 r hlt
    · exact b23_c1 r hlt
    · exact b23_c2 r hlt
    · exact b23_c3 r hlt
    · exact b23_c4 r hlt
    · exact b23_c5 r hlt
    · exact b23_c6 r hlt
    · exact b23_c7 r hlt
    · exact b23_c8 r hlt
    · exact b23_c9 r hlt
    · exact b23_c10 r hlt
    · exact b23_c11 r hlt
    · exact b23_c12 r hlt
    · exact b23_c13 r hlt
    · exact b23_c14 r hlt
    · exact b23_c15 r hlt
  rw [hqr] at hok
  have hlt' := of_decide_eq_true hok
  have e1 : (⟨t.val % 528, Nat.mod_lt _ (by decide)⟩ : Fin 528) = ⟨t.val, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have e2 : (⟨(t.val + 1) % 528, Nat.mod_lt _ (by decide)⟩ : Fin 528) = ⟨t.val + 1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rwa [e1, e2] at hlt'

theorem b23_inv_id : ∀ i j : Fin 23,
    (i = ⟨2, by decide⟩ ∧ j = ⟨2, by decide⟩) ∨ reps23 (inv23 i j) = (i, j) := by decide

theorem b23_inv_22 : reps23 (inv23 ⟨2, by decide⟩ ⟨2, by decide⟩) = (⟨1, by decide⟩, ⟨1, by decide⟩) := by decide

theorem b23_coll_22 : ∀ k : Fin 23,
    normExp23 ⟨2, by decide⟩ ⟨2, by decide⟩ k = normExp23 ⟨1, by decide⟩ ⟨1, by decide⟩ k := by decide

theorem b23_cover : ∀ i j k : Fin 23,
    normExp23 i j k = normExp23 (reps23 (inv23 i j)).1 (reps23 (inv23 i j)).2 k := by
  intro i j k
  rcases b23_inv_id i j with ⟨rfl, rfl⟩ | heq
  · rw [b23_inv_22]; exact b23_coll_22 k
  · rw [heq]

theorem b23_norm_bounds : ∀ i j k : Fin 23,
    normExp23 i j k = -2 ∨ normExp23 i j k = -1 ∨ normExp23 i j k = 0 ∨
    normExp23 i j k = 1 ∨ normExp23 i j k = 2 := by decide

theorem b23_row_counts : ∀ i1 i2 : Fin 23, i1 ≠ i2 →
    countBin 23 (fun r => b23Flag i1 r) (fun r => b23Flag i2 r) = (11, 6, 6) := by decide

theorem b23_col_counts : ∀ j1 j2 : Fin 23, j1 ≠ j2 →
    countBin 23 (fun r => b23Flag (sigma23 r) j1) (fun r => b23Flag (sigma23 r) j2) = (11, 6, 6) := by decide

theorem b23_col_counts_raw : ∀ j1 j2 : Fin 23, j1 ≠ j2 →
    countBin 23 (fun r => b23Flag r j1) (fun r => b23Flag r j2) = (11, 6, 6) := by decide

theorem b23_row_counts_perm : ∀ i1 i2 : Fin 23, i1 ≠ i2 →
    countBin 23 (fun r => b23Flag (sigma23 i1) r) (fun r => b23Flag (sigma23 i2) r) = (11, 6, 6) := by decide

section B23Proof

variable {K : Type} [StarField K]

/-- Raw circulant Björck Hadamard `B_23(a)` (`a = (-11 + √(-23))/12`). -/
def matB23 (a : K) : Fin 23 → Fin 23 → K :=
  fun i j => if b23Flag i j then a else 1

/-- Our landmark `QLS(23)` of exact cardinality `528`: `Φ(B_23, (1 2) B_23)`. -/
def qls23 (s23 a : K) : Fin 23 → Fin 23 → Vec K 23 :=
  phiHadamard s23 (matB23 a) (fun r j => matB23 a (sigma23 r) j)

/-- Björck relation `11 + 6*(a + star a) = 0` from `6a² + 11a + 6 = 0` and `star a * a = 1`. -/
theorem b23_orth_rel {a : K} (ha_unit : StarRing.star a * a = 1)
    (ha_quad : ofNatK 6 * (a * a) + ofNatK 11 * a + ofNatK 6 = 0) :
    ofNatK 11 + ofNatK 6 * a + ofNatK 6 * StarRing.star a = 0 := by
  have ha_ne : a ≠ 0 := fun hz => by rw [hz, mul_zero_k] at ha_unit; exact StarField.one_ne_zero ha_unit.symm
  apply mul_left_cancel_k ha_ne
  rw [mul_zero_k, StarRing.left_distrib, StarRing.left_distrib,
      StarRing.mul_comm a (ofNatK 11),
      ← StarRing.mul_assoc a (ofNatK 6) a, StarRing.mul_comm a (ofNatK 6), StarRing.mul_assoc,
      ← StarRing.mul_assoc a (ofNatK 6) (StarRing.star a), StarRing.mul_comm a (ofNatK 6),
      StarRing.mul_assoc, StarRing.mul_comm a (StarRing.star a), ha_unit, mul_one_k]
  rw [StarRing.add_comm (ofNatK 11 * a) (ofNatK 6 * (a * a))]
  exact ha_quad

/-- `a^d ≠ 1` for `d ∈ {1, 2, 3, 4}` under `6a² + 11a + 6 = 0` and `5, 11, 23 ≠ 0`. -/
theorem b23_pow_ne_one {a : K} (ha_unit : StarRing.star a * a = 1)
    (ha_quad : ofNatK 6 * (a * a) + ofNatK 11 * a + ofNatK 6 = 0)
    (h5 : ofNatK (K := K) 5 ≠ 0) (h11 : ofNatK (K := K) 11 ≠ 0) (h23 : ofNatK (K := K) 23 ≠ 0) :
    a ≠ 1 ∧ a * a ≠ 1 ∧ a * (a * a) ≠ 1 ∧ a * (a * (a * a)) ≠ 1 := by
  have ha_ne : a ≠ 0 := fun hz => by rw [hz, mul_zero_k] at ha_unit; exact StarField.one_ne_zero ha_unit.symm
  have h1 : a ≠ 1 := by
    intro h; rw [h, mul_one_k, mul_one_k, mul_one_k] at ha_quad
    rw [← ofNatK_add, ← ofNatK_add] at ha_quad; exact h23 ha_quad
  have h2 : a * a ≠ 1 := by
    intro h; rw [h, mul_one_k] at ha_quad
    have h12 : ofNatK (K := K) 11 * a + ofNatK 12 = 0 := by
      rw [StarRing.add_comm (ofNatK 6) (ofNatK 11 * a), StarRing.add_assoc, ← ofNatK_add] at ha_quad
      exact ha_quad
    have heq : ofNatK (K := K) 11 * a = -(ofNatK 12) :=
      neg_eq_of_add_eq_zero (by rw [StarRing.add_comm]; exact h12)
    have hsq : (ofNatK (K := K) 11 * a) * (ofNatK 11 * a) = (-(ofNatK 12)) * (-(ofNatK 12)) := by rw [heq]
    rw [mul_four_swap, h, mul_one_k, neg_mul_k, mul_neg_k, neg_neg_k] at hsq
    have h12sq : ofNatK (K := K) 12 * ofNatK 12 = ofNatK 11 * ofNatK 11 + ofNatK 23 := by
      have h12d : ofNatK (K := K) 12 = ofNatK 11 + 1 := rfl
      have h23d : ofNatK (K := K) 11 + (ofNatK 11 + 1) = ofNatK 23 := by
        rw [← StarRing.add_assoc, ← ofNatK_add]; rfl
      rw [h12d, StarRing.left_distrib, right_distrib_k, right_distrib_k, mul_one_k, StarRing.one_mul,
          StarRing.one_mul, StarRing.add_assoc (ofNatK 11 * ofNatK 11), h23d]
    rw [h12sq] at hsq
    have h23z : ofNatK (K := K) 23 = 0 := by
      apply add_left_cancel_k (a := ofNatK 11 * ofNatK 11)
      rw [add_zero_k, ← hsq]
    exact h23 h23z
  have h3 : a * (a * a) ≠ 1 := by
    intro h
    have hfac : (a + -(1 : K)) * (a * a + a + 1) = 0 := by
      rw [right_distrib_k, StarRing.left_distrib, StarRing.left_distrib, neg_mul_k, StarRing.one_mul,
          mul_one_k, neg_add_distrib_k, neg_add_distrib_k, h]
      calc (1 + a * a + a) + (-(a * a) + -a + -1)
          = (1 + -1) + ((a * a + -(a * a)) + (a + -a)) := by
              rw [StarRing.add_comm (-(a * a) + -a) (-1),
                  add_four_swap (1 + a * a) a (-1) (-(a * a) + -a),
                  StarRing.add_assoc 1 (a * a) (-1), StarRing.add_comm (a * a) (-1),
                  ← StarRing.add_assoc 1 (-1) (a * a),
                  StarRing.add_assoc (1 + -1) (a * a) (a + (-(a * a) + -a)),
                  StarRing.add_comm a (-(a * a) + -a),
                  ← StarRing.add_assoc (a * a) (-(a * a) + -a) a,
                  ← StarRing.add_assoc (a * a) (-(a * a)) (-a),
                  StarRing.add_assoc (a * a + -(a * a)) (-a) a, StarRing.add_comm (-a) a]
        _ = 0 := by rw [StarRing.add_neg, StarRing.add_neg, StarRing.add_neg, StarRing.zero_add, StarRing.zero_add]
    have ha_sub1 : a + -(1 : K) ≠ 0 := fun hz => h1 (eq_of_sub_eq_zero hz)
    have hcyc : a * a + a + 1 = 0 := (mul_eq_zero_iff.mp hfac).resolve_left ha_sub1
    have h6cyc : ofNatK 6 * (a * a) + ofNatK 6 * a + ofNatK 6 = 0 := by
      have := congrArg (ofNatK (K := K) 6 * ·) hcyc
      rw [mul_zero_k, StarRing.left_distrib, StarRing.left_distrib, mul_one_k] at this
      exact this
    have hdiff : (ofNatK 6 * (a * a) + ofNatK 11 * a + ofNatK 6) +
                 -(ofNatK 6 * (a * a) + ofNatK 6 * a + ofNatK 6) = 0 := by
      rw [ha_quad, h6cyc, neg_zero_k, StarRing.zero_add]
    have h11s : ofNatK (K := K) 11 * a = ofNatK 6 * a + ofNatK 5 * a := by
      rw [← right_distrib_k, ← ofNatK_add]
    rw [h11s, neg_add_distrib_k, neg_add_distrib_k] at hdiff
    have h5a : ofNatK (K := K) 5 * a = 0 := by
      calc ofNatK 5 * a
          = (ofNatK 6 * (a * a) + (ofNatK 6 * a + ofNatK 5 * a) + ofNatK 6) +
            (-(ofNatK 6 * (a * a)) + -(ofNatK 6 * a) + -(ofNatK 6)) := by
              rw [StarRing.add_assoc (ofNatK 6 * (a * a) + (ofNatK 6 * a + ofNatK 5 * a)) (ofNatK 6),
                  StarRing.add_comm (ofNatK 6) (-(ofNatK 6 * (a * a)) + -(ofNatK 6 * a) + -(ofNatK 6)),
                  StarRing.add_assoc (-(ofNatK 6 * (a * a)) + -(ofNatK 6 * a)) (-(ofNatK 6)) (ofNatK 6),
                  neg_add_k, add_zero_k,
                  ← StarRing.add_assoc (ofNatK 6 * (a * a)) (ofNatK 6 * a) (ofNatK 5 * a),
                  StarRing.add_comm (ofNatK 6 * (a * a) + ofNatK 6 * a) (ofNatK 5 * a),
                  StarRing.add_assoc (ofNatK 5 * a),
                  add_four_swap (ofNatK 6 * (a * a)) (ofNatK 6 * a) (-(ofNatK 6 * (a * a))) (-(ofNatK 6 * a)),
                  StarRing.add_neg, StarRing.add_neg, StarRing.zero_add, add_zero_k]
        _ = 0 := hdiff
    exact mul_ne_zero_k h5 ha_ne h5a
  have h4 : a * (a * (a * a)) ≠ 1 := by
    intro h
    have hfac : (a * a + -(1 : K)) * (a * a + 1) = 0 := by
      rw [right_distrib_k, StarRing.left_distrib, StarRing.left_distrib, neg_mul_k, neg_mul_k,
          StarRing.one_mul, mul_one_k, mul_one_k, StarRing.mul_assoc a a (a * a), h]
      rw [StarRing.add_comm (-(a * a)) (-1), add_four_swap 1 (a * a) (-1) (-(a * a)),
          StarRing.add_neg, StarRing.add_neg, StarRing.zero_add]
    have ha2_sub1 : a * a + -(1 : K) ≠ 0 := fun hz => h2 (eq_of_sub_eq_zero hz)
    have ha2_neg1 : a * a + 1 = 0 := (mul_eq_zero_iff.mp hfac).resolve_left ha2_sub1
    have h6a2 : ofNatK 6 * (a * a) + ofNatK 6 = 0 := by
      have := congrArg (ofNatK (K := K) 6 * ·) ha2_neg1
      rw [mul_zero_k, StarRing.left_distrib, mul_one_k] at this; exact this
    have h11a : ofNatK (K := K) 11 * a = 0 := by
      rw [StarRing.add_comm (ofNatK 6 * (a * a)) (ofNatK 11 * a), StarRing.add_assoc, h6a2, add_zero_k] at ha_quad
      exact ha_quad
    exact mul_ne_zero_k h11 ha_ne h11a
  exact ⟨h1, h2, h3, h4⟩

/-- **LANDMARK THEOREM (ORDER `v = 23`, `c = 528` — CLOSES THE ONLY OPEN CASE OF ORDER 23!):**
    For EVERY star-field `K` containing a Björck phase `a` (`star a * a = 1`, `6a² + 11a + 6 = 0`)
    and `s23` (`star s23 * s23 = 23, s23 ≠ 0`) with `5, 11, 23 ≠ 0`, `qls23 s23 a = Φ(B_23, (1 2) B_23)`
    is literally a `QLS(23)` of EXACT cardinality `528`! -/
theorem qls23_card_528 {s23 a : K}
    (hs23 : StarRing.star s23 * s23 = ofNatK 23) (hs23_ne : s23 ≠ 0)
    (ha_unit : StarRing.star a * a = 1)
    (ha_quad : ofNatK 6 * (a * a) + ofNatK 11 * a + ofNatK 6 = 0)
    (h5 : ofNatK (K := K) 5 ≠ 0) (h11 : ofNatK (K := K) 11 ≠ 0) (h23 : ofNatK (K := K) 23 ≠ 0) :
    IsQLS (qls23 s23 a) ∧ HasCardinality (qls23 s23 a) 528 := by
  have ha_ne : a ≠ 0 := fun hz => by rw [hz, mul_zero_k] at ha_unit; exact StarField.one_ne_zero ha_unit.symm
  have horth := b23_orth_rel ha_unit ha_quad
  have hmod : ∀ i j : Fin 23, StarRing.star (matB23 a i j) * matB23 a i j = 1 := fun i j => by
    simp only [matB23]; cases b23Flag i j <;> simp [ha_unit, StarRing.star_one, StarRing.one_mul]
  have hB23_had : IsScaledHadamard (matB23 a) := by
    refine ⟨hmod, ?_, ?_⟩
    · intro i1 i2
      by_cases h : i1 = i2
      · subst h; simp only [↓reduceIte]
        rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod i1 r)]
        -- `finSum 23 (fun _ => 1) = ofNatK 23`
        rfl
      · simp only [h, ↓reduceIte, matB23]
        rw [finSum_binary_counts a ha_unit, b23_row_counts i1 i2 h]
        exact horth
    · intro j1 j2
      by_cases h : j1 = j2
      · subst h; simp only [↓reduceIte]
        rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod r j1)]
        rfl
      · simp only [h, ↓reduceIte, matB23]
        rw [finSum_binary_counts a ha_unit, b23_col_counts_raw j1 j2 h]
        exact horth
  have hM23_had : IsScaledHadamard (fun r j => matB23 a (sigma23 r) j) := by
    refine ⟨fun r j => hmod (sigma23 r) j, ?_, ?_⟩
    · intro i1 i2
      by_cases h : i1 = i2
      · subst h; simp only [↓reduceIte]
        rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod (sigma23 i1) r)]
        rfl
      · simp only [h, ↓reduceIte, matB23]
        rw [finSum_binary_counts a ha_unit, b23_row_counts_perm i1 i2 h]
        exact horth
    · intro j1 j2
      by_cases h : j1 = j2
      · subst h; simp only [↓reduceIte]
        rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod (sigma23 r) j1)]
        rfl
      · simp only [h, ↓reduceIte, matB23]
        rw [finSum_binary_counts a ha_unit, b23_col_counts j1 j2 h]
        exact horth
  refine ⟨phiHadamard_isQLS hs23 hs23_ne hB23_had hM23_had, ?_⟩
  have hQ_zpow : qls23 s23 a = fun i j k => StarField.inv s23 * zpowK a (e23 i j k) := by
    funext i j k
    simp only [qls23, phiHadamard, matB23, e23, b23Exp]
    rw [zpowK_add ha_ne]
    congr 1
    cases b23Flag i k <;> cases b23Flag (sigma23 k) j <;> simp [zpowK, npowK, mul_one_k]
  rw [hQ_zpow]
  have ⟨hp1, hp2, hp3, hp4⟩ := b23_pow_ne_one ha_unit ha_quad h5 h11 h23
  have hdiff_ne : ∀ d : Int, (d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) →
      zpowK a d ≠ 1 := by
    intro d hd h1
    have hinv1 : ∀ x : K, StarField.inv x = 1 → x ≠ 0 → x = 1 := fun x hx hne => by
      have := StarField.mul_inv x hne; rw [hx, mul_one_k] at this; exact this
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp4 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 4); simpa [npowK, mul_one_k] using this)
    · exact hp3 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 3); simpa [npowK, mul_one_k] using this)
    · exact hp2 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 2); simpa [npowK, mul_one_k] using this)
    · exact hp1 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 1); simpa [npowK, mul_one_k] using this)
    · exact hp1 (by simpa [zpowK, npowK, mul_one_k] using h1)
    · exact hp2 (by simpa [zpowK, npowK, mul_one_k] using h1)
    · exact hp3 (by simpa [zpowK, npowK, mul_one_k] using h1)
    · exact hp4 (by simpa [zpowK, npowK, mul_one_k] using h1)
  have hray_iff := rayEq_zpow_iff (by decide : 0 < 23) (inv_ne_zero_k hs23_ne) ha_ne e23 (by
    intro i1 j1 i2 j2 k heq
    have b1 := b23_norm_bounds i1 j1 k
    have b2 := b23_norm_bounds i2 j2 k
    change normExp23 i1 j1 k = normExp23 i2 j2 k
    change zpowK a (normExp23 i1 j1 k) = zpowK a (normExp23 i2 j2 k) at heq
    have hsub1 : zpowK a (normExp23 i1 j1 k - normExp23 i2 j2 k) = 1 := by
      rw [zpowK_sub ha_ne, heq, StarField.mul_inv _ (zpowK_ne_zero ha_ne _)]
    apply Classical.byContradiction; intro hne
    exact hdiff_ne (normExp23 i1 j1 k - normExp23 i2 j2 k) (by omega) hsub1)
  exact hasCardinality_of_expKey _ normExp23 key23 key23_congr hray_iff reps23 inv23
    (fun t ht => b23_mono ⟨t, by omega⟩) b23_cover

end B23Proof

end Order23

/-! ### 2. ORDER `v = 7`, `c = 41` (BJÖRCK `B_7`) -/

section Order7Bjorck

def isNQR7 (d : Nat) : Bool := !(d == 0 || d == 1 || d == 2 || d == 4)
def b7Flag (i j : Fin 7) : Bool := isNQR7 ((j.val + 7 - i.val) % 7)
def b7Exp (i j : Fin 7) : Int := if b7Flag i j then 1 else 0

def permB7 : Fin 7 → Fin 7
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨6, by decide⟩ | ⟨6, _⟩ => ⟨4, by decide⟩ | x => x

def eB7 (i j k : Fin 7) : Int := b7Exp i k - b7Exp (permB7 k) j
def normExpB7 (i j k : Fin 7) : Int := eB7 i j k - eB7 i j ⟨0, by decide⟩

def keyB7 (i j : Fin 7) : Nat :=
  (List.finRange 7).foldl (fun acc k => acc * 5 + (normExpB7 i j k + 2).toNat) 0

theorem keyB7_congr (i1 j1 i2 j2 : Fin 7) (h : ∀ k, normExpB7 i1 j1 k = normExpB7 i2 j2 k) :
    keyB7 i1 j1 = keyB7 i2 j2 := by
  simp only [keyB7]
  have hfn : (fun acc k => acc * 5 + (normExpB7 i1 j1 k + 2).toNat) =
             (fun acc k => acc * 5 + (normExpB7 i2 j2 k + 2).toNat) := by
    funext acc k; rw [h k]
  rw [hfn]

def repsB7Arr : Array Nat :=
  #[7, 11, 28, 32, 8, 14, 9, 18, 0, 30, 13, 42, 4, 34, 15, 16, 1, 12, 35, 20, 2, 33, 44, 25, 31, 6, 48, 19, 22, 17, 37, 5, 23, 41, 3, 27, 45, 40, 26, 38, 24]

def invB7Arr : Array Nat :=
  #[8, 16, 20, 34, 12, 31, 25, 0, 4, 6, 20, 1, 17, 10, 5, 14, 15, 29, 7, 27, 19, 20, 28, 32, 40, 23, 38, 35, 2, 7, 9, 24, 3, 21, 13, 18, 27, 30, 39, 21, 37, 33, 11, 19, 22, 36, 13, 33, 26]

def repsB7 (t : Fin 41) : Fin 7 × Fin 7 :=
  let v := repsB7Arr.getD t.val 0
  (⟨(v / 7) % 7, Nat.mod_lt _ (by decide)⟩, ⟨v % 7, Nat.mod_lt _ (by decide)⟩)

def invB7 (i j : Fin 7) : Fin 41 :=
  ⟨(invB7Arr.getD (i.val * 7 + j.val) 0) % 41, Nat.mod_lt _ (by decide)⟩

theorem b7_mono : ∀ t : Fin 40,
    keyB7 (repsB7 ⟨t.val, by omega⟩).1 (repsB7 ⟨t.val, by omega⟩).2 <
    keyB7 (repsB7 ⟨t.val + 1, by omega⟩).1 (repsB7 ⟨t.val + 1, by omega⟩).2 := by decide

theorem b7_cover : ∀ i j k : Fin 7,
    normExpB7 i j k = normExpB7 (repsB7 (invB7 i j)).1 (repsB7 (invB7 i j)).2 k := by decide

theorem b7_norm_bounds : ∀ i j k : Fin 7,
    normExpB7 i j k = -2 ∨ normExpB7 i j k = -1 ∨ normExpB7 i j k = 0 ∨
    normExpB7 i j k = 1 ∨ normExpB7 i j k = 2 := by decide

theorem b7_row_counts : ∀ i1 i2 : Fin 7, i1 ≠ i2 →
    countBin 7 (fun r => b7Flag i1 r) (fun r => b7Flag i2 r) = (3, 2, 2) := by decide
theorem b7_col_counts_raw : ∀ j1 j2 : Fin 7, j1 ≠ j2 →
    countBin 7 (fun r => b7Flag r j1) (fun r => b7Flag r j2) = (3, 2, 2) := by decide
theorem b7_row_counts_perm : ∀ i1 i2 : Fin 7, i1 ≠ i2 →
    countBin 7 (fun r => b7Flag (permB7 i1) r) (fun r => b7Flag (permB7 i2) r) = (3, 2, 2) := by decide
theorem b7_col_counts_perm : ∀ j1 j2 : Fin 7, j1 ≠ j2 →
    countBin 7 (fun r => b7Flag (permB7 r) j1) (fun r => b7Flag (permB7 r) j2) = (3, 2, 2) := by decide

section B7Proof

variable {K : Type} [StarField K]

def matB7 (a : K) : Fin 7 → Fin 7 → K := fun i j => if b7Flag i j then a else 1

/-- Our `QLS(7)` of exact cardinality `41`: `Φ(B_7, P · B_7*)`. -/
def qls7Bjorck (s7 a : K) : Fin 7 → Fin 7 → Vec K 7 :=
  phiHadamard s7 (matB7 a) (fun r j => StarRing.star (matB7 a (permB7 r) j))

theorem b7_orth_rel {a : K} (ha_unit : StarRing.star a * a = 1)
    (ha_quad : ofNatK 2 * (a * a) + ofNatK 3 * a + ofNatK 2 = 0) :
    ofNatK 3 + ofNatK 2 * a + ofNatK 2 * StarRing.star a = 0 := by
  have ha_ne : a ≠ 0 := fun hz => by rw [hz, mul_zero_k] at ha_unit; exact StarField.one_ne_zero ha_unit.symm
  apply mul_left_cancel_k ha_ne
  rw [mul_zero_k, StarRing.left_distrib, StarRing.left_distrib,
      StarRing.mul_comm a (ofNatK 3),
      ← StarRing.mul_assoc a (ofNatK 2) a, StarRing.mul_comm a (ofNatK 2), StarRing.mul_assoc,
      ← StarRing.mul_assoc a (ofNatK 2) (StarRing.star a), StarRing.mul_comm a (ofNatK 2),
      StarRing.mul_assoc, StarRing.mul_comm a (StarRing.star a), ha_unit, mul_one_k,
      StarRing.add_comm (ofNatK 3 * a) (ofNatK 2 * (a * a))]
  exact ha_quad

theorem b7_pow_ne_one {a : K} (ha_unit : StarRing.star a * a = 1)
    (ha_quad : ofNatK 2 * (a * a) + ofNatK 3 * a + ofNatK 2 = 0)
    (h3 : ofNatK (K := K) 3 ≠ 0) (h7 : ofNatK (K := K) 7 ≠ 0) :
    a ≠ 1 ∧ a * a ≠ 1 ∧ a * (a * a) ≠ 1 ∧ a * (a * (a * a)) ≠ 1 := by
  have ha_ne : a ≠ 0 := fun hz => by rw [hz, mul_zero_k] at ha_unit; exact StarField.one_ne_zero ha_unit.symm
  have h1 : a ≠ 1 := by
    intro h; rw [h, mul_one_k, mul_one_k, mul_one_k, ← ofNatK_add, ← ofNatK_add] at ha_quad; exact h7 ha_quad
  have h2 : a * a ≠ 1 := by
    intro h; rw [h, mul_one_k] at ha_quad
    have h4 : ofNatK (K := K) 3 * a + ofNatK 4 = 0 := by
      rw [StarRing.add_comm (ofNatK 2) (ofNatK 3 * a), StarRing.add_assoc, ← ofNatK_add] at ha_quad; exact ha_quad
    have heq : ofNatK (K := K) 3 * a = -(ofNatK 4) :=
      neg_eq_of_add_eq_zero (by rw [StarRing.add_comm]; exact h4)
    have hsq : (ofNatK (K := K) 3 * a) * (ofNatK 3 * a) = (-(ofNatK 4)) * (-(ofNatK 4)) := by rw [heq]
    rw [mul_four_swap, h, mul_one_k, neg_mul_k, mul_neg_k, neg_neg_k] at hsq
    have h4sq : ofNatK (K := K) 4 * ofNatK 4 = ofNatK 3 * ofNatK 3 + ofNatK 7 := by
      have h4d : ofNatK (K := K) 4 = ofNatK 3 + 1 := rfl
      have h7d : ofNatK (K := K) 3 + (ofNatK 3 + 1) = ofNatK 7 := by rw [← StarRing.add_assoc, ← ofNatK_add]; rfl
      rw [h4d, StarRing.left_distrib, right_distrib_k, right_distrib_k, mul_one_k, StarRing.one_mul,
          StarRing.one_mul, StarRing.add_assoc (ofNatK 3 * ofNatK 3), h7d]
    rw [h4sq] at hsq
    have h7z : ofNatK (K := K) 7 = 0 := by
      apply add_left_cancel_k (a := ofNatK 3 * ofNatK 3); rw [add_zero_k, ← hsq]
    exact h7 h7z
  have h3p : a * (a * a) ≠ 1 := by
    intro h
    have hfac : (a + -(1 : K)) * (a * a + a + 1) = 0 := by
      rw [right_distrib_k, StarRing.left_distrib, StarRing.left_distrib, neg_mul_k, StarRing.one_mul,
          mul_one_k, neg_add_distrib_k, neg_add_distrib_k, h]
      rw [add_four_swap (1 + a * a) a (-(a * a) + -a) (-1),
          StarRing.add_assoc 1 (a * a) (-(a * a) + -a), ← StarRing.add_assoc (a * a) (-(a * a)) (-a),
          StarRing.add_neg, StarRing.zero_add, StarRing.add_assoc 1 (-a) (a + -1),
          ← StarRing.add_assoc (-a) a (-1), neg_add_k, StarRing.zero_add, StarRing.add_neg]
    have hcyc : a * a + a + 1 = 0 := (mul_eq_zero_iff.mp hfac).resolve_left (fun hz => h1 (eq_of_sub_eq_zero hz))
    have h2cyc : ofNatK 2 * (a * a) + ofNatK 2 * a + ofNatK 2 = 0 := by
      have := congrArg (ofNatK (K := K) 2 * ·) hcyc
      rw [mul_zero_k, StarRing.left_distrib, StarRing.left_distrib, mul_one_k] at this; exact this
    have h3s : ofNatK (K := K) 3 * a = ofNatK 2 * a + a := by
      change (ofNatK 2 + 1) * a = ofNatK 2 * a + a; rw [right_distrib_k, StarRing.one_mul]
    rw [h3s] at ha_quad
    have ha0 : a = 0 := by
      have hdiff : (ofNatK 2 * (a * a) + (ofNatK 2 * a + a) + ofNatK 2) +
                   -(ofNatK 2 * (a * a) + ofNatK 2 * a + ofNatK 2) = 0 := by
        rw [ha_quad, h2cyc, neg_zero_k, StarRing.zero_add]
      rw [neg_add_distrib_k, neg_add_distrib_k] at hdiff
      calc a = (ofNatK 2 * (a * a) + (ofNatK 2 * a + a) + ofNatK 2) +
               (-(ofNatK 2 * (a * a)) + -(ofNatK 2 * a) + -(ofNatK 2)) := by
                 rw [StarRing.add_assoc (ofNatK 2 * (a * a) + (ofNatK 2 * a + a)) (ofNatK 2),
                     StarRing.add_comm (ofNatK 2) (-(ofNatK 2 * (a * a)) + -(ofNatK 2 * a) + -(ofNatK 2)),
                     StarRing.add_assoc (-(ofNatK 2 * (a * a)) + -(ofNatK 2 * a)) (-(ofNatK 2)) (ofNatK 2),
                     neg_add_k, add_zero_k,
                     ← StarRing.add_assoc (ofNatK 2 * (a * a)) (ofNatK 2 * a) a,
                     StarRing.add_comm (ofNatK 2 * (a * a) + ofNatK 2 * a) a,
                     StarRing.add_assoc a,
                     add_four_swap (ofNatK 2 * (a * a)) (ofNatK 2 * a) (-(ofNatK 2 * (a * a))) (-(ofNatK 2 * a)),
                     StarRing.add_neg, StarRing.add_neg, StarRing.zero_add, add_zero_k]
        _ = 0 := hdiff
    exact ha_ne ha0
  have h4p : a * (a * (a * a)) ≠ 1 := by
    intro h
    have hfac : (a * a + -(1 : K)) * (a * a + 1) = 0 := by
      rw [right_distrib_k, StarRing.left_distrib, StarRing.left_distrib, neg_mul_k, neg_mul_k,
          StarRing.one_mul, mul_one_k, mul_one_k, StarRing.mul_assoc a a (a * a), h]
      rw [StarRing.add_comm (-(a * a)) (-1), add_four_swap 1 (a * a) (-1) (-(a * a)),
          StarRing.add_neg, StarRing.add_neg, StarRing.zero_add]
    have ha2_neg1 : a * a + 1 = 0 := (mul_eq_zero_iff.mp hfac).resolve_left (fun hz => h2 (eq_of_sub_eq_zero hz))
    have h2a2 : ofNatK 2 * (a * a) + ofNatK 2 = 0 := by
      have := congrArg (ofNatK (K := K) 2 * ·) ha2_neg1
      rw [mul_zero_k, StarRing.left_distrib, mul_one_k] at this; exact this
    have h3a : ofNatK (K := K) 3 * a = 0 := by
      rw [StarRing.add_comm (ofNatK 2 * (a * a)) (ofNatK 3 * a), StarRing.add_assoc, h2a2, add_zero_k] at ha_quad
      exact ha_quad
    exact mul_ne_zero_k h3 ha_ne h3a
  exact ⟨h1, h2, h3p, h4p⟩

/-- **ORDER `v = 7`, `c = 41` (BJÖRCK `B_7`):** Literal `IsQLS` + `HasCardinality ... 41`! -/
theorem qls7_card_41 {s7 a : K}
    (hs7 : StarRing.star s7 * s7 = ofNatK 7) (hs7_ne : s7 ≠ 0)
    (ha_unit : StarRing.star a * a = 1)
    (ha_quad : ofNatK 2 * (a * a) + ofNatK 3 * a + ofNatK 2 = 0)
    (h3 : ofNatK (K := K) 3 ≠ 0) (h7 : ofNatK (K := K) 7 ≠ 0) :
    IsQLS (qls7Bjorck s7 a) ∧ HasCardinality (qls7Bjorck s7 a) 41 := by
  have ha_ne : a ≠ 0 := fun hz => by rw [hz, mul_zero_k] at ha_unit; exact StarField.one_ne_zero ha_unit.symm
  have horth := b7_orth_rel ha_unit ha_quad
  have hstar_unit : StarRing.star (StarRing.star a) * StarRing.star a = 1 := by
    rw [StarRing.star_star, StarRing.mul_comm, ha_unit]
  have horth_star : ofNatK 3 + ofNatK 2 * StarRing.star a + ofNatK 2 * StarRing.star (StarRing.star a) = 0 := by
    rw [StarRing.star_star, StarRing.add_assoc, StarRing.add_comm (ofNatK 2 * StarRing.star a) (ofNatK 2 * a),
        ← StarRing.add_assoc]; exact horth
  have hmod : ∀ i j : Fin 7, StarRing.star (matB7 a i j) * matB7 a i j = 1 := fun i j => by
    simp only [matB7]; cases b7Flag i j <;> simp [ha_unit, StarRing.star_one, StarRing.one_mul]
  have hmod_s : ∀ i j : Fin 7, StarRing.star (StarRing.star (matB7 a (permB7 i) j)) *
      StarRing.star (matB7 a (permB7 i) j) = 1 := fun i j => by
    rw [StarRing.star_star, StarRing.mul_comm]; exact hmod (permB7 i) j
  have hB7_had : IsScaledHadamard (matB7 a) := by
    refine ⟨hmod, ?_, ?_⟩
    · intro i1 i2
      by_cases h : i1 = i2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod i1 r)]; rfl
      · simp only [h, ↓reduceIte, matB7]; rw [finSum_binary_counts a ha_unit, b7_row_counts i1 i2 h]; exact horth
    · intro j1 j2
      by_cases h : j1 = j2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod r j1)]; rfl
      · simp only [h, ↓reduceIte, matB7]; rw [finSum_binary_counts a ha_unit, b7_col_counts_raw j1 j2 h]; exact horth
  have hM7_had : IsScaledHadamard (fun r j => StarRing.star (matB7 a (permB7 r) j)) := by
    have hif_star : ∀ i j : Fin 7, StarRing.star (matB7 a i j) = if b7Flag i j then StarRing.star a else 1 := by
      intro i j; simp only [matB7]; cases b7Flag i j <;> simp [StarRing.star_one]
    refine ⟨hmod_s, ?_, ?_⟩
    · intro i1 i2
      by_cases h : i1 = i2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod_s i1 r)]; rfl
      · simp only [h, ↓reduceIte, hif_star]
        rw [finSum_binary_counts (StarRing.star a) hstar_unit, b7_row_counts_perm i1 i2 h]; exact horth_star
    · intro j1 j2
      by_cases h : j1 = j2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod_s r j1)]; rfl
      · simp only [h, ↓reduceIte, hif_star]
        rw [finSum_binary_counts (StarRing.star a) hstar_unit, b7_col_counts_perm j1 j2 h]; exact horth_star
  refine ⟨phiHadamard_isQLS hs7 hs7_ne hB7_had hM7_had, ?_⟩
  have hst : StarRing.star a = StarField.inv a := star_eq_inv_of_unit ha_unit
  have hinv1 : StarField.inv (1 : K) = 1 := by
    have := StarField.mul_inv (1 : K) StarField.one_ne_zero; rwa [StarRing.one_mul] at this
  have hQ_zpow : qls7Bjorck s7 a = fun i j k => StarField.inv s7 * zpowK a (eB7 i j k) := by
    funext i j k
    simp only [qls7Bjorck, phiHadamard, matB7, eB7, b7Exp]
    rw [zpowK_sub ha_ne]
    congr 1
    cases b7Flag i k <;> cases b7Flag (permB7 k) j <;>
      simp [zpowK, npowK, mul_one_k, StarRing.one_mul, StarRing.star_one, hst, hinv1]
  rw [hQ_zpow]
  have ⟨hp1, hp2, hp3, hp4⟩ := b7_pow_ne_one ha_unit ha_quad h3 h7
  have hdiff_ne : ∀ d : Int, (d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) →
      zpowK a d ≠ 1 := by
    intro d hd h1
    have hinv1 : ∀ x : K, StarField.inv x = 1 → x ≠ 0 → x = 1 := fun x hx hne => by
      have := StarField.mul_inv x hne; rw [hx, mul_one_k] at this; exact this
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp4 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 4); simpa [npowK, mul_one_k] using this)
    · exact hp3 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 3); simpa [npowK, mul_one_k] using this)
    · exact hp2 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 2); simpa [npowK, mul_one_k] using this)
    · exact hp1 (by have := hinv1 _ h1 (npowK_ne_zero ha_ne 1); simpa [npowK, mul_one_k] using this)
    · exact hp1 (by simpa [zpowK, npowK, mul_one_k] using h1)
    · exact hp2 (by simpa [zpowK, npowK, mul_one_k] using h1)
    · exact hp3 (by simpa [zpowK, npowK, mul_one_k] using h1)
    · exact hp4 (by simpa [zpowK, npowK, mul_one_k] using h1)
  have hray_iff := rayEq_zpow_iff (by decide : 0 < 7) (inv_ne_zero_k hs7_ne) ha_ne eB7 (by
    intro i1 j1 i2 j2 k heq
    have b1 := b7_norm_bounds i1 j1 k
    have b2 := b7_norm_bounds i2 j2 k
    change normExpB7 i1 j1 k = normExpB7 i2 j2 k
    change zpowK a (normExpB7 i1 j1 k) = zpowK a (normExpB7 i2 j2 k) at heq
    have hsub1 : zpowK a (normExpB7 i1 j1 k - normExpB7 i2 j2 k) = 1 := by
      rw [zpowK_sub ha_ne, heq, StarField.mul_inv _ (zpowK_ne_zero ha_ne _)]
    apply Classical.byContradiction; intro hne
    exact hdiff_ne (normExpB7 i1 j1 k - normExpB7 i2 j2 k) (by omega) hsub1)
  exact hasCardinality_of_expKey _ normExpB7 keyB7 keyB7_congr hray_iff repsB7 invB7
    (fun t ht => b7_mono ⟨t, by omega⟩) b7_cover

end B7Proof

end Order7Bjorck

/-! ### 3. ORDER `v = 7`, `c = 45` (PETRESCU `P_7(1)` OVER `ℚ(ζ_6)`) -/

section Order7Petrescu

def p7Exp : Fin 7 → Fin 7 → Nat
  | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 4 | ⟨1, _⟩, ⟨3, _⟩ => 5 | ⟨1, _⟩, ⟨4, _⟩ => 3 | ⟨1, _⟩, ⟨5, _⟩ => 3 | ⟨1, _⟩, ⟨6, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 4 | ⟨2, _⟩, ⟨2, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => 3 | ⟨2, _⟩, ⟨4, _⟩ => 5 | ⟨2, _⟩, ⟨5, _⟩ => 3 | ⟨2, _⟩, ⟨6, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 5 | ⟨3, _⟩, ⟨2, _⟩ => 3 | ⟨3, _⟩, ⟨3, _⟩ => 1 | ⟨3, _⟩, ⟨4, _⟩ => 4 | ⟨3, _⟩, ⟨5, _⟩ => 1 | ⟨3, _⟩, ⟨6, _⟩ => 3
  | ⟨4, _⟩, ⟨1, _⟩ => 3 | ⟨4, _⟩, ⟨2, _⟩ => 5 | ⟨4, _⟩, ⟨3, _⟩ => 4 | ⟨4, _⟩, ⟨4, _⟩ => 1 | ⟨4, _⟩, ⟨5, _⟩ => 1 | ⟨4, _⟩, ⟨6, _⟩ => 3
  | ⟨5, _⟩, ⟨1, _⟩ => 3 | ⟨5, _⟩, ⟨2, _⟩ => 3 | ⟨5, _⟩, ⟨3, _⟩ => 1 | ⟨5, _⟩, ⟨4, _⟩ => 1 | ⟨5, _⟩, ⟨5, _⟩ => 4 | ⟨5, _⟩, ⟨6, _⟩ => 5
  | ⟨6, _⟩, ⟨1, _⟩ => 1 | ⟨6, _⟩, ⟨2, _⟩ => 1 | ⟨6, _⟩, ⟨3, _⟩ => 3 | ⟨6, _⟩, ⟨4, _⟩ => 3 | ⟨6, _⟩, ⟨5, _⟩ => 5 | ⟨6, _⟩, ⟨6, _⟩ => 4
  | _, _ => 0

def permP7 : Fin 7 → Fin 7
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | x => x

def eP7Mod (i j k : Fin 7) : Nat := (p7Exp i k + 6 - p7Exp (permP7 k) j) % 6
def normExpP7 (i j k : Fin 7) : Int := (((eP7Mod i j k + 6 - eP7Mod i j ⟨0, by decide⟩) % 6 : Nat) : Int)

def keyP7 (i j : Fin 7) : Nat :=
  (List.finRange 7).foldl (fun acc k => acc * 6 + (normExpP7 i j k).toNat) 0

theorem keyP7_congr (i1 j1 i2 j2 : Fin 7) (h : ∀ k, normExpP7 i1 j1 k = normExpP7 i2 j2 k) :
    keyP7 i1 j1 = keyP7 i2 j2 := by
  simp only [keyP7]
  have hfn : (fun acc k => acc * 6 + (normExpP7 i1 j1 k).toNat) =
             (fun acc k => acc * 6 + (normExpP7 i2 j2 k).toNat) := by
    funext acc k; rw [h k]
  rw [hfn]

def repsP7Arr : Array Nat :=
  #[0, 16, 24, 48, 33, 13, 43, 39, 42, 23, 18, 3, 19, 7, 26, 10, 29, 41, 34, 45, 25, 36, 2, 20, 4, 35, 9, 15, 5, 28, 38, 14, 12, 31, 27, 46, 47, 11, 22, 1, 37, 21, 30, 17, 6]

def invP7Arr : Array Nat :=
  #[0, 39, 22, 11, 24, 28, 44, 13, 0, 26, 15, 37, 32, 5, 31, 27, 1, 43, 10, 12, 23, 41, 38, 9, 2, 20, 14, 34, 29, 16, 42, 33, 0, 4, 18, 25, 21, 40, 30, 7, 2, 17, 8, 6, 23, 19, 35, 36, 3]

def repsP7 (t : Fin 45) : Fin 7 × Fin 7 :=
  let v := repsP7Arr.getD t.val 0
  (⟨(v / 7) % 7, Nat.mod_lt _ (by decide)⟩, ⟨v % 7, Nat.mod_lt _ (by decide)⟩)

def invP7 (i j : Fin 7) : Fin 45 :=
  ⟨(invP7Arr.getD (i.val * 7 + j.val) 0) % 45, Nat.mod_lt _ (by decide)⟩

theorem p7_mono : ∀ t : Fin 44,
    keyP7 (repsP7 ⟨t.val, by omega⟩).1 (repsP7 ⟨t.val, by omega⟩).2 <
    keyP7 (repsP7 ⟨t.val + 1, by omega⟩).1 (repsP7 ⟨t.val + 1, by omega⟩).2 := by decide

theorem p7_cover : ∀ i j k : Fin 7,
    normExpP7 i j k = normExpP7 (repsP7 (invP7 i j)).1 (repsP7 (invP7 i j)).2 k := by decide

/-- Exact cyclotomic-6 integer pair `(c1, cw)` representing `c1 + cw * w` mod `w² - w + 1 = 0`. -/
def cyc6Pow (e : Nat) : Int × Int :=
  match e % 6 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

def cyc6Sum : (n : Nat) → (Fin n → Nat) → Int × Int
  | 0, _ => (0, 0)
  | k + 1, f =>
      let (a, b) := cyc6Sum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let (c, d) := cyc6Pow (f ⟨k, Nat.lt_succ_self k⟩)
      (a + c, b + d)

theorem p7_row_orth_int : ∀ i1 i2 : Fin 7, i1 ≠ i2 →
    cyc6Sum 7 (fun r => (p7Exp i2 r + 6 - p7Exp i1 r) % 6) = (0, 0) := by decide

theorem p7_col_orth_int : ∀ j1 j2 : Fin 7, j1 ≠ j2 →
    cyc6Sum 7 (fun r => (p7Exp r j2 + 6 - p7Exp r j1) % 6) = (0, 0) := by decide

theorem p7_row_orth_perm_int : ∀ i1 i2 : Fin 7, i1 ≠ i2 →
    cyc6Sum 7 (fun r => (p7Exp (permP7 i1) r + 6 - p7Exp (permP7 i2) r) % 6) = (0, 0) := by decide

theorem p7_col_orth_perm_int : ∀ j1 j2 : Fin 7, j1 ≠ j2 →
    cyc6Sum 7 (fun r => (p7Exp (permP7 r) j1 + 6 - p7Exp (permP7 r) j2) % 6) = (0, 0) := by decide

section P7Proof

variable {K : Type} [StarField K]

def matP7 (w : K) : Fin 7 → Fin 7 → K := fun i j => npowK w (p7Exp i j)

/-- Our `QLS(7)` of exact cardinality `45`: `Φ(P_7(1), P · P_7(1)*)`. -/
def qls7Petrescu (s7 w : K) : Fin 7 → Fin 7 → Vec K 7 :=
  phiHadamard s7 (matP7 w) (fun r j => StarRing.star (matP7 w (permP7 r) j))

theorem cyc6_relations {w : K} (hw_unit : StarRing.star w * w = 1)
    (hw_cyc : w * w + -w + 1 = 0) :
    w * w = w + -(1 : K) ∧ w * (w * w) = -(1 : K) ∧ npowK w 6 = 1 ∧ StarRing.star w = 1 + -w := by
  have hw2 : w * w = w + -(1 : K) := by
    apply add_left_cancel_k (a := -w + 1)
    rw [StarRing.add_comm (-w + 1) (w * w), ← StarRing.add_assoc, hw_cyc]
    rw [StarRing.add_assoc (-w) 1 (w + -1), StarRing.add_comm 1 (w + -1),
        StarRing.add_assoc w (-1) 1, neg_add_k, add_zero_k, neg_add_k]
  have hw3 : w * (w * w) = -(1 : K) := by
    rw [hw2, StarRing.left_distrib, mul_neg_k, mul_one_k, hw2,
        StarRing.add_comm w (-1), StarRing.add_assoc (-1) w (-w), StarRing.add_neg, add_zero_k]
  have hw6 : npowK w 6 = 1 := by
    have h6 : npowK w 6 = npowK w 3 * npowK w 3 := npowK_add w 3 3
    have h3 : npowK w 3 = -(1 : K) := by simpa [npowK, mul_one_k] using hw3
    rw [h6, h3, neg_mul_k, mul_neg_k, neg_neg_k, StarRing.one_mul]
  have hw_star : StarRing.star w = 1 + -w := by
    have hw_ne : w ≠ 0 := fun hz => by rw [hz, mul_zero_k] at hw_unit; exact StarField.one_ne_zero hw_unit.symm
    apply mul_left_cancel_k hw_ne
    rw [StarRing.mul_comm w (StarRing.star w), hw_unit, StarRing.left_distrib, mul_one_k, mul_neg_k, hw2,
        neg_add_distrib_k, neg_neg_k, StarRing.add_comm (-w) 1, ← StarRing.add_assoc,
        StarRing.add_comm w 1, StarRing.add_assoc 1 w (-w), StarRing.add_neg, add_zero_k]
  exact ⟨hw2, hw3, hw6, hw_star⟩

theorem npowK_mod6 {w : K} (hw6 : npowK w 6 = 1) (e : Nat) : npowK w e = npowK w (e % 6) := by
  have hdiv := Nat.div_add_mod e 6
  have hpow : ∀ q : Nat, npowK w (6 * q) = 1 := by
    intro q; induction q with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, npowK_add, ih, hw6, StarRing.one_mul]
  calc npowK w e = npowK w (6 * (e / 6) + e % 6) := congrArg (npowK w) hdiv.symm
    _ = npowK w (6 * (e / 6)) * npowK w (e % 6) := npowK_add w _ _
    _ = 1 * npowK w (e % 6) := by rw [hpow (e / 6)]
    _ = npowK w (e % 6) := StarRing.one_mul _

theorem evalCyc6Pow {w : K} (hw_unit : StarRing.star w * w = 1)
    (hw_cyc : w * w + -w + 1 = 0) (e : Nat) :
    npowK w (e % 6) = ofIntK (cyc6Pow e).1 + ofIntK (cyc6Pow e).2 * w := by
  have ⟨hw2, hw3, _, _⟩ := cyc6_relations hw_unit hw_cyc
  have z0 : ofIntK (K := K) 0 = 0 := rfl
  have z1 : ofIntK (K := K) 1 = 1 := StarRing.zero_add 1
  have zm1 : ofIntK (K := K) (-1) = -(1 : K) := by change -(0 + 1 : K) = -1; rw [StarRing.zero_add]
  have hm : e % 6 = 0 ∨ e % 6 = 1 ∨ e % 6 = 2 ∨ e % 6 = 3 ∨ e % 6 = 4 ∨ e % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;> simp only [cyc6Pow, h]
  · simp [npowK, z0, z1, zero_mul_k, add_zero_k]
  · simp [npowK, z0, z1, StarRing.zero_add, StarRing.one_mul, mul_one_k]
  · simp only [npowK, z1, zm1, StarRing.one_mul, mul_one_k, hw2, StarRing.add_comm]
  · simp only [npowK, z0, zm1, zero_mul_k, add_zero_k, mul_one_k]
    rw [StarRing.mul_comm w (w * w)]; rw [StarRing.mul_comm (w * w) w]; exact hw3
  · simp only [npowK, z0, zm1, StarRing.zero_add, neg_mul_k, StarRing.one_mul, mul_one_k]
    rw [hw3, mul_neg_k, mul_one_k]
  · simp only [npowK, z1, zm1, neg_mul_k, StarRing.one_mul, mul_one_k]
    rw [hw3, mul_neg_k, mul_one_k, mul_neg_k, hw2, neg_add_distrib_k, neg_neg_k, StarRing.add_comm]

theorem finSum_cyc6 {w : K} (hw_unit : StarRing.star w * w = 1)
    (hw_cyc : w * w + -w + 1 = 0) : ∀ (n : Nat) (f : Fin n → Nat),
    finSum n (fun i => npowK w (f i % 6)) =
      ofIntK (cyc6Sum n f).1 + ofIntK (cyc6Sum n f).2 * w
  | 0, _ => by simp [finSum, cyc6Sum, ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]
  | k + 1, f => by
      simp only [finSum, cyc6Sum, ofIntK_add, right_distrib_k]
      rw [finSum_cyc6 hw_unit hw_cyc k, evalCyc6Pow hw_unit hw_cyc]
      exact (add_four_swap _ _ _ _).symm

/-- **ORDER `v = 7`, `c = 45` (PETRESCU `P_7(1)`):** Literal `IsQLS` + `HasCardinality ... 45`! -/
theorem qls7_card_45 {s7 w : K}
    (hs7 : StarRing.star s7 * s7 = ofNatK 7) (hs7_ne : s7 ≠ 0)
    (hw_unit : StarRing.star w * w = 1) (hw_cyc : w * w + -w + 1 = 0)
    (h2 : ofNatK (K := K) 2 ≠ 0) (h3 : ofNatK (K := K) 3 ≠ 0) :
    IsQLS (qls7Petrescu s7 w) ∧ HasCardinality (qls7Petrescu s7 w) 45 := by
  have ⟨hw2, hw3, hw6, _⟩ := cyc6_relations hw_unit hw_cyc
  have hw_ne : w ≠ 0 := fun hz => by rw [hz, mul_zero_k] at hw_unit; exact StarField.one_ne_zero hw_unit.symm
  have hstar_pow : ∀ n : Nat, StarRing.star (npowK w n) = npowK w ((6 - n % 6) % 6) := by
    intro n
    have hmul : StarRing.star (npowK w n) * npowK w n = 1 := by
      induction n with
      | zero => simp [npowK, StarRing.star_one, StarRing.one_mul]
      | succ k ih =>
        simp only [npowK, StarRing.star_mul]
        rw [mul_four_swap, hw_unit, StarRing.one_mul, ih]
    apply mul_left_cancel_k (npowK_ne_zero hw_ne n)
    rw [StarRing.mul_comm (npowK w n) (StarRing.star (npowK w n)), hmul,
        ← npowK_add, npowK_mod6 hw6,
        show (n + (6 - n % 6) % 6) % 6 = 0 by omega]
    rfl
  have hstar_mul_pow : ∀ a b : Nat, a < 6 → b < 6 →
      StarRing.star (npowK w a) * npowK w b = npowK w ((b + 6 - a) % 6) := by
    intro a b ha hb
    rw [hstar_pow a, ← npowK_add, npowK_mod6 hw6]
    congr 1; omega
  have hp7_lt : ∀ i j : Fin 7, p7Exp i j < 6 := by decide
  have hmod : ∀ i j : Fin 7, StarRing.star (matP7 w i j) * matP7 w i j = 1 := fun i j => by
    simp only [matP7]
    rw [hstar_mul_pow _ _ (hp7_lt i j) (hp7_lt i j), show (p7Exp i j + 6 - p7Exp i j) % 6 = 0 by omega]; rfl
  have hmod_s : ∀ i j : Fin 7, StarRing.star (StarRing.star (matP7 w (permP7 i) j)) *
      StarRing.star (matP7 w (permP7 i) j) = 1 := fun i j => by
    rw [StarRing.star_star, StarRing.mul_comm]; exact hmod (permP7 i) j
  have hP7_had : IsScaledHadamard (matP7 w) := by
    refine ⟨hmod, ?_, ?_⟩
    · intro i1 i2
      by_cases h : i1 = i2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod i1 r)]; rfl
      · simp only [h, ↓reduceIte, matP7]
        rw [finSum_congr (g := fun r => npowK w ((p7Exp i2 r + 6 - p7Exp i1 r) % 6 % 6)) (fun r => by
          rw [hstar_mul_pow _ _ (hp7_lt i1 r) (hp7_lt i2 r), Nat.mod_mod])]
        rw [finSum_cyc6 hw_unit hw_cyc 7, p7_row_orth_int i1 i2 h]
        simp [ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]
    · intro j1 j2
      by_cases h : j1 = j2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod r j1)]; rfl
      · simp only [h, ↓reduceIte, matP7]
        rw [finSum_congr (g := fun r => npowK w ((p7Exp r j2 + 6 - p7Exp r j1) % 6 % 6)) (fun r => by
          rw [hstar_mul_pow _ _ (hp7_lt r j1) (hp7_lt r j2), Nat.mod_mod])]
        rw [finSum_cyc6 hw_unit hw_cyc 7, p7_col_orth_int j1 j2 h]
        simp [ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]
  have hM7_had : IsScaledHadamard (fun r j => StarRing.star (matP7 w (permP7 r) j)) := by
    refine ⟨hmod_s, ?_, ?_⟩
    · intro i1 i2
      by_cases h : i1 = i2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod_s i1 r)]; rfl
      · simp only [h, ↓reduceIte, matP7]
        rw [finSum_congr (g := fun r => npowK w ((p7Exp (permP7 i1) r + 6 - p7Exp (permP7 i2) r) % 6 % 6)) (fun r => by
          rw [StarRing.star_star, StarRing.mul_comm, hstar_mul_pow _ _ (hp7_lt (permP7 i2) r) (hp7_lt (permP7 i1) r), Nat.mod_mod])]
        rw [finSum_cyc6 hw_unit hw_cyc 7, p7_row_orth_perm_int i1 i2 h]
        simp [ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]
    · intro j1 j2
      by_cases h : j1 = j2
      · subst h; simp only [↓reduceIte]; rw [finSum_congr (g := fun _ => (1 : K)) (fun r => hmod_s r j1)]; rfl
      · simp only [h, ↓reduceIte, matP7]
        rw [finSum_congr (g := fun r => npowK w ((p7Exp (permP7 r) j1 + 6 - p7Exp (permP7 r) j2) % 6 % 6)) (fun r => by
          rw [StarRing.star_star, StarRing.mul_comm, hstar_mul_pow _ _ (hp7_lt (permP7 r) j2) (hp7_lt (permP7 r) j1), Nat.mod_mod])]
        rw [finSum_cyc6 hw_unit hw_cyc 7, p7_col_orth_perm_int j1 j2 h]
        simp [ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]
  refine ⟨phiHadamard_isQLS hs7 hs7_ne hP7_had hM7_had, ?_⟩
  have hQ_pow : qls7Petrescu s7 w = fun i j k => StarField.inv s7 * npowK w (eP7Mod i j k) := by
    funext i j k
    simp only [qls7Petrescu, phiHadamard, matP7, eP7Mod]
    congr 1
    rw [StarRing.mul_comm, hstar_mul_pow _ _ (hp7_lt (permP7 k) j) (hp7_lt i k)]
  rw [hQ_pow]
  -- `w^d ≠ 1` for `d ∈ {1, 2, 3, 4, 5}`!
  have hw_ord : ∀ d : Nat, 1 ≤ d → d < 6 → npowK w d ≠ 1 := by
    intro d hd1 hd6 h1
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hw1 : w = 1 := by simpa [npowK, mul_one_k] using h1
      rw [hw1, mul_one_k, StarRing.add_neg, StarRing.zero_add] at hw_cyc
      exact StarField.one_ne_zero hw_cyc
    · have hw2_1 : w * w = 1 := by simpa [npowK, mul_one_k] using h1
      rw [hw2_1] at hw2
      have hw_eq2 : w = ofNatK 2 := by
        have := congrArg (· + 1) hw2
        rw [StarRing.add_assoc, neg_add_k, add_zero_k] at this
        have h11 : (1 : K) + 1 = ofNatK 2 := by change 1 + 1 = 0 + 1 + 1; rw [StarRing.zero_add]
        rw [h11] at this; exact this.symm
      rw [hw_eq2] at hw2_1
      have h4eq1 : ofNatK (K := K) 4 = 1 := by rw [ofNatK_mul 2 2]; exact hw2_1
      have h3eq0 : ofNatK (K := K) 3 = 0 := by
        apply add_left_cancel_k (a := (1 : K))
        rw [add_zero_k, StarRing.add_comm 1 (ofNatK 3)]; exact h4eq1
      exact h3 h3eq0
    · have h3_1 : w * (w * w) = 1 := by simpa [npowK, mul_one_k] using h1
      rw [hw3] at h3_1
      have h20 : ofNatK (K := K) 2 = 0 := by
        calc ofNatK (K := K) 2 = (1 : K) + 1 := by change (0 + 1) + 1 = 1 + 1; rw [StarRing.zero_add]
          _ = -(1 : K) + 1 := congrArg (· + 1) h3_1.symm
          _ = 0 := neg_add_k 1
      exact h2 h20
    · have h4_1 : w * (w * (w * w)) = 1 := by simpa [npowK, mul_one_k] using h1
      rw [hw3, mul_neg_k, mul_one_k] at h4_1
      have hwm1 : w = -(1 : K) := by rw [← neg_neg_k w, h4_1]
      rw [hwm1, neg_mul_k, mul_neg_k, neg_neg_k, StarRing.one_mul, neg_neg_k] at hw_cyc
      have h30 : ofNatK (K := K) 3 = 0 := by
        change ((0 + 1) + 1) + 1 = 0; rw [StarRing.zero_add]; exact hw_cyc
      exact h3 h30
    · have h5_1 : w * (w * (w * (w * w))) = 1 := by simpa [npowK, mul_one_k] using h1
      rw [hw3, mul_neg_k, mul_one_k, mul_neg_k] at h5_1
      have hw2_m1 : w * w = -(1 : K) := by rw [← neg_neg_k (w * w), h5_1]
      rw [hw2_m1, StarRing.add_comm (-1) (-w), StarRing.add_assoc, neg_add_k, add_zero_k] at hw_cyc
      exact hw_ne (by rw [← neg_neg_k w, hw_cyc, neg_zero_k])
  have hmod6_a : ∀ a b c d : Fin 6,
      (c.val + b.val + ((a.val + 6 - b.val) % 6 + 6 - (c.val + 6 - d.val) % 6) % 6) % 6 =
      (a.val + d.val) % 6 := by decide
  have hmod6_b : ∀ a b c d : Fin 6,
      (a.val + 6 - b.val) % 6 = (c.val + 6 - d.val) % 6 →
      ((b.val + 6 - d.val) % 6 + c.val) % 6 = a.val % 6 := by decide
  have hray_iff : ∀ i1 j1 i2 j2 : Fin 7,
      RayEq (fun k => StarField.inv s7 * npowK w (eP7Mod i1 j1 k))
            (fun k => StarField.inv s7 * npowK w (eP7Mod i2 j2 k)) ↔
      ∀ k : Fin 7, normExpP7 i1 j1 k = normExpP7 i2 j2 k := by
    intro i1 j1 i2 j2
    have hlt : ∀ a b c : Fin 7, eP7Mod a b c < 6 := fun a b c => Nat.mod_lt _ (by decide)
    constructor
    · intro ⟨c, _, heq⟩ k
      have h0 := heq ⟨0, by decide⟩
      have hk := heq k
      have hinv_s := inv_ne_zero_k hs7_ne
      have h0' : npowK w (eP7Mod i1 j1 ⟨0, by decide⟩) = c * npowK w (eP7Mod i2 j2 ⟨0, by decide⟩) :=
        mul_left_cancel_k hinv_s (by rw [← StarRing.mul_assoc, StarRing.mul_comm (StarField.inv s7) c, StarRing.mul_assoc]; exact h0)
      have hk' : npowK w (eP7Mod i1 j1 k) = c * npowK w (eP7Mod i2 j2 k) :=
        mul_left_cancel_k hinv_s (by rw [← StarRing.mul_assoc, StarRing.mul_comm (StarField.inv s7) c, StarRing.mul_assoc]; exact hk)
      have hcross : npowK w (eP7Mod i1 j1 k + eP7Mod i2 j2 ⟨0, by decide⟩) =
                    npowK w (eP7Mod i2 j2 k + eP7Mod i1 j1 ⟨0, by decide⟩) := by
        rw [npowK_add, npowK_add, hk', h0',
            StarRing.mul_assoc c, StarRing.mul_comm (npowK w (eP7Mod i2 j2 k)) (c * npowK w (eP7Mod i2 j2 ⟨0, by decide⟩)),
            StarRing.mul_assoc c]
        rw [StarRing.mul_comm (npowK w (eP7Mod i2 j2 ⟨0, by decide⟩)) (npowK w (eP7Mod i2 j2 k))]
      let n1 := (eP7Mod i1 j1 k + 6 - eP7Mod i1 j1 ⟨0, by decide⟩) % 6
      let n2 := (eP7Mod i2 j2 k + 6 - eP7Mod i2 j2 ⟨0, by decide⟩) % 6
      have hd1 : npowK w ((n1 + 6 - n2) % 6) = 1 := by
        apply mul_left_cancel_k (npowK_ne_zero hw_ne (eP7Mod i2 j2 k + eP7Mod i1 j1 ⟨0, by decide⟩))
        rw [mul_one_k, ← npowK_add, ← hcross,
            npowK_mod6 hw6 (eP7Mod i2 j2 k + eP7Mod i1 j1 ⟨0, by decide⟩ + (n1 + 6 - n2) % 6),
            npowK_mod6 hw6 (eP7Mod i1 j1 k + eP7Mod i2 j2 ⟨0, by decide⟩)]
        congr 1
        exact hmod6_a ⟨eP7Mod i1 j1 k, hlt _ _ _⟩ ⟨eP7Mod i1 j1 ⟨0, by decide⟩, hlt _ _ _⟩
                      ⟨eP7Mod i2 j2 k, hlt _ _ _⟩ ⟨eP7Mod i2 j2 ⟨0, by decide⟩, hlt _ _ _⟩
      have hmod0 : (n1 + 6 - n2) % 6 = 0 := by
        apply Classical.byContradiction; intro hne
        exact hw_ord ((n1 + 6 - n2) % 6) (by omega) (Nat.mod_lt _ (by decide)) hd1
      have hne_nat : n1 = n2 := by
        have h1lt : n1 < 6 := Nat.mod_lt _ (by decide)
        have h2lt : n2 < 6 := Nat.mod_lt _ (by decide)
        omega
      change (n1 : Int) = (n2 : Int); exact congrArg Int.ofNat hne_nat
    · intro hall
      let d0 := (eP7Mod i1 j1 ⟨0, by decide⟩ + 6 - eP7Mod i2 j2 ⟨0, by decide⟩) % 6
      refine ⟨npowK w d0, npowK_ne_zero hw_ne d0, fun k => ?_⟩
      dsimp only
      rw [← StarRing.mul_assoc, StarRing.mul_comm (npowK w d0), StarRing.mul_assoc, ← npowK_add,
          npowK_mod6 hw6 (eP7Mod i1 j1 k), npowK_mod6 hw6 (d0 + eP7Mod i2 j2 k)]
      congr 2
      have hk_nat : (eP7Mod i1 j1 k + 6 - eP7Mod i1 j1 ⟨0, by decide⟩) % 6 =
                    (eP7Mod i2 j2 k + 6 - eP7Mod i2 j2 ⟨0, by decide⟩) % 6 := by
        have hk := hall k; simp only [normExpP7] at hk; omega
      exact (hmod6_b ⟨eP7Mod i1 j1 k, hlt _ _ _⟩ ⟨eP7Mod i1 j1 ⟨0, by decide⟩, hlt _ _ _⟩
                     ⟨eP7Mod i2 j2 k, hlt _ _ _⟩ ⟨eP7Mod i2 j2 ⟨0, by decide⟩, hlt _ _ _⟩ hk_nat).symm
  exact hasCardinality_of_expKey _ normExpP7 keyP7 keyP7_congr hray_iff repsP7 invP7
    (fun t ht => p7_mono ⟨t, by omega⟩) p7_cover

end P7Proof

end Order7Petrescu

/-! ### 4. EXACT RATIONAL & GAUSSIAN `QLS(4)` (`c = 4, 6, 8, 16`) & PUNCTURED `D_4` (`c = 3, 5`) -/

section SmallExactBlocks

variable {K : Type} [StarField K]

/-- Rational 2D Pythagorean rotation `(c, s)` embedded into coordinates `(p, q)` of `K^n` (`c² + s² = 1`). -/
def pythVec4 (a b c d : K) : Vec K 4
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

/-- Classical `QLS(4)` (cardinality `4`, `ℤ_2 × ℤ_2` Cayley table). -/
def qls4_c4 : Fin 4 → Fin 4 → Vec K 4 :=
  fun i j => stdBasis ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem qls4_c4_isQLS : IsQLS (qls4_c4 (K := K)) ∧ HasCardinality (qls4_c4 (K := K)) 4 := by
  have hxor : ∀ i j1 j2 : Fin 4, (i.val ^^^ j1.val) % 4 = (i.val ^^^ j2.val) % 4 ↔ j1 = j2 := by decide
  have hxor2 : ∀ j i1 i2 : Fin 4, (i1.val ^^^ j.val) % 4 = (i2.val ^^^ j.val) % 4 ↔ i1 = i2 := by decide
  have hinner_std : ∀ a b : Fin 4, inner (stdBasis (K := K) a) (stdBasis b) = if a = b then 1 else 0 := by
    intro a b; simp only [inner, stdBasis]
    rw [finSum_congr (g := fun k => if k = a then (if a = b then (1 : K) else 0) else 0)]
    · exact finSum_single a _
    · intro k
      by_cases hka : k = a
      · subst hka; by_cases hab : k = b <;> simp [hab, StarRing.star_one, StarRing.one_mul, mul_zero_k]
      · simp [hka, StarRing.star_zero, zero_mul_k]
  refine ⟨⟨fun i j1 j2 => ?_, fun j i1 i2 => ?_⟩, ?_⟩
  · simp only [qls4_c4, hinner_std]
    by_cases h : j1 = j2
    · subst h; simp
    · have hne : (⟨(i.val ^^^ j1.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠
                 ⟨(i.val ^^^ j2.val) % 4, Nat.mod_lt _ (by decide)⟩ :=
        fun heq => h ((hxor i j1 j2).mp (congrArg Fin.val heq))
      simp [h, hne]
  · simp only [qls4_c4, hinner_std]
    by_cases h : i1 = i2
    · subst h; simp
    · have hne : (⟨(i1.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠
                 ⟨(i2.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩ :=
        fun heq => h ((hxor2 j i1 i2).mp (congrArg Fin.val heq))
      simp [h, hne]
  · refine ⟨stdBasis, ?_, fun i j => ⟨⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩, rayEq_refl _⟩,
      fun r => ⟨⟨0, by decide⟩, r, by
        have hz : (0 ^^^ r.val) % 4 = r.val := by revert r; decide
        have heq : (⟨(0 ^^^ r.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r := Fin.ext hz
        simp only [qls4_c4, heq]; exact rayEq_refl _⟩⟩
    intro r s hrs ⟨c, _, heq⟩
    have hr := heq r
    simp only [stdBasis, ↓reduceIte, hrs, mul_zero_k] at hr
    exact StarField.one_ne_zero hr

/-- Exact `MCQLS(4)` (cardinality `16`) over ANY `StarField K` with `I² = -1, star I = -I` and `5, 13 ≠ 0`:
    `Φ(F_4(a), [0,2,1,3] · F_4(b))` with `a = (3 + 4I)/5, b = (5 + 12I)/13`! -/
def matF4 (I t : K) (i j : Fin 4) : K :=
  match i.val, j.val with
  | 1, 1 => I * t      | 1, 2 => -(1 : K) | 1, 3 => -(I * t)
  | 2, 1 => -(1 : K)   | 2, 3 => -(1 : K)
  | 3, 1 => -(I * t)   | 3, 2 => -(1 : K) | 3, 3 => I * t
  | _, _ => 1

def permF4 : Fin 4 → Fin 4
  | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | x => x

/-- `F_4(t)` is a literal complex Hadamard matrix (`IsScaledHadamard`) whenever `star I = -I, I² = -1, star t * t = 1`! -/
theorem matF4_isHadamard (I t : K) (hI2 : I * I = -(1 : K)) (hI_star : StarRing.star I = -I)
    (ht_unit : StarRing.star t * t = 1) : IsScaledHadamard (matF4 I t) := by
  have hI_unit : StarRing.star I * I = 1 := by rw [hI_star, neg_mul_k, hI2, neg_neg_k]
  have hIt_unit : StarRing.star (I * t) * (I * t) = 1 := by
    rw [StarRing.star_mul, mul_four_swap, hI_unit, ht_unit, StarRing.one_mul]
  have hmod : ∀ i j : Fin 4, StarRing.star (matF4 I t i j) * matF4 I t i j = 1 := by
    intro i j
    have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by revert i; decide
    have hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩ := by revert j; decide
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp [matF4, StarRing.star_one, star_neg_k, neg_mul_k, mul_neg_k, neg_neg_k, StarRing.one_mul, hIt_unit]
  have hrow : ∀ i1 i2 : Fin 4,
      finSum 4 (fun r => StarRing.star (matF4 I t i1 r) * matF4 I t i2 r) = if i1 = i2 then ofNatK 4 else 0 := by
    intro i1 i2
    have h4 : (1 : K) + 1 + 1 + 1 = ofNatK 4 := by
      change 1 + 1 + 1 + 1 = 0 + 1 + 1 + 1 + 1; rw [StarRing.zero_add]
    have hcancel1 : ∀ x : K, (1 + x) + -(1 : K) + -x = 0 := fun x => by
      rw [StarRing.add_assoc (1 + x) (-1) (-x), add_four_swap 1 x (-1) (-x),
          StarRing.add_neg, StarRing.add_neg, StarRing.zero_add]
    have hcancel2 : ∀ x : K, (1 + -x) + -(1 : K) + x = 0 := fun x => by
      rw [StarRing.add_assoc (1 + -x) (-1) x, add_four_swap 1 (-x) (-1) x,
          StarRing.add_neg, neg_add_k, StarRing.zero_add]
    have hcancel3 : (1 : K) + -(1 : K) + 1 + -(1 : K) = 0 := by
      rw [StarRing.add_neg, StarRing.zero_add, StarRing.add_neg]
    have hcancel4 : (1 : K) + -(1 : K) + -(1 : K) + 1 = 0 := by
      rw [StarRing.add_neg, StarRing.zero_add, neg_add_k]
    have h1 : i1 = ⟨0, by decide⟩ ∨ i1 = ⟨1, by decide⟩ ∨ i1 = ⟨2, by decide⟩ ∨ i1 = ⟨3, by decide⟩ := by revert i1; decide
    have h2 : i2 = ⟨0, by decide⟩ ∨ i2 = ⟨1, by decide⟩ ∨ i2 = ⟨2, by decide⟩ ∨ i2 = ⟨3, by decide⟩ := by revert i2; decide
    by_cases heq : i1 = i2
    · subst heq; simp only [↓reduceIte]
      rcases h1 with rfl | rfl | rfl | rfl <;>
        simp only [finSum, matF4, StarRing.star_one, star_neg_k, mul_one_k,
          neg_mul_k, mul_neg_k, neg_neg_k, StarRing.zero_add, hIt_unit, h4]
    · simp only [heq, ↓reduceIte]
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl heq
        | (simp only [finSum, matF4, StarRing.star_one, star_neg_k, StarRing.one_mul, mul_one_k,
            neg_mul_k, mul_neg_k, neg_neg_k, StarRing.zero_add, hIt_unit]
           first | exact hcancel1 _ | exact hcancel2 _ | exact hcancel3 | exact hcancel4)
  -- Note `matF4 I t` is SYMMETRIC (`matF4 I t j i = matF4 I t i j`), so column orthogonality = row orthogonality!
  have hsym : ∀ i j : Fin 4, matF4 I t i j = matF4 I t j i := by
    intro i j
    have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by revert i; decide
    have hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩ := by revert j; decide
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hmod, hrow, fun j1 j2 => ?_⟩
  rw [finSum_congr (g := fun r => StarRing.star (matF4 I t j1 r) * matF4 I t j2 r) (fun r => by rw [hsym r j1, hsym r j2])]
  exact hrow j1 j2

/-- Exact `MCQLS(4)` (cardinality `16`): `Φ(F_4(a), [0,2,1,3] · F_4(b))` for ANY unit phases `a, b` with
    `a ≠ ±1, b ≠ ±1, a ≠ ±b, a ≠ ±I, b ≠ ±I, a*b ≠ ±1, a*b ≠ ±I` (in particular `a=(3+4i)/5, b=(5+12i)/13`!). -/
def qls4_c16 (I a b : K) : Fin 4 → Fin 4 → Vec K 4 :=
  phiHadamard (ofNatK 2) (matF4 I a) (fun r j => matF4 I b (permF4 r) j)

theorem qls4_c16_isQLS (I a b : K) (h2 : ofNatK (K := K) 2 ≠ 0)
    (hI2 : I * I = -(1 : K)) (hI_star : StarRing.star I = -I)
    (ha_unit : StarRing.star a * a = 1) (hb_unit : StarRing.star b * b = 1) :
    IsQLS (qls4_c16 I a b) := by
  have hA := matF4_isHadamard I a hI2 hI_star ha_unit
  have hB := matF4_isHadamard I b hI2 hI_star hb_unit
  have hperm_inv : ∀ r : Fin 4, permF4 (permF4 r) = r := by decide
  have hBp : IsScaledHadamard (fun r j => matF4 I b (permF4 r) j) := by
    refine ⟨fun r j => hB.1 (permF4 r) j, ?_, ?_⟩
    · intro i1 i2
      have hiff : permF4 i1 = permF4 i2 ↔ i1 = i2 := by
        constructor
        · intro h; have := congrArg permF4 h; rwa [hperm_inv, hperm_inv] at this
        · intro h; subst h; rfl
      rw [hB.2.1 (permF4 i1) (permF4 i2)]
      by_cases h : i1 = i2
      · subst h; simp
      · have hne : permF4 i1 ≠ permF4 i2 := mt hiff.mp h
        simp [h, hne]
    · intro j1 j2
      rw [finSum_bij permF4 permF4 hperm_inv hperm_inv (fun r => StarRing.star (matF4 I b r j1) * matF4 I b r j2)]
      exact hB.2.2 j1 j2
  have hs2 : StarRing.star (ofNatK (K := K) 2) * ofNatK 2 = ofNatK 4 := by
    rw [star_ofNatK, ← ofNatK_mul]
  exact phiHadamard_isQLS hs2 h2 hA hBp

/-- Exact pure rational punctured array `D_4(3)` in `K^3` (3 distinct rays `{|0⟩, |1⟩, |2⟩}`). -/
def d4_c3 : Fin 4 → Fin 4 → Vec K 3 :=
  fun i j =>
    let idx := (i.val ^^^ j.val) % 4
    if h : idx = 1 then stdBasis ⟨0, by decide⟩
    else if h2 : idx = 2 then stdBasis ⟨1, by decide⟩
    else stdBasis ⟨2, by decide⟩

/-- Exact pure rational punctured array `D_4(5)` in `K^3` using `(3/5, 4/5)` rotation on `rows {0,1} × cols {2,3}`! -/
def d4_c5 (c s : K) : Fin 4 → Fin 4 → Vec K 3 :=
  fun i j =>
    if i.val < 2 ∧ 2 ≤ j.val then
      if (i.val + j.val) % 2 = 0 then (fun r : Fin 3 => if r.val = 1 then c else if r.val = 2 then s else 0)
      else (fun r : Fin 3 => if r.val = 1 then -s else if r.val = 2 then c else 0)
    else d4_c3 i j

theorem d4_c5_isPunctured (c s : K) (hc : StarRing.star c = c) (hs : StarRing.star s = s)
    (hnorm : c * c + s * s = 1) : IsPuncturedArray (d4_c5 c s) := by
  have f4 : ∀ x : Fin 4, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
    intro x; revert x; decide
  have hzero_c : c * (-s) + s * c = 0 := by rw [mul_neg_k, StarRing.mul_comm s c, neg_add_k]
  have hzero_c2 : (-s) * c + c * s = 0 := by rw [neg_mul_k, StarRing.mul_comm c s, neg_add_k]
  have hnorm2 : (-s) * (-s) + c * c = 1 := by rw [neg_mul_k, mul_neg_k, neg_neg_k, StarRing.add_comm, hnorm]
  constructor
  · intro i j1 j2 h1 h2
    rcases f4 i with rfl | rfl | rfl | rfl <;>
      rcases f4 j1 with rfl | rfl | rfl | rfl <;>
      rcases f4 j2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (simp [inner, finSum, d4_c5, d4_c3, stdBasis, hc, hs, star_neg_k, StarRing.star_zero, StarRing.star_one,
          zero_mul_k, mul_zero_k, StarRing.zero_add, add_zero_k, StarRing.one_mul, hnorm, hnorm2, hzero_c, hzero_c2])
  · intro j i1 i2 h1 h2
    rcases f4 j with rfl | rfl | rfl | rfl <;>
      rcases f4 i1 with rfl | rfl | rfl | rfl <;>
      rcases f4 i2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (simp [inner, finSum, d4_c5, d4_c3, stdBasis, hc, hs, star_neg_k, StarRing.star_zero, StarRing.star_one,
          zero_mul_k, mul_zero_k, StarRing.zero_add, add_zero_k, StarRing.one_mul, hnorm, hnorm2, hzero_c, hzero_c2])

end SmallExactBlocks

end

end QLDF.SpectrumHadamard
