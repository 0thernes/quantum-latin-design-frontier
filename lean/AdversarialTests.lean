module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Solution

/-!
# Adversarial & Sharpness Tests (`AdversarialTests.lean`)

Proves sharp negative / boundary theorems confirming that our definitions cannot be
satisfied vacuously or by broken mutations:

1. `adversarial_qls2_no_card_3`: No `QLS(2)` over ANY `StarField K` has cardinality `3`
   (the universal `v + 1` gap in `Spec(QLS(v)) = [v, v²] \ {v + 1}`!).
2. `adversarial_m7_broken_sign_not_onb`: Flipping a single nonzero entry sign at `(1, 2)`
   in `matM7 a b c` over ANY `StarField K` (with real `a, b, c`, `a ≠ 0`, `c ≠ 0`, `2 ≠ 0`)
   destroys `IsQLS (groupTensor (cyclic 7) (brokenMatM7 a b c))` (`inner = -2ac ≠ 0`).
3. `adversarial_c32_z2_unsat`: Explicit base-case obstruction on `ℤ_2`.
-/

namespace AdversarialTests

open QLDF.Algebra
open QLDF.QuantumLatin
open QLDF.MCISQLSCrystals
open QLDF.MCOQLS

@[expose] public section

private theorem neg_eq_of_add_eq_zero_k {K : Type} [StarRing K] {x y : K} (h : x + y = 0) :
    y = -x := by
  have h1 : -x + (x + y) = -x + 0 := congrArg (-x + ·) h
  rw [← StarRing.add_assoc, neg_add_k, StarRing.zero_add, add_zero_k] at h1
  exact h1

private theorem inner2_eq {K : Type} [StarField K] (u v : Vec K 2) :
    inner u v =
      StarRing.star (u ⟨0, by decide⟩) * v ⟨0, by decide⟩ +
      StarRing.star (u ⟨1, by decide⟩) * v ⟨1, by decide⟩ := by
  change (0 + StarRing.star (u ⟨0, by decide⟩) * v ⟨0, by decide⟩) +
         StarRing.star (u ⟨1, by decide⟩) * v ⟨1, by decide⟩ = _
  rw [StarRing.zero_add]

/-- In `K^2`, any two unit vectors `v, w` orthogonal to the same unit vector `u` share a ray! -/
theorem rayEq_orth_complement_2 {K : Type} [StarField K] {u v w : Vec K 2}
    (hu : inner u u = 1) (hv : inner v v = 1) (hw : inner w w = 1)
    (huv : inner u v = 0) (huw : inner u w = 0) :
    RayEq v w := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  have hu_ne : u i0 ≠ 0 ∨ u i1 ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have h0 : u i0 = 0 := Classical.byContradiction fun hn => h (Or.inl hn)
    have h1 : u i1 = 0 := Classical.byContradiction fun hn => h (Or.inr hn)
    have hzero : inner u u = 0 := by
      rw [inner2_eq]; change StarRing.star (u i0) * u i0 + StarRing.star (u i1) * u i1 = 0
      rw [h0, h1, mul_zero_k, StarRing.zero_add]
    rw [hzero] at hu; exact StarField.one_ne_zero hu.symm
  have hv_ne : v i0 ≠ 0 ∨ v i1 ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have h0 : v i0 = 0 := Classical.byContradiction fun hn => h (Or.inl hn)
    have h1 : v i1 = 0 := Classical.byContradiction fun hn => h (Or.inr hn)
    have hzero : inner v v = 0 := by
      rw [inner2_eq]; change StarRing.star (v i0) * v i0 + StarRing.star (v i1) * v i1 = 0
      rw [h0, h1, mul_zero_k, StarRing.zero_add]
    rw [hzero] at hv; exact StarField.one_ne_zero hv.symm
  have hw_ne : w i0 ≠ 0 ∨ w i1 ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have h0 : w i0 = 0 := Classical.byContradiction fun hn => h (Or.inl hn)
    have h1 : w i1 = 0 := Classical.byContradiction fun hn => h (Or.inr hn)
    have hzero : inner w w = 0 := by
      rw [inner2_eq]; change StarRing.star (w i0) * w i0 + StarRing.star (w i1) * w i1 = 0
      rw [h0, h1, mul_zero_k, StarRing.zero_add]
    rw [hzero] at hw; exact StarField.one_ne_zero hw.symm
  have huv_exp : StarRing.star (u i0) * v i0 + StarRing.star (u i1) * v i1 = 0 := by
    rw [← inner2_eq]; exact huv
  have huw_exp : StarRing.star (u i0) * w i0 + StarRing.star (u i1) * w i1 = 0 := by
    rw [← inner2_eq]; exact huw
  have hdet : v i0 * w i1 = v i1 * w i0 := by
    rcases hu_ne with hu0 | hu1
    · have hs0 : StarRing.star (u i0) ≠ 0 := star_ne_zero_k hu0
      have hv0 : StarRing.star (u i0) * v i0 = -(StarRing.star (u i1) * v i1) :=
        neg_eq_of_add_eq_zero_k (by rw [StarRing.add_comm]; exact huv_exp)
      have hw0 : StarRing.star (u i0) * w i0 = -(StarRing.star (u i1) * w i1) :=
        neg_eq_of_add_eq_zero_k (by rw [StarRing.add_comm]; exact huw_exp)
      apply mul_left_cancel_k hs0
      calc StarRing.star (u i0) * (v i0 * w i1)
          = (StarRing.star (u i0) * v i0) * w i1 := (StarRing.mul_assoc _ _ _).symm
        _ = (-(StarRing.star (u i1) * v i1)) * w i1 := by rw [hv0]
        _ = v i1 * (-(StarRing.star (u i1) * w i1)) := by
              rw [neg_mul_k, mul_neg_k]; congr 1
              rw [StarRing.mul_comm (StarRing.star (u i1)) (v i1), StarRing.mul_assoc]
        _ = v i1 * (StarRing.star (u i0) * w i0) := by rw [hw0]
        _ = StarRing.star (u i0) * (v i1 * w i0) := by
              rw [← StarRing.mul_assoc, StarRing.mul_comm (v i1), StarRing.mul_assoc]
    · have hs1 : StarRing.star (u i1) ≠ 0 := star_ne_zero_k hu1
      have hv1 : StarRing.star (u i1) * v i1 = -(StarRing.star (u i0) * v i0) :=
        neg_eq_of_add_eq_zero_k huv_exp
      have hw1 : StarRing.star (u i1) * w i1 = -(StarRing.star (u i0) * w i0) :=
        neg_eq_of_add_eq_zero_k huw_exp
      apply mul_left_cancel_k hs1
      calc StarRing.star (u i1) * (v i0 * w i1)
          = v i0 * (StarRing.star (u i1) * w i1) := by
              rw [← StarRing.mul_assoc, StarRing.mul_comm _ (v i0), StarRing.mul_assoc]
        _ = v i0 * (-(StarRing.star (u i0) * w i0)) := by rw [hw1]
        _ = (-(StarRing.star (u i0) * v i0)) * w i0 := by
              rw [mul_neg_k, neg_mul_k]; congr 1
              rw [← StarRing.mul_assoc, StarRing.mul_comm (v i0)]
        _ = (StarRing.star (u i1) * v i1) * w i0 := by rw [hv1]
        _ = StarRing.star (u i1) * (v i1 * w i0) := StarRing.mul_assoc _ _ _
  rcases hw_ne with hw0 | hw1
  · have hv0_ne : v i0 ≠ 0 := by
      intro hv0
      rw [hv0, zero_mul_k] at hdet
      have hv1 : v i1 = 0 := (mul_eq_zero_iff.mp hdet.symm).resolve_right hw0
      rcases hv_ne with h | h <;> exact h (by assumption)
    refine ⟨v i0 * StarField.inv (w i0), mul_ne_zero_k hv0_ne (inv_ne_zero_k hw0), fun k => ?_⟩
    have hk : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by revert k; decide
    rcases hk with rfl | rfl
    · rw [StarRing.mul_assoc, inv_mul_k hw0, mul_one_k]
    · rw [StarRing.mul_assoc, StarRing.mul_comm (StarField.inv (w i0)), ← StarRing.mul_assoc,
          hdet, StarRing.mul_assoc, StarField.mul_inv (w i0) hw0, mul_one_k]
  · have hv1_ne : v i1 ≠ 0 := by
      intro hv1
      rw [hv1, zero_mul_k] at hdet
      have hv0 : v i0 = 0 := (mul_eq_zero_iff.mp hdet).resolve_right hw1
      rcases hv_ne with h | h <;> exact h (by assumption)
    refine ⟨v i1 * StarField.inv (w i1), mul_ne_zero_k hv1_ne (inv_ne_zero_k hw1), fun k => ?_⟩
    have hk : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by revert k; decide
    rcases hk with rfl | rfl
    · rw [StarRing.mul_assoc, StarRing.mul_comm (StarField.inv (w i1)), ← StarRing.mul_assoc,
          ← hdet, StarRing.mul_assoc, StarField.mul_inv (w i1) hw1, mul_one_k]
    · rw [StarRing.mul_assoc, inv_mul_k hw1, mul_one_k]

/-- **SHARPNESS TEST 1 (`v + 1` GAP FOR `v = 2`):**
    No `QLS(2)` over any `StarField K` has cardinality `3`! -/
theorem adversarial_qls2_no_card_3 {K : Type} [StarField K] (Q : Fin 2 → Fin 2 → Vec K 2)
    (hQ : IsQLS Q) : ¬ HasCardinality Q 3 := by
  intro ⟨reps, hdist, _, hsurj⟩
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  have hne01 : i0 ≠ i1 := by decide
  have hdiag1 : RayEq (Q i0 i1) (Q i1 i0) :=
    rayEq_orth_complement_2 (by simpa using hQ.1 i0 i0 i0) (by simpa using hQ.1 i0 i1 i1)
      (by simpa using hQ.1 i1 i0 i0) (by simpa [hne01] using hQ.1 i0 i0 i1)
      (by simpa [hne01] using hQ.2 i0 i0 i1)
  have hdiag2 : RayEq (Q i0 i0) (Q i1 i1) :=
    rayEq_orth_complement_2 (by simpa using hQ.1 i0 i1 i1) (by simpa using hQ.1 i0 i0 i0)
      (by simpa using hQ.1 i1 i1 i1) (by simpa [hne01.symm] using hQ.1 i0 i1 i0)
      (by simpa [hne01] using hQ.2 i1 i0 i1)
  have h2rays : ∀ t : Fin 3, RayEq (reps t) (Q i0 i0) ∨ RayEq (reps t) (Q i0 i1) := by
    have hfin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by decide
    intro t
    rcases hsurj t with ⟨i, j, hrij⟩
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact Or.inl (rayEq_symm hrij)
    · exact Or.inr (rayEq_symm hrij)
    · exact Or.inr (rayEq_trans (rayEq_symm hrij) (rayEq_symm hdiag1))
    · exact Or.inl (rayEq_trans (rayEq_symm hrij) (rayEq_symm hdiag2))
  rcases h2rays ⟨0, by decide⟩ with h0 | h0 <;>
  rcases h2rays ⟨1, by decide⟩ with h1 | h1 <;>
  rcases h2rays ⟨2, by decide⟩ with h2 | h2
  · exact hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (rayEq_trans h0 (rayEq_symm h1))
  · exact hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (rayEq_trans h0 (rayEq_symm h1))
  · exact hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (rayEq_trans h0 (rayEq_symm h2))
  · exact hdist ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (rayEq_trans h1 (rayEq_symm h2))
  · exact hdist ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (rayEq_trans h1 (rayEq_symm h2))
  · exact hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (rayEq_trans h0 (rayEq_symm h2))
  · exact hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (rayEq_trans h0 (rayEq_symm h1))
  · exact hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (rayEq_trans h0 (rayEq_symm h1))

/-- **SHARPNESS TEST 2 (UNIVERSAL MUTATION KILL OVER ANY `StarField`):**
    Flipping a single nonzero entry sign at `(1, 2)` in `matM7 a b c` immediately destroys
    `IsQLS (groupTensor (cyclic 7) (brokenMatM7 a b c))` (`inner = -2ac ≠ 0`)! -/
def brokenMatM7 {K : Type} [StarField K] (a b c : K) : Fin 7 → Fin 7 → K := fun i j =>
  if i = ⟨1, by decide⟩ ∧ j = ⟨2, by decide⟩ then -(matM7 a b c i j) else matM7 a b c i j

theorem adversarial_m7_broken_sign_not_onb {K : Type} [StarField K] (a b c : K)
    (ha_real : StarRing.star a = a) (hc_real : StarRing.star c = c)
    (ha_ne : a ≠ 0) (hc_ne : c ≠ 0) (h2_ne : ofNatK (K := K) 2 ≠ 0) :
    ¬ IsQLS (groupTensor (FinAbGroup.cyclic 7 (by decide)) (brokenMatM7 a b c)) := by
  intro hQ
  have h13 := hQ.1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
  have hne : (⟨1, by decide⟩ : Fin 7) ≠ ⟨3, by decide⟩ := by decide
  simp only [hne, ↓reduceIte] at h13
  -- Evaluate the exact 7-term inner product of row 1 and row 3 of `brokenMatM7`:
  -- k=0: 0*0, k=1: 0*(-b), k=2: (-a)*c, k=3: (-b)*0, k=4: (-a)*a, k=5: c*(-a), k=6: a*a
  -- Total = -(a*c) + -(a*a) + -(c*a) + a*a = -(2*(a*c))!
  have heval : inner (groupTensor (FinAbGroup.cyclic 7 (by decide)) (brokenMatM7 a b c) ⟨0, by decide⟩ ⟨1, by decide⟩)
                     (groupTensor (FinAbGroup.cyclic 7 (by decide)) (brokenMatM7 a b c) ⟨0, by decide⟩ ⟨3, by decide⟩) =
               -(ofNatK 2 * (a * c)) := by
    have h2ac : ofNatK 2 * (a * c) = a * c + a * c := by
      change (0 + 1 + 1) * (a * c) = a * c + a * c
      rw [StarRing.zero_add, right_distrib_k, StarRing.one_mul]
    change ((((((0 + StarRing.star 0 * 0) + StarRing.star 0 * -b) + StarRing.star (-a) * c) +
             StarRing.star (-b) * 0) + StarRing.star (-a) * a) + StarRing.star c * -a) + StarRing.star a * a =
           -(ofNatK 2 * (a * c))
    rw [StarRing.star_zero, star_neg_k, ha_real, hc_real,
        zero_mul_k, zero_mul_k, mul_zero_k, StarRing.zero_add, StarRing.zero_add, StarRing.zero_add, add_zero_k,
        neg_mul_k, neg_mul_k, mul_neg_k, StarRing.mul_comm c a, h2ac, neg_add_distrib_k,
        StarRing.add_assoc (-(a * c)) (-(a * a)) (-(a * c)),
        StarRing.add_comm (-(a * a)) (-(a * c)),
        ← StarRing.add_assoc (-(a * c)) (-(a * c)) (-(a * a)),
        StarRing.add_assoc (-(a * c) + -(a * c)) (-(a * a)) (a * a),
        neg_add_k, add_zero_k]
  rw [heval] at h13
  have h2ac0 : ofNatK 2 * (a * c) = 0 := by
    rw [← neg_neg_k (ofNatK 2 * (a * c)), h13, neg_zero_k]
  exact mul_ne_zero_k h2_ne (mul_ne_zero_k ha_ne hc_ne) h2ac0

/-- **SHARPNESS TEST 3:** `ℤ_2` admits no Construction 3.2 pair (`MCOQLS`). -/
theorem adversarial_c32_z2_unsat :
    ∀ θ η : Fin 2 → Fin 2, ¬ IsConstruction32Pair (ZModG 2 (by decide)) (by decide) θ η :=
  c32_unsat_zmod_even 1 (by decide)

end

end AdversarialTests
