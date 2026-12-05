module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QLDF.Algebra
public import QLDF.QuantumLatin
public import QLDF.MCISQLSCrystals
public import QLDF.MCOQLS
public import QLDF.SpectrumHadamard
public import QLDF.SpectrumClosures

/-!
# Formal Statement Contract (`Challenge.lean`)

Palomar-compliant formal statement contract (≤ 1,000 lines, ≤ 100 KiB, zero `sorry`)
defining the exact propositions proved in `Solution.lean` across all three linked 2026
quantum combinatorial design frontiers:

1. **Chain Link 1 — QLS Cardinality Spectrum (`arXiv:2607.19969v2`, Table 6):**
   - `Stmt_QLS23_Card528`: Order `v = 23` (`c = 528`, 1/1 open) via unstarred `Φ(B_23, P_{(1 2)} B_23)`.
   - `Stmt_QLS7_Card41` & `Stmt_QLS7_Card45`: Starred Björck `B_7` (`c = 41`) and Petrescu `P_7(1)` (`c = 45`).
   - `Stmt_D5_Card11` & `Stmt_D5_Card20`: Punctured arrays `D_5(11)` (`IsPuncturedArray ∧ IsQLS (diagExt ...)`, inhabited in `NonVacuity.lean` over `Q5baI = ℚ(√5, b, a, i) = ℚ(ζ_5, 5^{-1/4}, i)`) and `D_5(20)` (`IsPuncturedArray` conditional on unit-modulus `(h, hd)` with phase-shifted inverse DFTs; 20 distinct rays verified outside Lean).
   - `Stmt_QLS7_RealO4_And_Comp34`: Real `O(4)` `IsONB` (with balance equation `(r₀²)c₃² + (r₁²)c₁² = (r₀²)s₃² + (r₁²)s₁²`) and `ℤ_4`-covariant `comp(3,4)` `IsQLS` (assuming prescribed 2- and 5-vector ONB inputs).
   - `Stmt_Bridge_IsQLS`: General `(k + 1, k)` QLS Bridge `IsQLS` requiring entrywise phase matching `B i k = ph i • A k i` (`bridgeQLS_card_additive` proved separately in `QLDF/QuantumLatin.lean`).
   - `Stmt_Spectrum_All101`: Finite `Nat`/list arithmetic covering lemma for the 101 Table 6 values over cited literature base squares.
2. **Chain Link 2 — Breaking the `n ≡ 2 (mod 4)` Barrier for `MCISQLS(n)` (`arXiv:2609.24653v1`):**
   - `Stmt_MCISQLS_7_Family`, `Stmt_MCISQLS_7_RatK`, & `Stmt_MCISQLS_7_Genus0_Curve`: Rational 1-parameter family inside the specified `ℤ_7`-cyclic `groupTensor` ansatz `matM7(a, b, c)` along `3a² + b² + c² = 1, (a - b)c = a(a + b)` (for `star t = t` and `t, t - 1, t + 1, 2t² - t + 1 ≠ 0`, excluding `t ∈ {0, 1, -1}` over `ℚ`) and concrete `RatK` witness at `t = 2`.
   - `Stmt_MCISQLS_8_Complex`: Explicit complex `MCISQLS(8)` (`n ≡ 0 (mod 4)`, `(1/6)ℤ[i,√5,√6]`).
   - `Stmt_MCISQLS_9_Golden`: Real Golden-Ratio `MCISQLS(9)` (`n ≡ 1 (mod 4)`, `(1/6)ℤ[√5]` on `ℤ_3 × ℤ_3`).
   - `Stmt_MCISQLS_11_Flat`: Flat pure-rational `±1/3` `MCISQLS(11)` (`n ≡ 3 (mod 4)`, `card = 66`) over `ℚ = RatK`.
   - `Stmt_MCISQLS_MultiplicativeClosure`: Universal parity-free closure `MCISQLS(n) × MCISQLS(m) × MCQLS(m) → MCISQLS(n * m)`.
3. **Chain Link 3 — Exact Obstructions & Witnesses for `MCOQLS(n)` Construction 3.2 (`arXiv:2609.29070v1`):**
   - `Stmt_MCOQLS_Obstructions_And_Witnesses`: Infinite `ℤ_{2k}` UNSAT, kernel-checked UNSAT on `ℤ_3, ℤ_2 × ℤ_2, ℤ_5`, and SAT witnesses on `𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11`.
   - `Stmt_MCOQLS_NonAbelian_Frontier`: Universal FPF-automorphism equivalence, UNSAT on all 7 non-abelian groups of order `≤ 12` plus `F_21`, and explicit non-abelian witness on `Heis(𝔽_3)` (`|G| = 27`; priority unknown).
-/

namespace Challenge

open QLDF.Algebra
open QLDF.QuantumLatin
open QLDF.MCISQLSCrystals
open QLDF.MCOQLS
open QLDF.SpectrumHadamard
open QLDF.SpectrumClosures

@[expose] public section

abbrev Stmt_QLS23_Card528 : Prop :=
  ∀ {K : Type} [StarField K] {s23 a : K},
    StarRing.star s23 * s23 = ofNatK 23 → s23 ≠ 0 →
    StarRing.star a * a = 1 →
    ofNatK 6 * (a * a) + ofNatK 11 * a + ofNatK 6 = 0 →
    ofNatK (K := K) 5 ≠ 0 → ofNatK (K := K) 11 ≠ 0 → ofNatK (K := K) 23 ≠ 0 →
    IsQLS (qls23 s23 a) ∧ HasCardinality (qls23 s23 a) 528

abbrev Stmt_QLS7_Card41 : Prop :=
  ∀ {K : Type} [StarField K] {s7 a : K},
    StarRing.star s7 * s7 = ofNatK 7 → s7 ≠ 0 →
    StarRing.star a * a = 1 →
    ofNatK 2 * (a * a) + ofNatK 3 * a + ofNatK 2 = 0 →
    ofNatK (K := K) 3 ≠ 0 → ofNatK (K := K) 7 ≠ 0 →
    IsQLS (qls7Bjorck s7 a) ∧ HasCardinality (qls7Bjorck s7 a) 41

abbrev Stmt_QLS7_Card45 : Prop :=
  ∀ {K : Type} [StarField K] {s7 w : K},
    StarRing.star s7 * s7 = ofNatK 7 → s7 ≠ 0 →
    StarRing.star w * w = 1 →
    w * w + -w + 1 = 0 →
    ofNatK (K := K) 2 ≠ 0 → ofNatK (K := K) 3 ≠ 0 →
    IsQLS (qls7Petrescu s7 w) ∧ HasCardinality (qls7Petrescu s7 w) 45

abbrev Stmt_D5_Card11 : Prop :=
  ∀ {K : Type} [StarField K] (z a b : K),
    npowK z 5 = 1 → StarRing.star z = npowK z 4 →
    1 + z + npowK z 2 + npowK z 3 + npowK z 4 = 0 →
    StarRing.star a = a → StarRing.star b = b →
    a * a = (b * b) * (z + npowK z 4) →
    ofNatK 2 * (a * a) + b * b = 1 →
    IsPuncturedArray (d5_11 z a b) ∧ IsQLS (diagExt (d5_11 z a b))

abbrev Stmt_D5_Card20 : Prop :=
  ∀ {K : Type} [StarField K] (I z : K),
    ofNatK (K := K) 4 ≠ 0 →
    I * I = -(1 : K) → StarRing.star I = -I →
    npowK z 5 = 1 → StarRing.star z = npowK z 4 →
    ∀ (h hd : Fin 4 → K),
      (∀ k : Fin 4, StarRing.star (h k) * h k = 1) →
      (∀ k : Fin 4, StarRing.star (hd k) * hd k = 1) →
      (∀ k : Fin 4, npowK z (5 - mult5 k) * dft4Inv I h k = dft4Inv I hd k) →
      IsPuncturedArray (cyclicSchurPunctured (d5_20_P z) (d5_20_V I h))

abbrev Stmt_QLS7_RealO4_And_Comp34 : Prop :=
  (∀ {K : Type} [StarField K] (c1 s1 c3 s3 r0 r1 : K),
    StarRing.star c1 = c1 → StarRing.star s1 = s1 →
    StarRing.star c3 = c3 → StarRing.star s3 = s3 →
    StarRing.star r0 = r0 → StarRing.star r1 = r1 →
    c1 * c1 + s1 * s1 = 1 → c3 * c3 + s3 * s3 = 1 →
    r0 * r0 + r1 * r1 = 1 →
    (r0 * r0) * (c3 * c3) + (r1 * r1) * (c1 * c1) = (r0 * r0) * (s3 * s3) + (r1 * r1) * (s1 * s1) →
    IsONB (realO4_V c1 s1 c3 s3 r0 r1)) ∧
  (∀ {K : Type} [StarField K] (I : K),
    I * I = -(1 : K) → StarRing.star I = -I →
    ∀ (v u a : Fin 3 → Vec K 5) (w2 w3 : Vec K 5) (e f : Fin 2 → Vec K 2),
      IsONB e → IsONB f →
      (∀ k : Fin 3, IsONB (fun t : Fin 5 => if t.val = 0 then a k else p4Apply I (t.val - 1) (v k))) →
      (∀ k : Fin 3, IsONB (fun t : Fin 5 => if t.val = 0 then a k else p4Apply I (t.val - 1) (u k))) →
      IsONB (fun t : Fin 5 => match t with
        | ⟨0,_⟩ => u ⟨0, lt_0_3⟩ | ⟨1,_⟩ => u ⟨1, lt_1_3⟩ | ⟨2,_⟩ => u ⟨2, lt_2_3⟩
        | ⟨3,_⟩ => p4Apply I 2 w2   | ⟨4,_⟩ => p4Apply I 1 w3) →
      IsONB (fun t : Fin 5 => match t with
        | ⟨0,_⟩ => v ⟨0, lt_0_3⟩ | ⟨1,_⟩ => v ⟨1, lt_1_3⟩ | ⟨2,_⟩ => v ⟨2, lt_2_3⟩
        | ⟨3,_⟩ => w2               | ⟨4,_⟩ => w3) →
      IsQLS (comp34QLS7 I v u a w2 w3 e f))

abbrev Stmt_Bridge_IsQLS : Prop :=
  ∀ {K : Type} [StarField K] {k : Nat}
    {A B : Fin (k + 1) → Fin (k + 1) → Vec K (k + 1)}
    {C : Fin k → Fin k → Vec K k}
    {D : Fin (k + 1) → Fin (k + 1) → Vec K k},
    IsQLS A → IsQLS B → IsQLS C → IsPuncturedArray D →
    ∀ (ph : Fin (k + 1) → K),
      (∀ i, StarRing.star (ph i) * ph i = 1) →
      (∀ i : Fin (k + 1), B i ⟨k, Nat.lt_succ_self k⟩ = smulVec (ph i) (A ⟨k, Nat.lt_succ_self k⟩ i)) →
      IsQLS (bridgeQLS A B C D)

abbrev Stmt_Spectrum_All101 : Prop :=
  v7OpenSet.all (fun c =>
    v7CoveredByBridge c || c == 37 || c == 39 || c == 38 || c == 40 || c == 42 || c == 41 || c == 45) = true ∧
  v9OpenSet.all v9CoveredByBridge54 = true ∧
  (∀ c : Nat, 11 ≤ c → c ≤ 119 → c ≠ 12 →
    ∃ v1 v2 : Nat, (6 ≤ v1 ∧ v1 ≤ 66 ∧ v1 ≠ 7) ∧ (v2 = 5 ∨ v2 = 30 ∨ v2 = 53) ∧ v1 + v2 = c) ∧
  19 + 13 + 68 + 1 = 101

abbrev Stmt_MCISQLS_7_Family : Prop :=
  ∀ {K : Type} [StarField K] (a b c : K),
    StarRing.star a = a → StarRing.star b = b → StarRing.star c = c →
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ofNatK 3 * (a * a) + b * b + c * c = 1 →
    (a - b) * c = a * (a + b) →
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 lt_0_7) (matM7 a b c))

abbrev Stmt_MCISQLS_7_RatK : Prop :=
  IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 7 lt_0_7)
    (matM7 (ofNatK (K := RatK) 2 * StarField.inv (ofNatK 7))
           (1 * StarField.inv (ofNatK 7))
           (ofNatK (K := RatK) 6 * StarField.inv (ofNatK 7))))

abbrev Stmt_MCISQLS_7_Genus0_Curve : Prop :=
  ∀ {K : Type} [StarField K] (t : K),
    StarRing.star t = t →
    t ≠ 0 → t - 1 ≠ 0 → t + 1 ≠ 0 →
    ofNatK 2 * (t * t) - t + 1 ≠ 0 →
    let invD := StarField.inv (ofNatK 2 * (t * t) - t + 1)
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 lt_0_7)
      (matM7 (t * (t - 1) * invD) ((t - 1) * invD) (t * (t + 1) * invD)))

abbrev Stmt_MCISQLS_8_Complex : Prop :=
  ∀ {K : Type} [StarField K] (I s5 s6 : K),
    I * I = -(1 : K) → StarRing.star I = -I →
    s5 * s5 = ofNatK 5 → StarRing.star s5 = s5 →
    s6 * s6 = ofNatK 6 → StarRing.star s6 = s6 →
    ofNatK (K := K) 6 ≠ 0 →
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 8 lt_0_8) (matM8 I s5 s6))

abbrev Stmt_MCISQLS_9_Golden : Prop :=
  ∀ {K : Type} [StarField K] (s5 : K),
    s5 * s5 = ofNatK 5 → StarRing.star s5 = s5 →
    ofNatK (K := K) 6 ≠ 0 →
    IsMCISQLS (groupTensor FinAbGroup.z3xz3 (matM9 s5))

abbrev Stmt_MCISQLS_MultiplicativeClosure : Prop :=
  ∀ {K : Type} [StarField K] {n m : Nat} (hm : 0 < m)
    {A : Fin n → Fin n → Vec K n} {B C : Fin m → Fin m → Vec K m},
    IsMCISQLS A → IsMCISQLS B → IsMCQLS C →
    IsMCISQLS (blockTensorMCISQLS hm A B C)

abbrev Stmt_MCOQLS_Obstructions_And_Witnesses : Prop :=
  (∀ (k : Nat) (hk : 0 < k) (θ η : Fin (2 * k) → Fin (2 * k)),
    ¬ IsConstruction32Pair (ZModG (2 * k) (mul2_pos hk)) (mul2_pos hk) θ η) ∧
  (∀ θ η : Fin 3 → Fin 3, ¬ IsConstruction32Pair (ZModG 3 lt_0_3) lt_0_3 θ η) ∧
  (∀ θ η : Fin 4 → Fin 4, ¬ IsConstruction32Pair Z2xZ2 lt_0_4 θ η) ∧
  (∀ θ η : Fin 5 → Fin 5, ¬ IsConstruction32Pair (ZModG 5 lt_0_5) lt_0_5 θ η) ∧
  IsConstruction32Pair Z3xZ3 lt_0_9 thetaF9 etaF9 ∧
  IsConstruction32Pair (ZModG 11 lt_0_11) lt_0_11 thetaZ11 etaZ11

abbrev Stmt_MCISQLS_11_Flat : Prop :=
  (∀ {K : Type} [StarField K], ofNatK (K := K) 3 ≠ 0 →
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 11 lt_0_11) (matM11 (K := K)))) ∧
  IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 11 lt_0_11) (matM11 (K := RatK)))

abbrev Stmt_MCOQLS_NonAbelian_Frontier : Prop :=
  (∀ {n : Nat} {G : FinGroup n}, IsTwoSidedGroup G → ∀ {η : Fin n → Fin n}, IsGroupAut G η →
    (IsOrthomorphism G η ↔ ∀ x : Fin n, η x = x → x = G.zero)) ∧
  (∀ θ η : Fin 6 → Fin 6, ¬ IsConstruction32Pair S3Group lt_0_6 θ η) ∧
  (∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair D4Group lt_0_8 θ η) ∧
  (∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair Q8Group lt_0_8 θ η) ∧
  (∀ θ η : Fin 10 → Fin 10, ¬ IsConstruction32Pair D5Group lt_0_10 θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair A4Group lt_0_12 θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair D6Group lt_0_12 θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair Dic3Group lt_0_12 θ η) ∧
  (∀ θ η : Fin 21 → Fin 21, ¬ IsConstruction32Pair F21Group lt_0_21 θ η) ∧
  (∃ a b : Fin 27, Heis3Group.add a b ≠ Heis3Group.add b a) ∧
  IsConstruction32Pair Heis3Group lt_0_27 thetaHeis3 etaHeis3

end

end Challenge
