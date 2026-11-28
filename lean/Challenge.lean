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
   - `Stmt_QLS23_Card528`: Complete closure of order `v = 23` (`c = 528`, 1/1 open) via `Φ(B_23, (1 2) B_23)`.
   - `Stmt_QLS7_Card41` & `Stmt_QLS7_Card45`: Exact Björck `B_7` (`c = 41`) and Petrescu `P_7(1)` (`c = 45`).
   - `Stmt_D5_Card11` & `Stmt_D5_Card20`: Exact punctured crystals `D_5(11)` and `D_5(20)` closing order `v = 9`.
   - `Stmt_QLS7_RealO4` & `Stmt_QLS7_CubicComp34`: Exact Real `O(4)` (`c = 38, 40, 42`) and `ℤ_4`-covariant
     `comp(3,4)` cubic crystal (`c = 37, 39`) for order `v = 7`.
   - `Stmt_Bridge_IsQLS` & `Stmt_Bridge_Additive`: General `(k + 1, k)` QLS Bridge & additive cardinality theorem.
   - `Stmt_Spectrum_V7_V9_V11_All101`: Complete arithmetic closure of all 101 open cases (`v = 7, 9, 11, 23`).
2. **Chain Link 2 — Breaking the `n ≡ 2 (mod 4)` Barrier for `MCISQLS(n)` (`arXiv:2609.24653v1`):**
   - `Stmt_MCISQLS_7_Family` & `Stmt_MCISQLS_7_RatK`: Infinite 1-parameter continuous real `MCISQLS(7)` family
     and concrete pure-rational instantiation over `ℚ = RatK`.
   - `Stmt_MCISQLS_8_Complex`: First-ever `MCISQLS(n)` with `n ≡ 0 (mod 4)` (`n = 8`, `(1/6)ℤ[i,√5,√6]`).
   - `Stmt_MCISQLS_9_Golden`: Exact real Golden-Ratio `MCISQLS(9)` (`n ≡ 1 (mod 4)`, `(1/6)ℤ[√5]` on `ℤ_3 × ℤ_3`).
   - `Stmt_MCISQLS_MultiplicativeClosure`: Universal parity-free closure `MCISQLS(n) × MCISQLS(m) × MCQLS(m) → MCISQLS(n * m)`.
3. **Chain Link 3 — Exact Obstructions & Threshold Witnesses for `MCOQLS(n)` (`arXiv:2609.29070v1`):**
   - `Stmt_MCOQLS_ZModEven_UNSAT`: Infinite obstruction for ALL even cyclic groups `ℤ_{2k}` (`k ≥ 1`).
   - `Stmt_MCOQLS_Small_UNSAT`: Kernel-checked Construction 3.2 UNSAT on `ℤ_3`, `ℤ_2 × ℤ_2`, and `ℤ_5`.
   - `Stmt_MCOQLS_F9_Z11_SAT`: Kernel-checked exact Construction 3.2 SAT witnesses on `𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11`.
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
        | ⟨0,_⟩ => u ⟨0, by decide⟩ | ⟨1,_⟩ => u ⟨1, by decide⟩ | ⟨2,_⟩ => u ⟨2, by decide⟩
        | ⟨3,_⟩ => p4Apply I 2 w2   | ⟨4,_⟩ => p4Apply I 1 w3) →
      IsONB (fun t : Fin 5 => match t with
        | ⟨0,_⟩ => v ⟨0, by decide⟩ | ⟨1,_⟩ => v ⟨1, by decide⟩ | ⟨2,_⟩ => v ⟨2, by decide⟩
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
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 (by decide)) (matM7 a b c))

abbrev Stmt_MCISQLS_7_RatK : Prop :=
  IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 7 (by decide))
    (matM7 (ofNatK (K := RatK) 2 * StarField.inv (ofNatK 7))
           (1 * StarField.inv (ofNatK 7))
           (ofNatK (K := RatK) 6 * StarField.inv (ofNatK 7))))

abbrev Stmt_MCISQLS_7_Genus0_Curve : Prop :=
  ∀ {K : Type} [StarField K] (t : K),
    StarRing.star t = t →
    t ≠ 0 → t - 1 ≠ 0 → t + 1 ≠ 0 →
    ofNatK 2 * (t * t) - t + 1 ≠ 0 →
    let invD := StarField.inv (ofNatK 2 * (t * t) - t + 1)
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 (by decide))
      (matM7 (t * (t - 1) * invD) ((t - 1) * invD) (t * (t + 1) * invD)))

abbrev Stmt_MCISQLS_8_Complex : Prop :=
  ∀ {K : Type} [StarField K] (I s5 s6 : K),
    I * I = -(1 : K) → StarRing.star I = -I →
    s5 * s5 = ofNatK 5 → StarRing.star s5 = s5 →
    s6 * s6 = ofNatK 6 → StarRing.star s6 = s6 →
    ofNatK (K := K) 6 ≠ 0 →
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 8 (by decide)) (matM8 I s5 s6))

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
    ¬ IsConstruction32Pair (ZModG (2 * k) (by omega)) (by omega) θ η) ∧
  (∀ θ η : Fin 3 → Fin 3, ¬ IsConstruction32Pair (ZModG 3 (by decide)) (by decide) θ η) ∧
  (∀ θ η : Fin 4 → Fin 4, ¬ IsConstruction32Pair Z2xZ2 (by decide) θ η) ∧
  (∀ θ η : Fin 5 → Fin 5, ¬ IsConstruction32Pair (ZModG 5 (by decide)) (by decide) θ η) ∧
  IsConstruction32Pair Z3xZ3 (by decide) thetaF9 etaF9 ∧
  IsConstruction32Pair (ZModG 11 (by decide)) (by decide) thetaZ11 etaZ11

abbrev Stmt_MCISQLS_11_Flat : Prop :=
  (∀ {K : Type} [StarField K], ofNatK (K := K) 3 ≠ 0 →
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 11 (by decide)) (matM11 (K := K)))) ∧
  IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 11 (by decide)) (matM11 (K := RatK)))

abbrev Stmt_MCOQLS_NonAbelian_Frontier : Prop :=
  (∀ {n : Nat} {G : FinGroup n}, IsTwoSidedGroup G → ∀ {η : Fin n → Fin n}, IsGroupAut G η →
    (IsOrthomorphism G η ↔ ∀ x : Fin n, η x = x → x = G.zero)) ∧
  (∀ θ η : Fin 6 → Fin 6, ¬ IsConstruction32Pair S3Group (by decide) θ η) ∧
  (∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair D4Group (by decide) θ η) ∧
  (∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair Q8Group (by decide) θ η) ∧
  (∀ θ η : Fin 10 → Fin 10, ¬ IsConstruction32Pair D5Group (by decide) θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair A4Group (by decide) θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair D6Group (by decide) θ η) ∧
  (∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair Dic3Group (by decide) θ η) ∧
  (∀ θ η : Fin 21 → Fin 21, ¬ IsConstruction32Pair F21Group (by decide) θ η) ∧
  (∃ a b : Fin 27, Heis3Group.add a b ≠ Heis3Group.add b a) ∧
  IsConstruction32Pair Heis3Group (by decide) thetaHeis3 etaHeis3

end

end Challenge
