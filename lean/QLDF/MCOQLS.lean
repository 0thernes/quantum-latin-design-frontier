module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Exact Obstructions and Witnesses for `MCOQLS(n)` (`QLDF.MCOQLS`)

Literal formalization of Construction 3.2 (orthogonal orthomorphism pairs `(θ, η)` with
`θ(0) = 0`, `η ∈ Aut(G)`, and full-rank graph `Γ(θ) ⊆ G × G`) from `arXiv:2609.29070v1`
(Lv, Zhang, Cao, September 24, 2026), together with:
1. **Infinite Obstruction Theorem (`zmod_even_no_orthomorphism` & `c32_unsat_zmod_even`):**
   For EVERY `k ≥ 1`, the even-order cyclic group `ℤ_{2k}` admits NO orthomorphism at all
   (hence NO Construction 3.2 pair!).
2. **Kernel-Checked Small-Group Exact Obstructions:**
   `c32_unsat_z3` (`ℤ_3`), `c32_unsat_z2xz2` (`ℤ_2 × ℤ_2`), and `c32_unsat_z5` (`ℤ_5`).
3. **Kernel-Checked Exact SAT Witnesses:**
   `c32_sat_z3xz3` (`𝔽_9 = ℤ_3 × ℤ_3`) and `c32_sat_z11` (`ℤ_11`), proving exact optimality
   of the small-order obstruction threshold!
-/

namespace QLDF.MCOQLS

@[expose] public section

/-! ### Finite Group Structure on `Fin n` -/

/-- A finite group on `Fin n` with binary operation `add`, inverse `neg`, and identity `zero`. -/
structure FinGroup (n : Nat) where
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  zero : Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- The cyclic group `ℤ_n` (for `n > 0`). -/
def ZModG (n : Nat) (hn : 0 < n) : FinGroup n where
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg a := ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩
  zero := ⟨0, hn⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    have hlt := a.isLt
    by_cases ha : a.val = 0
    · simp [ha]
    · have h1 : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
      simp [h1, show a.val + (n - a.val) = n by omega]

/-- The elementary abelian group `ℤ_2 × ℤ_2` on `Fin 4`. -/
def Z2xZ2 : FinGroup 4 where
  add a b := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg a := a
  zero := ⟨0, by decide⟩
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide

/-- The elementary abelian group `ℤ_3 × ℤ_3` (`𝔽_9^+`) on `Fin 9`. -/
def Z3xZ3 : FinGroup 9 where
  add a b :=
    let q := (a.val / 3 + b.val / 3) % 3
    let r := (a.val % 3 + b.val % 3) % 3
    ⟨3 * q + r, by omega⟩
  neg a :=
    let q := (3 - a.val / 3) % 3
    let r := (3 - a.val % 3) % 3
    ⟨3 * q + r, by omega⟩
  zero := ⟨0, by decide⟩
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide

/-- A subset `H : Fin n → Bool` is a proper subgroup of `G`. -/
def IsProperSubgroup {n : Nat} (G : FinGroup n) (H : Fin n → Bool) : Prop :=
  H G.zero = true ∧
  (∃ x : Fin n, H x = false) ∧
  (∀ x y : Fin n, H x = true → H y = true → H (G.add x y) = true) ∧
  (∀ x : Fin n, H x = true → H (G.neg x) = true)

/-- A map `θ : Fin n → Fin n` is an orthomorphism of `G` if both `θ` and `x ↦ θ(x) - x` are injective. -/
def IsOrthomorphism {n : Nat} (G : FinGroup n) (θ : Fin n → Fin n) : Prop :=
  (∀ x y, θ x = θ y → x = y) ∧
  (∀ x y, G.add (θ x) (G.neg x) = G.add (θ y) (G.neg y) → x = y)

/-- Two orthomorphisms `θ, η` of `G` are orthogonal if `x ↦ θ(x) - η(x)` is injective. -/
def AreOrthogonalOrthos {n : Nat} (G : FinGroup n) (θ η : Fin n → Fin n) : Prop :=
  IsOrthomorphism G θ ∧ IsOrthomorphism G η ∧
  (∀ x y, G.add (θ x) (G.neg (η x)) = G.add (θ y) (G.neg (η y)) → x = y)

/-- A map `η : Fin n → Fin n` is a group automorphism of `G`. -/
def IsGroupAut {n : Nat} (G : FinGroup n) (η : Fin n → Fin n) : Prop :=
  (∀ x y, η (G.add x y) = G.add (η x) (η y)) ∧
  (∀ x y, η x = η y → x = y)

theorem pair_lt_sq {n : Nat} (x y : Fin n) : x.val * n + y.val < n * n := by
  have h1 : x.val + 1 ≤ n := x.isLt
  have h2 : (x.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
  have h3 : x.val * n + n = (x.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Encode `(x, y) ∈ Fin n × Fin n` into `Fin (n * n)`. -/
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

/-- Direct product `G × G` on `Fin (n * n)`. -/
def DirectProd {n : Nat} (G : FinGroup n) (hn : 0 < n) : FinGroup (n * n) where
  add p q := pairIdx (G.add (fstIdx p) (fstIdx q)) (G.add (sndIdx hn p) (sndIdx hn q))
  neg p := pairIdx (G.neg (fstIdx p)) (G.neg (sndIdx hn p))
  zero := pairIdx G.zero G.zero
  add_assoc a b c := by
    simp only [fst_pairIdx hn, snd_pairIdx hn, G.add_assoc]
  zero_add a := by
    simp only [fst_pairIdx hn, snd_pairIdx hn, G.zero_add, pairIdx_fst_snd hn]
  add_neg a := by
    simp only [fst_pairIdx hn, snd_pairIdx hn, G.add_neg]

/-- Full-rank graph condition: no proper subgroup `H` of `G × G` contains `{(x, θ x) | x ∈ G}`. -/
def HasFullRankGraph {n : Nat} (G : FinGroup n) (hn : 0 < n) (θ : Fin n → Fin n) : Prop :=
  ∀ H : Fin (n * n) → Bool, IsProperSubgroup (DirectProd G hn) H →
    ∃ x : Fin n, H (pairIdx x (θ x)) = false

/-- Literal statement of Construction 3.2 (`arXiv:2609.29070`):
    an orthogonal orthomorphism pair `(θ, η)` of `G` with `θ(0) = 0`, `η ∈ Aut(G)`, and
    full-rank graph `Γ(θ)` in `G × G`. -/
def IsConstruction32Pair {n : Nat} (G : FinGroup n) (hn : 0 < n)
    (θ η : Fin n → Fin n) : Prop :=
  θ G.zero = G.zero ∧
  IsGroupAut G η ∧
  AreOrthogonalOrthos G θ η ∧
  HasFullRankGraph G hn θ

/-! ### Finite Sum & Bijection Helpers over `Nat` -/

def natFinSum : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natFinSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem natFinSum_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    natFinSum m f = natFinSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natFinSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem natFinSum_zero (m : Nat) : natFinSum m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [natFinSum, ih]

theorem natFinSum_add {m : Nat} (f g : Fin m → Nat) :
    natFinSum m (fun i => f i + g i) = natFinSum m f + natFinSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natFinSum, ih]; omega

theorem natFinSum_single {m : Nat} (j : Fin m) (v : Nat) :
    natFinSum m (fun i => if i = j then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [natFinSum]
    by_cases h : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
      subst hj
      have hp : natFinSum k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then v else 0) = 0 := by
        rw [natFinSum_congr (g := fun _ => 0)]
        · exact natFinSum_zero k
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ :=
            fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
          simp [hne]
      rw [hp]; simp
    · have hlt : j.val < k := by omega
      let j' : Fin k := ⟨j.val, hlt⟩
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := fun heq => h (congrArg Fin.val heq).symm
      simp only [hlast, ↓reduceIte, Nat.add_zero]
      rw [natFinSum_congr (g := fun i : Fin k => if i = j' then v else 0)]
      · exact ih j'
      · intro i
        by_cases hi : i = j'
        · subst hi
          have heq : (⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩ : Fin (k + 1)) = j := Fin.ext rfl
          simp only [heq, ↓reduceIte]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := by
            intro heq; apply hi; apply Fin.ext
            exact congrArg (fun x : Fin (k + 1) => x.val) heq
          simp only [hi, hne, ↓reduceIte]

theorem natFinSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    natFinSum m (fun i => natFinSum n (fun j => f i j)) =
    natFinSum n (fun j => natFinSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [natFinSum]; exact (natFinSum_zero n).symm
  | succ k ih => simp only [natFinSum, ih, ← natFinSum_add]

theorem natFinSum_bij {m : Nat} (f g : Fin m → Fin m)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (F : Fin m → Nat) :
    natFinSum m (fun x => F (f x)) = natFinSum m F := by
  have h1 : natFinSum m (fun x => F (f x)) =
      natFinSum m (fun x => natFinSum m (fun y => if y = f x then F y else 0)) := by
    apply natFinSum_congr; intro x
    rw [natFinSum_congr (g := fun y => if y = f x then F (f x) else 0)]
    · exact (natFinSum_single (f x) (F (f x))).symm
    · intro y
      by_cases hy : y = f x
      · subst hy; simp
      · simp [hy]
  rw [h1, natFinSum_comm]
  apply natFinSum_congr; intro y
  rw [natFinSum_congr (g := fun x => if x = g y then F y else 0)]
  · exact natFinSum_single (g y) (F y)
  · intro x
    have hiff : y = f x ↔ x = g y := ⟨fun h => by rw [h, hgf], fun h => by rw [h, hfg]⟩
    by_cases hx : x = g y
    · have hy : y = f x := hiff.mpr hx
      have hL : (if y = f x then F y else 0) = F y := by rw [hy]; simp
      have hR : (if x = g y then F y else 0) = F y := by rw [hx]; simp
      rw [hL, hR]
    · have hy : y ≠ f x := mt hiff.mp hx
      simp only [hx, hy, ↓reduceIte]

theorem natFinSum_mod {m n : Nat} (f : Fin m → Nat) :
    natFinSum m (fun i => f i % n) % n = natFinSum m f % n := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natFinSum]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

theorem two_mul_natFinSum_id (m : Nat) :
    2 * natFinSum m (fun i => i.val) = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natFinSum]
    cases k with
    | zero => rfl
    | succ r =>
      have h1 : 2 * (natFinSum (r + 1) (fun i => i.val) + (r + 1)) =
                2 * natFinSum (r + 1) (fun i => i.val) + 2 * (r + 1) := Nat.mul_add _ _ _
      rw [h1, ih]
      change (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1)
      have hm1 : (r + 1) * r = r * (r + 1) := Nat.mul_comm _ _
      rw [hm1, ← Nat.add_mul]

/-- Every injective endofunction on `Fin m` is surjective (finite pigeonhole, zero Mathlib). -/
theorem fin_inj_surj : ∀ {m : Nat} (f : Fin m → Fin m),
    (∀ x y, f x = f y → x = y) → ∀ y : Fin m, ∃ x : Fin m, f x = y
  | 0, _, _, y => Fin.elim0 y
  | k + 1, f, hinj, y => by
      let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      let z := f last
      by_cases hy : y = z
      · exact ⟨last, hy.symm⟩
      · let swap : Fin (k + 1) → Fin (k + 1) :=
          fun w => if w = z then last else if w = last then z else w
        have hswap_inv : ∀ w : Fin (k + 1), swap (swap w) = w := by
          intro w
          by_cases h1 : w = z
          · rw [h1]; dsimp only [swap]; simp only [↓reduceIte]
            by_cases hzl : last = z <;> simp [hzl]
          · by_cases h2 : w = last
            · have hnz : last ≠ z := by rwa [← h2]
              rw [h2]; dsimp only [swap]; simp only [hnz, ↓reduceIte]
            · dsimp only [swap]; simp only [h1, h2, ↓reduceIte]
        have hswap_inj : ∀ u v, swap u = swap v → u = v := fun u v h => by
          have := congrArg swap h; rwa [hswap_inv, hswap_inv] at this
        have hswap_z : swap z = last := by dsimp only [swap]; simp
        have hlt_of_ne_z : ∀ w : Fin (k + 1), w ≠ z → (swap w).val < k := by
          intro w hw
          have hne : swap w ≠ last := fun h => hw (hswap_inj w z (by rw [h, hswap_z]))
          have hval : (swap w).val ≠ k := fun h => hne (Fin.ext h)
          have hlt := (swap w).isLt
          omega
        let f' : Fin k → Fin k := fun x =>
          ⟨(swap (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)).val,
           hlt_of_ne_z _ (fun h => Nat.ne_of_lt x.isLt (congrArg Fin.val (hinj _ last h)))⟩
        have hf'_inj : ∀ x1 x2 : Fin k, f' x1 = f' x2 → x1 = x2 := by
          intro x1 x2 h
          have hv : (swap (f ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩)).val =
                    (swap (f ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩)).val :=
            congrArg (fun a : Fin k => a.val) h
          have heq := hinj _ _ (hswap_inj _ _ (Fin.ext hv))
          exact Fin.ext (congrArg (fun a : Fin (k + 1) => a.val) heq)
        let y' : Fin k := ⟨(swap y).val, hlt_of_ne_z y hy⟩
        rcases fin_inj_surj f' hf'_inj y' with ⟨x', hx'⟩
        refine ⟨⟨x'.val, Nat.lt_succ_of_lt x'.isLt⟩, ?_⟩
        have hv : (swap (f ⟨x'.val, Nat.lt_succ_of_lt x'.isLt⟩)).val = (swap y).val :=
          congrArg (fun a : Fin k => a.val) hx'
        exact hswap_inj _ _ (Fin.ext hv)

theorem natFinSum_inj {m : Nat} (f : Fin m → Fin m) (hinj : ∀ x y, f x = f y → x = y)
    (F : Fin m → Nat) : natFinSum m (fun x => F (f x)) = natFinSum m F := by
  have hsurj := fin_inj_surj f hinj
  let g : Fin m → Fin m := fun y => Classical.choose (hsurj y)
  have hfg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  have hgf : ∀ x, g (f x) = x := fun x => hinj _ _ (hfg (f x))
  exact natFinSum_bij f g hfg hgf F

/-! ### Exact Infinite Obstruction Theorem (`ℤ_{2k}`) -/

/-- **INFINITE OBSTRUCTION THEOREM (`ℤ_{2k}`):**
    For EVERY `k ≥ 1`, the even-order cyclic group `ℤ_{2k}` admits NO orthomorphism at all! -/
theorem zmod_even_no_orthomorphism (k : Nat) (hk : 0 < k) :
    ∀ θ : Fin (2 * k) → Fin (2 * k), ¬ IsOrthomorphism (ZModG (2 * k) (by omega)) θ := by
  intro θ ⟨hinj, hdiff⟩
  let n := 2 * k
  have hn : 0 < n := by omega
  let G := ZModG n hn
  let d : Fin n → Fin n := fun x => G.add (θ x) (G.neg x)
  have hstep : ∀ x : Fin n, ((d x).val + x.val) % n = (θ x).val := by
    intro x
    have hx := x.isLt; have htx := (θ x).isLt
    change ((((θ x).val + (n - x.val) % n) % n) + x.val) % n = (θ x).val
    rw [Nat.mod_add_mod, Nat.add_assoc]
    by_cases hx0 : x.val = 0
    · simp only [hx0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
      exact Nat.mod_eq_of_lt htx
    · have hneg : (n - x.val) % n = n - x.val := Nat.mod_eq_of_lt (by omega)
      rw [hneg, show n - x.val + x.val = n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt htx
  let S := natFinSum n (fun x : Fin n => x.val)
  have hsum_theta : natFinSum n (fun x => (θ x).val) = S := natFinSum_inj θ hinj Fin.val
  have hsum_d : natFinSum n (fun x => (d x).val) = S := natFinSum_inj d hdiff Fin.val
  have hmod_eq : (S + S) % n = S % n := by
    calc (S + S) % n
        = (natFinSum n (fun x => (d x).val) + natFinSum n (fun x => x.val)) % n := by
            rw [hsum_d]
      _ = natFinSum n (fun x => (d x).val + x.val) % n := by rw [← natFinSum_add]
      _ = natFinSum n (fun x => ((d x).val + x.val) % n) % n := (natFinSum_mod _).symm
      _ = natFinSum n (fun x => (θ x).val) % n := by
            rw [natFinSum_congr hstep]
      _ = S % n := by rw [hsum_theta]
  have h2S : 2 * S = n * (n - 1) := two_mul_natFinSum_id n
  have hSS_mod : (S + S) % n = 0 := by
    have h1 : S + S = n * (n - 1) := by omega
    rw [h1, Nat.mul_mod_right]
  have hS_eq : S = k * (2 * k - 1) := by
    have h1 : 2 * S = 2 * (k * (2 * k - 1)) := by
      have hn_eq : n = 2 * k := rfl
      rw [h2S, hn_eq, Nat.mul_assoc]
    omega
  have hS_mod : S % n = k := by
    have hdecomp : S = (2 * k) * (k - 1) + k := by
      rw [hS_eq]
      have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    rw [hdecomp]
    change (n * (k - 1) + k) % n = k
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hSS_mod, hS_mod] at hmod_eq
  omega

/-- Corollary: NO even-order cyclic group `ℤ_{2k}` (`k ≥ 1`) admits a Construction 3.2 pair! -/
theorem c32_unsat_zmod_even (k : Nat) (hk : 0 < k) :
    ∀ θ η : Fin (2 * k) → Fin (2 * k), ¬ IsConstruction32Pair (ZModG (2 * k) (by omega)) (by omega) θ η :=
  fun θ _ h => zmod_even_no_orthomorphism k hk θ h.2.2.1.1

/-! ### Kernel-Checked Small-Group Exact Obstructions (`ℤ_3`, `ℤ_2 × ℤ_2`, `ℤ_5`) -/

theorem fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by revert x; decide

theorem fin4_cases (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  revert x; decide

theorem fin5_cases (x : Fin 5) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨
    x = ⟨3, by decide⟩ ∨ x = ⟨4, by decide⟩ := by revert x; decide

theorem aut_zero_of_add_zero {n : Nat} {G : FinGroup n}
    (hadd_zero : ∀ a, G.add a G.zero = a)
    {η : Fin n → Fin n} (h : IsGroupAut G η) : η G.zero = G.zero := by
  have h1 : η (G.add G.zero G.zero) = G.add (η G.zero) (η G.zero) := h.1 G.zero G.zero
  rw [G.zero_add] at h1
  have h2 := congrArg (fun w => G.add w (G.neg (η G.zero))) h1
  rw [G.add_neg, G.add_assoc, G.add_neg, hadd_zero] at h2
  exact h2.symm

/-- **KERNEL-CHECKED OBSTRUCTION (`ℤ_3`):** `ℤ_3` admits NO Construction 3.2 pair! -/
theorem c32_unsat_z3 :
    ∀ θ η : Fin 3 → Fin 3, ¬ IsConstruction32Pair (ZModG 3 (by decide)) (by decide) θ η := by
  intro θ η ⟨hθ0, hηaut, ⟨hθ, hη, horth⟩, _⟩
  change θ ⟨0, by decide⟩ = ⟨0, by decide⟩ at hθ0
  have hη0 : η ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
    aut_zero_of_add_zero (fun a => by apply Fin.ext; simp [ZModG, Nat.mod_eq_of_lt a.isLt]) hηaut
  have hθ1_ne0 : θ ⟨1, by decide⟩ ≠ ⟨0, by decide⟩ := fun h =>
    absurd (hθ.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (h.trans hθ0.symm)) (by decide)
  have hη1_ne0 : η ⟨1, by decide⟩ ≠ ⟨0, by decide⟩ := fun h =>
    absurd (hη.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (h.trans hη0.symm)) (by decide)
  have hθd1 : (ZModG 3 (by decide)).add (θ ⟨1, by decide⟩) ((ZModG 3 (by decide)).neg ⟨1, by decide⟩) ≠ ⟨0, by decide⟩ := by
    intro h
    have h0 : (ZModG 3 (by decide)).add (θ ⟨0, by decide⟩) ((ZModG 3 (by decide)).neg ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
      rw [hθ0]; decide
    exact absurd (hθ.2 ⟨1, by decide⟩ ⟨0, by decide⟩ (h.trans h0.symm)) (by decide)
  have hηd1 : (ZModG 3 (by decide)).add (η ⟨1, by decide⟩) ((ZModG 3 (by decide)).neg ⟨1, by decide⟩) ≠ ⟨0, by decide⟩ := by
    intro h
    have h0 : (ZModG 3 (by decide)).add (η ⟨0, by decide⟩) ((ZModG 3 (by decide)).neg ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
      rw [hη0]; decide
    exact absurd (hη.2 ⟨1, by decide⟩ ⟨0, by decide⟩ (h.trans h0.symm)) (by decide)
  have hdiff1 : (ZModG 3 (by decide)).add (θ ⟨1, by decide⟩) ((ZModG 3 (by decide)).neg (η ⟨1, by decide⟩)) ≠ ⟨0, by decide⟩ := by
    intro h
    have h0 : (ZModG 3 (by decide)).add (θ ⟨0, by decide⟩) ((ZModG 3 (by decide)).neg (η ⟨0, by decide⟩)) = ⟨0, by decide⟩ := by
      rw [hθ0, hη0]; decide
    exact absurd (horth ⟨1, by decide⟩ ⟨0, by decide⟩ (h.trans h0.symm)) (by decide)
  rcases fin3_cases (θ ⟨1, by decide⟩) with h1 | h1 | h1
  · exact hθ1_ne0 h1
  · rw [h1] at hθd1; exact hθd1 (by decide)
  · rcases fin3_cases (η ⟨1, by decide⟩) with h2 | h2 | h2
    · exact hη1_ne0 h2
    · rw [h2] at hηd1; exact hηd1 (by decide)
    · rw [h1, h2] at hdiff1; exact hdiff1 (by decide)

def z2xz2Map1 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩

def z2xz2Map2 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩

def z2xz2Sub1 (p : Fin 16) : Bool := decide (p.val % 4 = (z2xz2Map1 (fstIdx p)).val)
def z2xz2Sub2 (p : Fin 16) : Bool := decide (p.val % 4 = (z2xz2Map2 (fstIdx p)).val)

theorem z2xz2Sub1_proper : IsProperSubgroup (DirectProd Z2xZ2 (by decide)) z2xz2Sub1 :=
  ⟨by decide, ⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩

theorem z2xz2Sub2_proper : IsProperSubgroup (DirectProd Z2xZ2 (by decide)) z2xz2Sub2 :=
  ⟨by decide, ⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩

theorem z2xz2Sub1_graph : ∀ y : Fin 4, z2xz2Sub1 (pairIdx y (z2xz2Map1 y)) = true := by decide
theorem z2xz2Sub2_graph : ∀ y : Fin 4, z2xz2Sub2 (pairIdx y (z2xz2Map2 y)) = true := by decide

/-- **KERNEL-CHECKED OBSTRUCTION (`ℤ_2 × ℤ_2`):** `ℤ_2 × ℤ_2` admits NO Construction 3.2 pair!
    Every normalized orthomorphism of `ℤ_2 × ℤ_2` is a linear automorphism `(1 2 3)` or `(1 3 2)`,
    so its graph `Γ(θ)` is a proper subgroup of `(ℤ_2 × ℤ_2)^2` of order 4 (`< 16`). -/
theorem c32_unsat_z2xz2 :
    ∀ θ η : Fin 4 → Fin 4, ¬ IsConstruction32Pair Z2xZ2 (by decide) θ η := by
  intro θ _ ⟨hθ0, _, ⟨hθ, _, _⟩, hfull⟩
  change θ ⟨0, by decide⟩ = ⟨0, by decide⟩ at hθ0
  have hne0 : ∀ x : Fin 4, x ≠ ⟨0, by decide⟩ → θ x ≠ ⟨0, by decide⟩ := fun x hx h =>
    hx (hθ.1 x ⟨0, by decide⟩ (h.trans hθ0.symm))
  have hnex : ∀ x : Fin 4, x ≠ ⟨0, by decide⟩ → θ x ≠ x := fun x hx h => by
    have hdx : Z2xZ2.add (θ x) (Z2xZ2.neg x) = ⟨0, by decide⟩ := by rw [h]; exact Z2xZ2.add_neg x
    have hd0 : Z2xZ2.add (θ ⟨0, by decide⟩) (Z2xZ2.neg ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
      rw [hθ0]; decide
    exact hx (hθ.2 x ⟨0, by decide⟩ (hdx.trans hd0.symm))
  rcases fin4_cases (θ ⟨1, by decide⟩) with hθ1 | hθ1 | hθ1 | hθ1
  · exact hne0 ⟨1, by decide⟩ (by decide) hθ1
  · exact hnex ⟨1, by decide⟩ (by decide) hθ1
  · -- θ(1) = 2 forces θ = z2xz2Map1
    have hθ2 : θ ⟨2, by decide⟩ = ⟨3, by decide⟩ := by
      rcases fin4_cases (θ ⟨2, by decide⟩) with h | h | h | h
      · exact absurd h (hne0 ⟨2, by decide⟩ (by decide))
      · rcases fin4_cases (θ ⟨3, by decide⟩) with h3 | h3 | h3 | h3
        · exact absurd h3 (hne0 ⟨3, by decide⟩ (by decide))
        · exact absurd (hθ.1 ⟨3, by decide⟩ ⟨2, by decide⟩ (h3.trans h.symm)) (by decide)
        · exact absurd (hθ.1 ⟨3, by decide⟩ ⟨1, by decide⟩ (h3.trans hθ1.symm)) (by decide)
        · exact absurd h3 (hnex ⟨3, by decide⟩ (by decide))
      · exact absurd h (hnex ⟨2, by decide⟩ (by decide))
      · exact h
    have hθ3 : θ ⟨3, by decide⟩ = ⟨1, by decide⟩ := by
      rcases fin4_cases (θ ⟨3, by decide⟩) with h | h | h | h
      · exact absurd h (hne0 ⟨3, by decide⟩ (by decide))
      · exact h
      · exact absurd (hθ.1 ⟨3, by decide⟩ ⟨1, by decide⟩ (h.trans hθ1.symm)) (by decide)
      · exact absurd h (hnex ⟨3, by decide⟩ (by decide))
    rcases hfull z2xz2Sub1 z2xz2Sub1_proper with ⟨x, hx⟩
    have hθf : θ x = z2xz2Map1 x := by
      rcases fin4_cases x with rfl | rfl | rfl | rfl
      · exact hθ0
      · exact hθ1
      · exact hθ2
      · exact hθ3
    rw [hθf, z2xz2Sub1_graph x] at hx; exact absurd hx (by decide)
  · -- θ(1) = 3 forces θ = z2xz2Map2
    have hθ2 : θ ⟨2, by decide⟩ = ⟨1, by decide⟩ := by
      rcases fin4_cases (θ ⟨2, by decide⟩) with h | h | h | h
      · exact absurd h (hne0 ⟨2, by decide⟩ (by decide))
      · exact h
      · exact absurd h (hnex ⟨2, by decide⟩ (by decide))
      · exact absurd (hθ.1 ⟨2, by decide⟩ ⟨1, by decide⟩ (h.trans hθ1.symm)) (by decide)
    have hθ3 : θ ⟨3, by decide⟩ = ⟨2, by decide⟩ := by
      rcases fin4_cases (θ ⟨3, by decide⟩) with h | h | h | h
      · exact absurd h (hne0 ⟨3, by decide⟩ (by decide))
      · exact absurd (hθ.1 ⟨3, by decide⟩ ⟨2, by decide⟩ (h.trans hθ2.symm)) (by decide)
      · exact h
      · exact absurd h (hnex ⟨3, by decide⟩ (by decide))
    rcases hfull z2xz2Sub2 z2xz2Sub2_proper with ⟨x, hx⟩
    have hθf : θ x = z2xz2Map2 x := by
      rcases fin4_cases x with rfl | rfl | rfl | rfl
      · exact hθ0
      · exact hθ1
      · exact hθ2
      · exact hθ3
    rw [hθf, z2xz2Sub2_graph x] at hx; exact absurd hx (by decide)

def z5OrthCheck (v1 v2 v3 v4 : Fin 5) : Bool :=
  let f : Fin 5 → Fin 5
    | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2 | ⟨3, _⟩ => v3 | ⟨4, _⟩ => v4
  let inj := (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    if f x == f y then x == y else true
  let d2 := (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    if ((f x).val + 5 - x.val) % 5 == ((f y).val + 5 - y.val) % 5 then x == y else true
  inj && d2

theorem z5_only_linear_orthos :
    ∀ v1 v2 v3 v4 : Fin 5, z5OrthCheck v1 v2 v3 v4 = true →
      (v1.val = 2 ∧ v2.val = 4 ∧ v3.val = 1 ∧ v4.val = 3) ∨
      (v1.val = 3 ∧ v2.val = 1 ∧ v3.val = 4 ∧ v4.val = 2) ∨
      (v1.val = 4 ∧ v2.val = 3 ∧ v3.val = 2 ∧ v4.val = 1) := by decide

def z5Sub (c : Nat) (p : Fin 25) : Bool := decide (p.val % 5 = (c * (p.val / 5)) % 5)

theorem z5Sub_proper_2 : IsProperSubgroup (DirectProd (ZModG 5 (by decide)) (by decide)) (z5Sub 2) :=
  ⟨by decide, ⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩
theorem z5Sub_proper_3 : IsProperSubgroup (DirectProd (ZModG 5 (by decide)) (by decide)) (z5Sub 3) :=
  ⟨by decide, ⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩
theorem z5Sub_proper_4 : IsProperSubgroup (DirectProd (ZModG 5 (by decide)) (by decide)) (z5Sub 4) :=
  ⟨by decide, ⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩

/-- **KERNEL-CHECKED OBSTRUCTION (`ℤ_5`):** `ℤ_5` admits NO Construction 3.2 pair! -/
theorem c32_unsat_z5 :
    ∀ θ η : Fin 5 → Fin 5, ¬ IsConstruction32Pair (ZModG 5 (by decide)) (by decide) θ η := by
  intro θ _ ⟨hθ0, _, ⟨hθ, _, _⟩, hfull⟩
  change θ ⟨0, by decide⟩ = ⟨0, by decide⟩ at hθ0
  let v1 := θ ⟨1, by decide⟩
  let v2 := θ ⟨2, by decide⟩
  let v3 := θ ⟨3, by decide⟩
  let v4 := θ ⟨4, by decide⟩
  let f : Fin 5 → Fin 5
    | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2 | ⟨3, _⟩ => v3 | ⟨4, _⟩ => v4
  have hθ_eq : ∀ x : Fin 5, θ x = f x := by
    intro x; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
    · exact hθ0
    · rfl
    · rfl
    · rfl
    · rfl
  have hchk : z5OrthCheck v1 v2 v3 v4 = true := by
    unfold z5OrthCheck
    rw [Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]; intro x _
      rw [List.all_eq_true]; intro y _
      split
      · next h =>
          have hfxy : f x = f y := beq_iff_eq.mp h
          have hxy : x = y := hθ.1 x y (by rw [hθ_eq x, hθ_eq y, hfxy])
          simp [hxy]
      · rfl
    · rw [List.all_eq_true]; intro x _
      rw [List.all_eq_true]; intro y _
      split
      · next h =>
          have h' : ((f x).val + 5 - x.val) % 5 = ((f y).val + 5 - y.val) % 5 := beq_iff_eq.mp h
          have hd : (ZModG 5 (by decide)).add (θ x) ((ZModG 5 (by decide)).neg x) =
                    (ZModG 5 (by decide)).add (θ y) ((ZModG 5 (by decide)).neg y) := by
            apply Fin.ext
            rw [hθ_eq x, hθ_eq y]
            change ((f x).val + (5 - x.val) % 5) % 5 = ((f y).val + (5 - y.val) % 5) % 5
            have hm : ∀ (a b : Fin 5), (a.val + (5 - b.val) % 5) % 5 = (a.val + 5 - b.val) % 5 := by decide
            rw [hm (f x) x, hm (f y) y]; exact h'
          have hxy : x = y := hθ.2 x y hd
          simp [hxy]
      · rfl
  have kill_linear : ∀ (c : Nat),
      IsProperSubgroup (DirectProd (ZModG 5 (by decide)) (by decide)) (z5Sub c) →
      (∀ x : Fin 5, (θ x).val = (c * x.val) % 5) → False := by
    intro c hHprop hlin
    rcases hfull (z5Sub c) hHprop with ⟨x, hx⟩
    have htrue : z5Sub c (pairIdx x (θ x)) = true := by
      dsimp only [z5Sub, pairIdx]
      rw [decide_eq_true_eq]
      have hdiv : (x.val * 5 + (θ x).val) / 5 = x.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (θ x).isLt, Nat.add_zero]
      have hmod : (x.val * 5 + (θ x).val) % 5 = (θ x).val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (θ x).isLt]
      rw [hdiv, hmod, hlin x]
    rw [htrue] at hx; exact absurd hx (by decide)
  rcases z5_only_linear_orthos v1 v2 v3 v4 hchk with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · apply kill_linear 2 z5Sub_proper_2
    intro x; rw [hθ_eq x]; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  · apply kill_linear 3 z5Sub_proper_3
    intro x; rw [hθ_eq x]; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  · apply kill_linear 4 z5Sub_proper_4
    intro x; rw [hθ_eq x]; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4

/-! ### Kernel-Checked Exact SAT Witnesses (`𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11`) -/

def thetaF9 : Fin 9 → Fin 9
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨6, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨7, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨1, by decide⟩ | ⟨7, _⟩ => ⟨8, by decide⟩ | ⟨8, _⟩ => ⟨5, by decide⟩

def etaF9 : Fin 9 → Fin 9
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨6, by decide⟩ | ⟨4, _⟩ => ⟨8, by decide⟩ | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨3, by decide⟩ | ⟨7, _⟩ => ⟨5, by decide⟩ | ⟨8, _⟩ => ⟨4, by decide⟩

def repeatAdd {n : Nat} (G : FinGroup n) (g : Fin n) : Nat → Fin n
  | 0 => G.zero
  | k + 1 => G.add (repeatAdd G g k) g

def dpF9 : FinGroup (9 * 9) := DirectProd Z3xZ3 (by decide)

theorem f9_gen1 :
    dpF9.add (dpF9.add (pairIdx (n := 9) ⟨2, by decide⟩ (thetaF9 ⟨2, by decide⟩))
                       (pairIdx (n := 9) ⟨4, by decide⟩ (thetaF9 ⟨4, by decide⟩)))
             (pairIdx (n := 9) ⟨7, by decide⟩ (thetaF9 ⟨7, by decide⟩)) =
    pairIdx (n := 9) ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide

theorem f9_gen2 :
    dpF9.add (dpF9.add (pairIdx (n := 9) ⟨4, by decide⟩ (thetaF9 ⟨4, by decide⟩))
                       (pairIdx (n := 9) ⟨5, by decide⟩ (thetaF9 ⟨5, by decide⟩)))
             (pairIdx (n := 9) ⟨6, by decide⟩ (thetaF9 ⟨6, by decide⟩)) =
    pairIdx (n := 9) ⟨3, by decide⟩ ⟨0, by decide⟩ := by decide

theorem f9_gen3 :
    dpF9.add (dpF9.add (pairIdx (n := 9) ⟨3, by decide⟩ (thetaF9 ⟨3, by decide⟩))
                       (pairIdx (n := 9) ⟨4, by decide⟩ (thetaF9 ⟨4, by decide⟩)))
             (pairIdx (n := 9) ⟨5, by decide⟩ (thetaF9 ⟨5, by decide⟩)) =
    pairIdx (n := 9) ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

theorem f9_gen4 :
    dpF9.add (dpF9.add (pairIdx (n := 9) ⟨2, by decide⟩ (thetaF9 ⟨2, by decide⟩))
                       (pairIdx (n := 9) ⟨5, by decide⟩ (thetaF9 ⟨5, by decide⟩)))
             (pairIdx (n := 9) ⟨8, by decide⟩ (thetaF9 ⟨8, by decide⟩)) =
    pairIdx (n := 9) ⟨0, by decide⟩ ⟨3, by decide⟩ := by decide

theorem f9_decomp : ∀ p : Fin (9 * 9),
    dpF9.add
      (dpF9.add (repeatAdd dpF9 (pairIdx (n := 9) ⟨1, by decide⟩ ⟨0, by decide⟩) ((p.val / 9) % 3))
                (repeatAdd dpF9 (pairIdx (n := 9) ⟨3, by decide⟩ ⟨0, by decide⟩) ((p.val / 9) / 3)))
      (dpF9.add (repeatAdd dpF9 (pairIdx (n := 9) ⟨0, by decide⟩ ⟨1, by decide⟩) ((p.val % 9) % 3))
                (repeatAdd dpF9 (pairIdx (n := 9) ⟨0, by decide⟩ ⟨3, by decide⟩) ((p.val % 9) / 3))) = p := by
  decide

/-- **KERNEL-CHECKED SAT WITNESS (`𝔽_9 = ℤ_3 × ℤ_3`):**
    `(thetaF9, etaF9)` literally satisfies ALL Construction 3.2 axioms on `ℤ_3 × ℤ_3`! -/
theorem c32_sat_z3xz3 : IsConstruction32Pair Z3xZ3 (by decide) thetaF9 etaF9 := by
  refine ⟨by decide, ⟨by decide, by decide⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩, ?_⟩
  intro H ⟨hH0, ⟨p_out, hp_out⟩, hHadd, _⟩
  apply Classical.byContradiction
  intro hnot
  have hG : ∀ x : Fin 9, H (pairIdx x (thetaF9 x)) = true := fun x =>
    Classical.byContradiction fun hne => hnot ⟨x, by cases h : H (pairIdx x (thetaF9 x)) <;> simp_all⟩
  have hmul : ∀ (g : Fin (9 * 9)), H g = true → ∀ (c : Nat), H (repeatAdd dpF9 g c) = true := by
    intro g hg c
    induction c with
    | zero => exact hH0
    | succ k ih => exact hHadd _ _ ih hg
  have he1 : H (pairIdx (n := 9) ⟨1, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← f9_gen1]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hG _)
  have he2 : H (pairIdx (n := 9) ⟨3, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← f9_gen2]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hG _)
  have he3 : H (pairIdx (n := 9) ⟨0, by decide⟩ ⟨1, by decide⟩) = true := by
    rw [← f9_gen3]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hG _)
  have he4 : H (pairIdx (n := 9) ⟨0, by decide⟩ ⟨3, by decide⟩) = true := by
    rw [← f9_gen4]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hG _)
  have htrue : H p_out = true := by
    rw [← f9_decomp p_out]
    exact hHadd _ _ (hHadd _ _ (hmul _ he1 _) (hmul _ he2 _)) (hHadd _ _ (hmul _ he3 _) (hmul _ he4 _))
  rw [htrue] at hp_out; exact absurd hp_out (by decide)

def thetaZ11 : Fin 11 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩  | ⟨1, _⟩ => ⟨2, by decide⟩  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨6, by decide⟩  | ⟨4, _⟩ => ⟨8, by decide⟩  | ⟨5, _⟩ => ⟨10, by decide⟩
  | ⟨6, _⟩ => ⟨3, by decide⟩  | ⟨7, _⟩ => ⟨9, by decide⟩  | ⟨8, _⟩ => ⟨4, by decide⟩
  | ⟨9, _⟩ => ⟨7, by decide⟩  | ⟨10, _⟩ => ⟨5, by decide⟩

def etaZ11 : Fin 11 → Fin 11 := fun x => ⟨(7 * x.val) % 11, Nat.mod_lt _ (by decide)⟩

def dpZ11 : FinGroup (11 * 11) := DirectProd (ZModG 11 (by decide)) (by decide)

theorem z11_gen30 :
    dpZ11.add (dpZ11.add (pairIdx (n := 11) ⟨2, by decide⟩ (thetaZ11 ⟨2, by decide⟩))
                         (pairIdx (n := 11) ⟨2, by decide⟩ (thetaZ11 ⟨2, by decide⟩)))
              (dpZ11.neg (pairIdx (n := 11) ⟨1, by decide⟩ (thetaZ11 ⟨1, by decide⟩))) =
    pairIdx (n := 11) ⟨3, by decide⟩ ⟨0, by decide⟩ := by decide

theorem z11_gen03 :
    dpZ11.add (dpZ11.add (pairIdx (n := 11) ⟨1, by decide⟩ (thetaZ11 ⟨1, by decide⟩))
                         (pairIdx (n := 11) ⟨1, by decide⟩ (thetaZ11 ⟨1, by decide⟩)))
              (dpZ11.neg (pairIdx (n := 11) ⟨2, by decide⟩ (thetaZ11 ⟨2, by decide⟩))) =
    pairIdx (n := 11) ⟨0, by decide⟩ ⟨3, by decide⟩ := by decide

theorem z11_gen10 :
    repeatAdd dpZ11 (pairIdx (n := 11) ⟨3, by decide⟩ ⟨0, by decide⟩) 4 =
    pairIdx (n := 11) ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide

theorem z11_gen01 :
    repeatAdd dpZ11 (pairIdx (n := 11) ⟨0, by decide⟩ ⟨3, by decide⟩) 4 =
    pairIdx (n := 11) ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

theorem z11_decomp : ∀ p : Fin (11 * 11),
    dpZ11.add (repeatAdd dpZ11 (pairIdx (n := 11) ⟨1, by decide⟩ ⟨0, by decide⟩) (p.val / 11))
              (repeatAdd dpZ11 (pairIdx (n := 11) ⟨0, by decide⟩ ⟨1, by decide⟩) (p.val % 11)) = p := by
  decide

/-- **KERNEL-CHECKED SAT WITNESS (`ℤ_11`):**
    `(thetaZ11, etaZ11)` literally satisfies ALL Construction 3.2 axioms on `ℤ_11`! -/
theorem c32_sat_z11 : IsConstruction32Pair (ZModG 11 (by decide)) (by decide) thetaZ11 etaZ11 := by
  refine ⟨by decide, ⟨by decide, by decide⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩, ?_⟩
  intro H ⟨hH0, ⟨p_out, hp_out⟩, hHadd, hHneg⟩
  apply Classical.byContradiction
  intro hnot
  have hG : ∀ x : Fin 11, H (pairIdx x (thetaZ11 x)) = true := fun x =>
    Classical.byContradiction fun hne => hnot ⟨x, by cases h : H (pairIdx x (thetaZ11 x)) <;> simp_all⟩
  have hmul : ∀ (g : Fin (11 * 11)), H g = true → ∀ (c : Nat), H (repeatAdd dpZ11 g c) = true := by
    intro g hg c
    induction c with
    | zero => exact hH0
    | succ k ih => exact hHadd _ _ ih hg
  have h30 : H (pairIdx (n := 11) ⟨3, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← z11_gen30]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hHneg _ (hG _))
  have h03 : H (pairIdx (n := 11) ⟨0, by decide⟩ ⟨3, by decide⟩) = true := by
    rw [← z11_gen03]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hHneg _ (hG _))
  have he1 : H (pairIdx (n := 11) ⟨1, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← z11_gen10]; exact hmul _ h30 4
  have he2 : H (pairIdx (n := 11) ⟨0, by decide⟩ ⟨1, by decide⟩) = true := by
    rw [← z11_gen01]; exact hmul _ h03 4
  have htrue : H p_out = true := by
    rw [← z11_decomp p_out]
    exact hHadd _ _ (hmul _ he1 _) (hmul _ he2 _)
  rw [htrue] at hp_out; exact absurd hp_out (by decide)

/-! ### Non-Abelian Frontier: Universal FPF-Automorphism Theorem, Order `≤ 12` & `F_21` Obstructions, and `Heis(𝔽_3)` Witness! -/

/-- Two-sided group identities (`a + 0 = a` and `-a + a = 0`) supplementing `FinGroup`. -/
def IsTwoSidedGroup {n : Nat} (G : FinGroup n) : Prop :=
  (∀ a, G.add a G.zero = a) ∧ (∀ a, G.add (G.neg a) a = G.zero)

theorem aut_zero {n : Nat} {G : FinGroup n} (h2 : IsTwoSidedGroup G) {η : Fin n → Fin n}
    (hη : IsGroupAut G η) : η G.zero = G.zero := by
  have h1 : G.add (η G.zero) (η G.zero) = η G.zero := by
    rw [← hη.1, G.zero_add]
  have h2' := congrArg (fun x => G.add x (G.neg (η G.zero))) h1
  rw [G.add_assoc, G.add_neg, h2.1] at h2'
  exact h2'

theorem aut_neg {n : Nat} {G : FinGroup n} (h2 : IsTwoSidedGroup G) {η : Fin n → Fin n}
    (hη : IsGroupAut G η) (a : Fin n) : η (G.neg a) = G.neg (η a) := by
  have h1 : G.add (η a) (η (G.neg a)) = G.zero := by
    rw [← hη.1, G.add_neg, aut_zero h2 hη]
  have h2' := congrArg (fun x => G.add (G.neg (η a)) x) h1
  rw [← G.add_assoc, h2.2, G.zero_add, h2.1] at h2'
  exact h2'

/-- **UNIVERSAL FPF-AUTOMORPHISM CHARACTERIZATION (ABELIAN & NON-ABELIAN):**
    For ANY finite two-sided group `G` and ANY automorphism `η ∈ Aut(G)`,
    `η` is an orthomorphism of `G` if and only if `η` is fixed-point-free (`η(x) = x → x = 0`). -/
theorem aut_isOrthomorphism_iff_fpf {n : Nat} {G : FinGroup n} (h2 : IsTwoSidedGroup G)
    {η : Fin n → Fin n} (hη : IsGroupAut G η) :
    IsOrthomorphism G η ↔ (∀ x : Fin n, η x = x → x = G.zero) := by
  constructor
  · intro hOrtho x hx
    apply hOrtho.2 x G.zero
    rw [hx, G.add_neg, aut_zero h2 hη, G.add_neg]
  · intro hfpf
    refine ⟨hη.2, fun x y hxy => ?_⟩
    have hstep := congrArg (fun z => G.add (G.neg (η y)) z) hxy
    rw [← G.add_assoc, ← G.add_assoc, h2.2, G.zero_add, ← aut_neg h2 hη, ← hη.1] at hstep
    have hstep2 := congrArg (fun z => G.add z x) hstep
    rw [G.add_assoc, h2.2, h2.1] at hstep2
    have h0 : G.add (G.neg y) x = G.zero := hfpf _ hstep2
    have hstep3 := congrArg (fun z => G.add y z) h0
    rw [← G.add_assoc, G.add_neg, G.zero_add, h2.1] at hstep3
    exact hstep3

/-- If `G` has a unique non-identity central element `z0`, EVERY automorphism fixes `z0`,
    so NO Construction 3.2 pair exists on `G`! -/
theorem unique_center_no_c32 {n : Nat} (G : FinGroup n) (hn : 0 < n) (h2 : IsTwoSidedGroup G)
    (z0 : Fin n) (hz0_ne : z0 ≠ G.zero)
    (hz0_cent : ∀ g : Fin n, G.add z0 g = G.add g z0)
    (hz0_uniq : ∀ z : Fin n, z ≠ G.zero → (∀ g : Fin n, G.add z g = G.add g z) → z = z0) :
    ∀ θ η : Fin n → Fin n, ¬ IsConstruction32Pair G hn θ η := by
  intro θ η ⟨_, hη, ⟨_, hη_ortho, _⟩, _⟩
  have hηz_ne : η z0 ≠ G.zero := by
    intro h
    apply hz0_ne
    apply hη.2
    rw [h, aut_zero h2 hη]
  have hηz_cent : ∀ g : Fin n, G.add (η z0) g = G.add g (η z0) := by
    intro g
    rcases fin_inj_surj η hη.2 g with ⟨x, rfl⟩
    rw [← hη.1, hz0_cent x, hη.1]
  have hfix : η z0 = z0 := hz0_uniq (η z0) hηz_ne hηz_cent
  exact hz0_ne ((aut_isOrthomorphism_iff_fpf h2 hη).mp hη_ortho z0 hfix)

/-- Evaluate a word over two generators `(u, v)` (`false => u`, `true => v`). -/
def evalWord2 {n : Nat} (G : FinGroup n) (u v : Fin n) : List Bool → Fin n
  | [] => G.zero
  | false :: rest => G.add u (evalWord2 G u v rest)
  | true :: rest => G.add v (evalWord2 G u v rest)

theorem aut_evalWord2 {n : Nat} {G : FinGroup n} (h2 : IsTwoSidedGroup G) {η : Fin n → Fin n}
    (hη : IsGroupAut G η) (g1 g2 : Fin n) :
    ∀ w : List Bool, η (evalWord2 G g1 g2 w) = evalWord2 G (η g1) (η g2) w
  | [] => aut_zero h2 hη
  | false :: rest => by simp only [evalWord2, hη.1, aut_evalWord2 h2 hη g1 g2 rest]
  | true :: rest => by simp only [evalWord2, hη.1, aut_evalWord2 h2 hη g1 g2 rest]

theorem aut_repeatAdd {n : Nat} {G : FinGroup n} (h2 : IsTwoSidedGroup G) {η : Fin n → Fin n}
    (hη : IsGroupAut G η) (g : Fin n) :
    ∀ k : Nat, η (repeatAdd G g k) = repeatAdd G (η g) k
  | 0 => aut_zero h2 hη
  | k + 1 => by simp only [repeatAdd, hη.1, aut_repeatAdd h2 hη g k]

/-- Decidable check: every pair `(u, v)` satisfying the generator order & presentation relations
    induces a non-identity fixed point via `word`. -/
def checkNoFpf2Gen {n : Nat} (G : FinGroup n) (o1 o2 : Nat)
    (relL relR : List Bool) (word : Fin n → List Bool) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      if !(u == G.zero) && !(v == G.zero) &&
         (repeatAdd G u o1 == G.zero) && (repeatAdd G v o2 == G.zero) &&
         (evalWord2 G u v relL == evalWord2 G u v relR) then
        (List.finRange n).any fun x => !(x == G.zero) && (evalWord2 G u v (word x) == x)
      else
        true

/-- Generic 2-generator obstruction theorem for non-abelian groups with no FPF automorphisms. -/
theorem two_gen_no_c32 {n : Nat} (G : FinGroup n) (hn : 0 < n) (h2 : IsTwoSidedGroup G)
    (g1 g2 : Fin n) (hg1 : g1 ≠ G.zero) (hg2 : g2 ≠ G.zero)
    (o1 o2 : Nat) (ho1 : repeatAdd G g1 o1 = G.zero) (ho2 : repeatAdd G g2 o2 = G.zero)
    (relL relR : List Bool) (hrel : evalWord2 G g1 g2 relL = evalWord2 G g1 g2 relR)
    (word : Fin n → List Bool) (hword : ∀ x : Fin n, evalWord2 G g1 g2 (word x) = x)
    (hchk : checkNoFpf2Gen G o1 o2 relL relR word = true) :
    ∀ θ η : Fin n → Fin n, ¬ IsConstruction32Pair G hn θ η := by
  intro θ η ⟨_, hη, ⟨_, hη_ortho, _⟩, _⟩
  let u := η g1
  let v := η g2
  have hu : u ≠ G.zero := fun h => hg1 (hη.2 g1 G.zero (by dsimp only [u] at h; rw [h, aut_zero h2 hη]))
  have hv : v ≠ G.zero := fun h => hg2 (hη.2 g2 G.zero (by dsimp only [v] at h; rw [h, aut_zero h2 hη]))
  have huo : repeatAdd G u o1 = G.zero := by
    rw [← aut_repeatAdd h2 hη g1 o1, ho1, aut_zero h2 hη]
  have hvo : repeatAdd G v o2 = G.zero := by
    rw [← aut_repeatAdd h2 hη g2 o2, ho2, aut_zero h2 hη]
  have huv_rel : evalWord2 G u v relL = evalWord2 G u v relR := by
    rw [← aut_evalWord2 h2 hη g1 g2 relL, hrel, aut_evalWord2 h2 hη g1 g2 relR]
  have hstep1 := (List.all_eq_true.mp hchk) u (List.mem_finRange u)
  have hstep2 := (List.all_eq_true.mp hstep1) v (List.mem_finRange v)
  have hcond : (!(u == G.zero) && !(v == G.zero) &&
                (repeatAdd G u o1 == G.zero) && (repeatAdd G v o2 == G.zero) &&
                (evalWord2 G u v relL == evalWord2 G u v relR)) = true := by
    have b1 : (u == G.zero) = false := beq_false_of_ne hu
    have b2 : (v == G.zero) = false := beq_false_of_ne hv
    have b3 : (repeatAdd G u o1 == G.zero) = true := beq_iff_eq.mpr huo
    have b4 : (repeatAdd G v o2 == G.zero) = true := beq_iff_eq.mpr hvo
    have b5 : (evalWord2 G u v relL == evalWord2 G u v relR) = true := beq_iff_eq.mpr huv_rel
    simp only [b1, b2, b3, b4, b5, Bool.not_false, Bool.and_true]
  rw [hcond] at hstep2
  simp only [↓reduceIte] at hstep2
  rcases List.any_eq_true.mp hstep2 with ⟨x, _, hxb⟩
  have hne_b : (!(x == G.zero)) = true := (Bool.and_eq_true _ _).mp hxb |>.1
  have hfix_b : (evalWord2 G u v (word x) == x) = true := (Bool.and_eq_true _ _).mp hxb |>.2
  have hx_ne : x ≠ G.zero := by
    intro heq; rw [heq, beq_self_eq_true] at hne_b; exact absurd hne_b (by decide)
  have hfix : η x = x := by
    have hev := beq_iff_eq.mp hfix_b
    rw [← aut_evalWord2 h2 hη g1 g2 (word x), hword x] at hev
    exact hev
  exact hx_ne ((aut_isOrthomorphism_iff_fpf h2 hη).mp hη_ortho x hfix)

/-- Dihedral group `D_m` of order `2m` (`(b, a) ↦ b * m + a`, `s * r = r^{-1} * s`). -/
def DihedralG (m : Nat) (hm : 0 < m) : FinGroup (2 * m) where
  add x y :=
    let b1 := x.val / m; let a1 := x.val % m
    let b2 := y.val / m; let a2 := y.val % m
    let b := if b1 == b2 then 0 else 1
    let a := if b1 == 0 then (a1 + a2) % m else (a1 + (m - a2)) % m
    ⟨b * m + a, by
      have ha : a < m := by dsimp only [a]; split <;> exact Nat.mod_lt _ hm
      by_cases hb : b1 == b2 <;> simp [b, hb] <;> omega⟩
  neg x :=
    let b := x.val / m; let a := x.val % m
    let a' := if b == 0 then (m - a) % m else a
    ⟨b * m + a', by
      have hxlt : x.val < m * 2 := by have := x.isLt; omega
      have hdiv : x.val / m < 2 := Nat.div_lt_of_lt_mul hxlt
      have ha' : a' < m := by
        dsimp only [a']
        split
        · exact Nat.mod_lt _ hm
        · exact Nat.mod_lt _ hm
      dsimp only [b]
      match h : x.val / m with
      | 0 => simp [Nat.zero_mul]; omega
      | 1 => simp [Nat.one_mul]; omega
      | _ + 2 => omega⟩
  zero := ⟨0, by omega⟩
  add_assoc a b c := by
    apply Fin.ext
    have hb1 : a.val / m < 2 := Nat.div_lt_of_lt_mul (by have := a.isLt; omega : a.val < m * 2)
    have hb2 : b.val / m < 2 := Nat.div_lt_of_lt_mul (by have := b.isLt; omega : b.val < m * 2)
    have hb3 : c.val / m < 2 := Nat.div_lt_of_lt_mul (by have := c.isLt; omega : c.val < m * 2)
    have ha1 : a.val % m < m := Nat.mod_lt _ hm
    have ha2 : b.val % m < m := Nat.mod_lt _ hm
    have ha3 : c.val % m < m := Nat.mod_lt _ hm
    have hmod_div : ∀ (q r : Nat), r < m → (q * m + r) / m = q := fun q r hr => by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod_mod : ∀ (q r : Nat), r < m → (q * m + r) % m = r := fun q r hr => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    dsimp only
    rw [hmod_div _ _ (by split <;> exact Nat.mod_lt _ hm),
        hmod_mod _ _ (by split <;> exact Nat.mod_lt _ hm),
        hmod_div _ _ (by split <;> exact Nat.mod_lt _ hm),
        hmod_mod _ _ (by split <;> exact Nat.mod_lt _ hm)]
    have h1 : a.val / m = 0 ∨ a.val / m = 1 := by
      have := Nat.zero_le (a.val / m); omega
    have h2 : b.val / m = 0 ∨ b.val / m = 1 := by
      have := Nat.zero_le (b.val / m); omega
    have h3 : c.val / m = 0 ∨ c.val / m = 1 := by
      have := Nat.zero_le (c.val / m); omega
    have h10 : ((a.val % m + (m - b.val % m)) % m + (m - c.val % m)) % m =
               (a.val % m + (m - (b.val % m + c.val % m) % m)) % m := by
      rw [Nat.mod_add_mod]
      by_cases hbc : b.val % m + c.val % m < m
      · rw [Nat.mod_eq_of_lt hbc]
        have heq : a.val % m + (m - b.val % m) + (m - c.val % m) =
                   (a.val % m + (m - (b.val % m + c.val % m))) + m := by omega
        rw [heq, Nat.add_mod_right]
      · have hmod : (b.val % m + c.val % m) % m = b.val % m + c.val % m - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
    have h11 : ((a.val % m + (m - b.val % m)) % m + c.val % m) % m =
               (a.val % m + (m - (b.val % m + (m - c.val % m)) % m)) % m := by
      rw [Nat.mod_add_mod]
      by_cases hbc : b.val % m < c.val % m
      · rw [Nat.mod_eq_of_lt (by omega : b.val % m + (m - c.val % m) < m)]
        have heq : a.val % m + (m - b.val % m) + c.val % m =
                   (a.val % m + (m - (b.val % m + (m - c.val % m)))) + m := by omega
        rw [heq, Nat.add_mod_right]
      · have hmod : (b.val % m + (m - c.val % m)) % m = b.val % m - c.val % m := by
          rw [Nat.mod_eq_sub_mod (by omega),
              show b.val % m + (m - c.val % m) - m = b.val % m - c.val % m by omega,
              Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
    have h00 : ∀ x y z : Nat, ((x + y) % m + z) % m = (x + (y + z) % m) % m :=
      fun x y z => by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;>
      simp only [e1, e2, e3, beq_self_eq_true, ↓reduceIte,
                 show ((0 : Nat) == 1) = false by decide,
                 show ((1 : Nat) == 0) = false by decide,
                 Bool.false_eq_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
    · rw [h00]
    · rw [h00]
    · rw [h00]
    · rw [h00]
    · rw [h10]
    · rw [h10]
    · rw [h11]
    · rw [h11]
  zero_add a := by
    apply Fin.ext
    have hb : a.val / m < 2 := Nat.div_lt_of_lt_mul (by have := a.isLt; omega : a.val < m * 2)
    have h0div : 0 / m = 0 := Nat.zero_div m
    have h0mod : 0 % m = 0 := Nat.zero_mod m
    dsimp only
    rw [h0div, h0mod]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod]
    have h1 : a.val / m = 0 ∨ a.val / m = 1 := by
      have := Nat.zero_le (a.val / m); omega
    have hdm := Nat.div_add_mod a.val m
    rcases h1 with e | e
    · simp only [e, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      rw [e, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
    · simp only [e, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      rw [e, Nat.mul_one] at hdm; exact hdm
  add_neg a := by
    apply Fin.ext
    have hb : a.val / m < 2 := Nat.div_lt_of_lt_mul (by have := a.isLt; omega : a.val < m * 2)
    have ha : a.val % m < m := Nat.mod_lt _ hm
    have hmod_div : ∀ (q r : Nat), r < m → (q * m + r) / m = q := fun q r hr => by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod_mod : ∀ (q r : Nat), r < m → (q * m + r) % m = r := fun q r hr => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    dsimp only
    have h1 : a.val / m = 0 ∨ a.val / m = 1 := by
      have := Nat.zero_le (a.val / m); omega
    rcases h1 with e | e
    · simp only [e, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have hdiv0 : (m - a.val % m) % m / m = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ hm)
      have hmod0 : (m - a.val % m) % m % m = (m - a.val % m) % m := Nat.mod_mod _ _
      rw [hdiv0, hmod0]
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_mod_mod]
      by_cases hz : a.val % m = 0
      · simp [hz]
      · rw [show a.val % m + (m - a.val % m) = m by omega, Nat.mod_self]
    · simp only [e, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      have h1div : (m + a.val % m) / m = 1 := by
        have := hmod_div 1 (a.val % m) ha; simp only [Nat.one_mul] at this; exact this
      have h1mod : (m + a.val % m) % m = a.val % m := by
        have := hmod_mod 1 (a.val % m) ha; simp only [Nat.one_mul] at this; exact this
      rw [h1div, h1mod]
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      rw [show a.val % m + (m - a.val % m) = m by omega, Nat.mod_self]

/-- The 7 non-abelian groups of order `≤ 12` (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus `F_21`. -/
def S3Group : FinGroup 6 := DihedralG 3 (by decide)
def D4Group : FinGroup 8 := DihedralG 4 (by decide)
def D5Group : FinGroup 10 := DihedralG 5 (by decide)
def D6Group : FinGroup 12 := DihedralG 6 (by decide)

def q8Mul : Fin 8 → Fin 8 → Fin 8
  | ⟨0, _⟩, y => y
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩, ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩, ⟨5, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩, ⟨6, _⟩ => ⟨7, by decide⟩ | ⟨1, _⟩, ⟨7, _⟩ => ⟨6, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩, ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨6, by decide⟩ | ⟨2, _⟩, ⟨5, _⟩ => ⟨7, by decide⟩ | ⟨2, _⟩, ⟨6, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩, ⟨7, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩, ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨7, by decide⟩ | ⟨3, _⟩, ⟨5, _⟩ => ⟨6, by decide⟩ | ⟨3, _⟩, ⟨6, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩, ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩, ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩, ⟨2, _⟩ => ⟨7, by decide⟩ | ⟨4, _⟩, ⟨3, _⟩ => ⟨6, by decide⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩, ⟨5, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩, ⟨6, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩, ⟨7, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩, ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩, ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨5, _⟩, ⟨2, _⟩ => ⟨6, by decide⟩ | ⟨5, _⟩, ⟨3, _⟩ => ⟨7, by decide⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩, ⟨5, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩, ⟨6, _⟩ => ⟨3, by decide⟩ | ⟨5, _⟩, ⟨7, _⟩ => ⟨2, by decide⟩
  | ⟨6, _⟩, ⟨0, _⟩ => ⟨6, by decide⟩ | ⟨6, _⟩, ⟨1, _⟩ => ⟨7, by decide⟩ | ⟨6, _⟩, ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨6, _⟩, ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩, ⟨4, _⟩ => ⟨3, by decide⟩ | ⟨6, _⟩, ⟨5, _⟩ => ⟨2, by decide⟩ | ⟨6, _⟩, ⟨6, _⟩ => ⟨1, by decide⟩ | ⟨6, _⟩, ⟨7, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩, ⟨0, _⟩ => ⟨7, by decide⟩ | ⟨7, _⟩, ⟨1, _⟩ => ⟨6, by decide⟩ | ⟨7, _⟩, ⟨2, _⟩ => ⟨5, by decide⟩ | ⟨7, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨7, _⟩, ⟨4, _⟩ => ⟨2, by decide⟩ | ⟨7, _⟩, ⟨5, _⟩ => ⟨3, by decide⟩ | ⟨7, _⟩, ⟨6, _⟩ => ⟨0, by decide⟩ | ⟨7, _⟩, ⟨7, _⟩ => ⟨1, by decide⟩

def q8Inv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | ⟨6, _⟩ => ⟨7, by decide⟩ | ⟨7, _⟩ => ⟨6, by decide⟩

def Q8Group : FinGroup 8 where
  add := q8Mul
  neg := q8Inv
  zero := ⟨0, by decide⟩
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide

def v4Xor : Nat → Nat → Nat
  | 0, y => y % 4
  | x, 0 => x % 4
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

def a4Rot (c v : Nat) : Nat :=
  if v == 0 then 0 else ((v - 1 + c) % 3) + 1

private theorem a4_v_assoc : ∀ (c1 c2 : Fin 3) (v1 v2 v3 : Fin 4),
    v4Xor (v4Xor v1.val (a4Rot c1.val v2.val)) (a4Rot ((c1.val + c2.val) % 3) v3.val) =
    v4Xor v1.val (a4Rot c1.val (v4Xor v2.val (a4Rot c2.val v3.val))) := by decide

private theorem v4Xor_lt4 (a b : Nat) : v4Xor a b < 4 := by
  match a, b with
  | 0, y => simp only [v4Xor]; exact Nat.mod_lt y (by decide)
  | x + 1, 0 => simp only [v4Xor]; exact Nat.mod_lt (x + 1) (by decide)
  | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => decide
  | _ + 4, _ + 1 => simp only [v4Xor]; decide
  | 1, _ + 4 | 2, _ + 4 | 3, _ + 4 => simp only [v4Xor]; decide

def A4Group : FinGroup 12 where
  add x y :=
    let c1 := x.val / 4; let v1 := x.val % 4
    let c2 := y.val / 4; let v2 := y.val % 4
    ⟨((c1 + c2) % 3) * 4 + v4Xor v1 (a4Rot c1 v2), by
      have h1 : (c1 + c2) % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : v4Xor v1 (a4Rot c1 v2) < 4 := v4Xor_lt4 _ _
      omega⟩
  neg x :=
    let c := x.val / 4; let v := x.val % 4
    let ci := (3 - c) % 3
    ⟨ci * 4 + a4Rot ci v % 4, by omega⟩
  zero := ⟨0, by decide⟩
  add_assoc a b c := by
    apply Fin.ext
    have hc1 : a.val / 4 < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hc2 : b.val / 4 < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hv1 : a.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hv2 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hv3 : c.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd4 : ∀ q r, r < 4 → (q * 4 + r) / 4 = q := fun q r hr => by omega
    have hm4 : ∀ q r, r < 4 → (q * 4 + r) % 4 = r := fun q r hr => by omega
    dsimp only
    rw [hd4 _ _ (v4Xor_lt4 _ _), hm4 _ _ (v4Xor_lt4 _ _),
        hd4 _ _ (v4Xor_lt4 _ _), hm4 _ _ (v4Xor_lt4 _ _)]
    have hC : ((a.val / 4 + b.val / 4) % 3 + c.val / 4) % 3 =
              (a.val / 4 + (b.val / 4 + c.val / 4) % 3) % 3 := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rw [hC, a4_v_assoc ⟨a.val / 4, hc1⟩ ⟨b.val / 4, hc2⟩ ⟨a.val % 4, hv1⟩ ⟨b.val % 4, hv2⟩ ⟨c.val % 4, hv3⟩]
  zero_add := by decide
  add_neg := by decide

def dic3AddVal (x y : Nat) : Nat :=
  let k1 := x / 6; let i1 := x % 6
  let k2 := y / 6; let i2 := y % 6
  if k1 == 0 then k2 * 6 + (i1 + i2) % 6
  else (1 - k2) * 6 + (i1 + 6 - i2 + 3 * k2) % 6

private theorem dic3_assoc_val : ∀ k1 k2 k3 : Fin 2, ∀ i1 i2 i3 : Fin 6,
    dic3AddVal (dic3AddVal (k1.val * 6 + i1.val) (k2.val * 6 + i2.val)) (k3.val * 6 + i3.val) =
    dic3AddVal (k1.val * 6 + i1.val) (dic3AddVal (k2.val * 6 + i2.val) (k3.val * 6 + i3.val)) := by
  intro k1 k2 k3 i1 i2 i3
  have hk1 := k1.isLt; have hk2 := k2.isLt; have hk3 := k3.isLt
  have hi1 := i1.isLt; have hi2 := i2.isLt; have hi3 := i3.isLt
  have hd0 : ∀ i, i < 6 → (0 * 6 + i) / 6 = 0 := by omega
  have hm0 : ∀ i, i < 6 → (0 * 6 + i) % 6 = i := by omega
  have hd1 : ∀ i, i < 6 → (1 * 6 + i) / 6 = 1 := by omega
  have hm1 : ∀ i, i < 6 → (1 * 6 + i) % 6 = i := by omega
  have hdq : ∀ q r, r < 6 → (q * 6 + r) / 6 = q := by omega
  have hmq : ∀ q r, r < 6 → (q * 6 + r) % 6 = r := by omega
  have h1 : k1.val = 0 ∨ k1.val = 1 := by omega
  have h2 : k2.val = 0 ∨ k2.val = 1 := by omega
  have h3 : k3.val = 0 ∨ k3.val = 1 := by omega
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;>
    (simp only [dic3AddVal, e1, e2, e3, hd0 _ hi1, hm0 _ hi1, hd0 _ hi2, hm0 _ hi2, hd0 _ hi3, hm0 _ hi3,
                hd1 _ hi1, hm1 _ hi1, hd1 _ hi2, hm1 _ hi2, hd1 _ hi3, hm1 _ hi3,
                hdq _ _ (Nat.mod_lt _ (by decide)), hmq _ _ (Nat.mod_lt _ (by decide)),
                beq_self_eq_true, show ((1 : Nat) == 0) = false by decide, ↓reduceIte, Bool.false_eq_true]
     omega)

def Dic3Group : FinGroup 12 where
  add x y := ⟨dic3AddVal x.val y.val, by
    dsimp only [dic3AddVal]
    have hk2 : y.val / 6 < 2 := Nat.div_lt_of_lt_mul (by omega)
    split <;> omega⟩
  neg x :=
    let k := x.val / 6; let i := x.val % 6
    if k == 0 then ⟨(6 - i) % 6, by omega⟩
    else ⟨6 + (i + 3) % 6, by omega⟩
  zero := ⟨0, by decide⟩
  add_assoc a b c := by
    apply Fin.ext
    have hk1 : a.val / 6 < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hk2 : b.val / 6 < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hk3 : c.val / 6 < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hi1 : a.val % 6 < 6 := Nat.mod_lt _ (by decide)
    have hi2 : b.val % 6 < 6 := Nat.mod_lt _ (by decide)
    have hi3 : c.val % 6 < 6 := Nat.mod_lt _ (by decide)
    have hda : a.val / 6 * 6 + a.val % 6 = a.val := by omega
    have hdb : b.val / 6 * 6 + b.val % 6 = b.val := by omega
    have hdc : c.val / 6 * 6 + c.val % 6 = c.val := by omega
    have h := dic3_assoc_val ⟨a.val / 6, hk1⟩ ⟨b.val / 6, hk2⟩ ⟨c.val / 6, hk3⟩
                             ⟨a.val % 6, hi1⟩ ⟨b.val % 6, hi2⟩ ⟨c.val % 6, hi3⟩
    rw [hda, hdb, hdc] at h
    exact h
  zero_add := by decide
  add_neg := by decide

def f21Pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 4

def F21Group : FinGroup 21 where
  add x y :=
    let c1 := x.val / 7; let a1 := x.val % 7
    let c2 := y.val / 7; let a2 := y.val % 7
    ⟨((c1 + c2) % 3) * 7 + (a1 + f21Pow2 c1 * a2) % 7, by omega⟩
  neg x :=
    let c := x.val / 7; let a := x.val % 7
    let ci := (3 - c) % 3
    ⟨ci * 7 + (28 - f21Pow2 ci * a) % 7, by omega⟩
  zero := ⟨0, by decide⟩
  add_assoc a b c := by
    apply Fin.ext
    have hc1 : a.val / 7 < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hc2 : b.val / 7 < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hc3 : c.val / 7 < 3 := Nat.div_lt_of_lt_mul (by omega)
    have ha1 : a.val % 7 < 7 := Nat.mod_lt _ (by decide)
    have ha2 : b.val % 7 < 7 := Nat.mod_lt _ (by decide)
    have ha3 : c.val % 7 < 7 := Nat.mod_lt _ (by decide)
    have hdiv7 : ∀ q r, r < 7 → (q * 7 + r) / 7 = q := fun q r hr => by omega
    have hmod7 : ∀ q r, r < 7 → (q * 7 + r) % 7 = r := fun q r hr => by omega
    dsimp only
    rw [hdiv7 _ _ (Nat.mod_lt _ (by decide)), hmod7 _ _ (Nat.mod_lt _ (by decide)),
        hdiv7 _ _ (Nat.mod_lt _ (by decide)), hmod7 _ _ (Nat.mod_lt _ (by decide))]
    have h1 : a.val / 7 = 0 ∨ a.val / 7 = 1 ∨ a.val / 7 = 2 := by omega
    have h2 : b.val / 7 = 0 ∨ b.val / 7 = 1 ∨ b.val / 7 = 2 := by omega
    have h3 : c.val / 7 = 0 ∨ c.val / 7 = 1 ∨ c.val / 7 = 2 := by omega
    rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 <;> rcases h3 with e3 | e3 | e3 <;>
      (simp only [e1, e2, e3, f21Pow2]; omega)
  zero_add := by decide
  add_neg := by decide

def s3Word : Fin 6 → List Bool
  | ⟨0, _⟩ => [] | ⟨1, _⟩ => [false] | ⟨2, _⟩ => [false, false]
  | ⟨3, _⟩ => [true] | ⟨4, _⟩ => [false, true] | ⟨5, _⟩ => [true, false]

def d5Word : Fin 10 → List Bool
  | ⟨0, _⟩ => [] | ⟨1, _⟩ => [false] | ⟨2, _⟩ => [false, false] | ⟨3, _⟩ => [false, false, false]
  | ⟨4, _⟩ => [true, false, true] | ⟨5, _⟩ => [true] | ⟨6, _⟩ => [false, true]
  | ⟨7, _⟩ => [false, false, true] | ⟨8, _⟩ => [true, false, false] | ⟨9, _⟩ => [true, false]

def a4Word : Fin 12 → List Bool
  | ⟨0, _⟩ => [] | ⟨1, _⟩ => [false] | ⟨2, _⟩ => [true, false, true, true] | ⟨3, _⟩ => [true, true, false, true]
  | ⟨4, _⟩ => [true] | ⟨5, _⟩ => [false, true] | ⟨6, _⟩ => [true, false] | ⟨7, _⟩ => [false, true, false]
  | ⟨8, _⟩ => [true, true] | ⟨9, _⟩ => [false, true, true] | ⟨10, _⟩ => [true, false, true] | ⟨11, _⟩ => [true, true, false]

theorem c32_unsat_s3 : ∀ θ η : Fin 6 → Fin 6, ¬ IsConstruction32Pair S3Group (by decide) θ η :=
  two_gen_no_c32 S3Group (by decide) ⟨by decide, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) 3 2 (by decide) (by decide)
    [true, false] [false, false, true] (by decide) s3Word (by decide) (by decide)

theorem c32_unsat_d4 : ∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair D4Group (by decide) θ η :=
  unique_center_no_c32 D4Group (by decide) ⟨by decide, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide)

theorem c32_unsat_q8 : ∀ θ η : Fin 8 → Fin 8, ¬ IsConstruction32Pair Q8Group (by decide) θ η :=
  unique_center_no_c32 Q8Group (by decide) ⟨by decide, by decide⟩ ⟨1, by decide⟩
    (by decide) (by decide) (by decide)

theorem c32_unsat_d5 : ∀ θ η : Fin 10 → Fin 10, ¬ IsConstruction32Pair D5Group (by decide) θ η :=
  two_gen_no_c32 D5Group (by decide) ⟨by decide, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩
    (by decide) (by decide) 5 2 (by decide) (by decide)
    [true, false] [false, false, false, false, true] (by decide) d5Word (by decide) (by decide)

theorem c32_unsat_a4 : ∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair A4Group (by decide) θ η :=
  two_gen_no_c32 A4Group (by decide) ⟨by decide, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩
    (by decide) (by decide) 2 3 (by decide) (by decide)
    [] [] rfl a4Word (by decide) (by decide)

theorem c32_unsat_d6 : ∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair D6Group (by decide) θ η :=
  unique_center_no_c32 D6Group (by decide) ⟨by decide, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)

theorem c32_unsat_dic3 : ∀ θ η : Fin 12 → Fin 12, ¬ IsConstruction32Pair Dic3Group (by decide) θ η :=
  unique_center_no_c32 Dic3Group (by decide) ⟨by decide, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)

private theorem f21_ord7_lt7 : ∀ x : Fin 21, repeatAdd F21Group x 7 = F21Group.zero → x.val < 7 := by decide
private theorem f21_ord3_ge7 : ∀ x : Fin 21, x ≠ F21Group.zero → repeatAdd F21Group x 3 = F21Group.zero → 7 ≤ x.val := by decide
private theorem f21_g1_ord7 : repeatAdd F21Group ⟨1, by decide⟩ 7 = F21Group.zero := by decide
private theorem f21_g2_ord3 : repeatAdd F21Group ⟨7, by decide⟩ 3 = F21Group.zero := by decide
private theorem f21_conj_rel :
    F21Group.add ⟨7, by decide⟩ ⟨1, by decide⟩ =
    F21Group.add (F21Group.add ⟨1, by decide⟩ ⟨1, by decide⟩) ⟨7, by decide⟩ := by decide
private theorem f21_elt_coset : ∀ x : Fin 7,
    F21Group.add (repeatAdd F21Group ⟨1, by decide⟩ x.val) ⟨7, by decide⟩ = ⟨7 + x.val, by omega⟩ := by decide

/-- Pure algebraic FPF obstruction on `F_21 = ℤ_7 ⋊ ℤ_3`: for every valid image pair `(u, v)`
    with `u ∈ Z_7 \ {0}`, `v` of order 3, and `v * u = u^2 * v`, either `u = 1` (fixing `g1`)
    or some coset element `g1^x * g2 = 7 + x` is fixed! (Only 84 pairs!) -/
private theorem f21_fpf_forced : ∀ (u : Fin 7) (v : Fin 21),
    u.val ≠ 0 → 7 ≤ v.val →
    F21Group.add v ⟨u.val, by omega⟩ =
      F21Group.add (F21Group.add ⟨u.val, by omega⟩ ⟨u.val, by omega⟩) v →
    u.val = 1 ∨ ∃ x : Fin 7,
      F21Group.add (repeatAdd F21Group ⟨u.val, by omega⟩ x.val) v = ⟨7 + x.val, by omega⟩ := by decide

theorem c32_unsat_f21 : ∀ θ η : Fin 21 → Fin 21, ¬ IsConstruction32Pair F21Group (by decide) θ η := by
  intro θ η ⟨_, hη, ⟨_, hη_ortho, _⟩, _⟩
  have h2 : IsTwoSidedGroup F21Group := ⟨by decide, by decide⟩
  have hfpf := (aut_isOrthomorphism_iff_fpf h2 hη).mp hη_ortho
  have hu_ne : η ⟨1, by decide⟩ ≠ F21Group.zero := fun h =>
    (by decide : (⟨1, by decide⟩ : Fin 21) ≠ F21Group.zero) (hη.2 _ _ (by rw [h, aut_zero h2 hη]))
  have hv_ne : η ⟨7, by decide⟩ ≠ F21Group.zero := fun h =>
    (by decide : (⟨7, by decide⟩ : Fin 21) ≠ F21Group.zero) (hη.2 _ _ (by rw [h, aut_zero h2 hη]))
  have hu_lt7 : (η ⟨1, by decide⟩).val < 7 :=
    f21_ord7_lt7 _ (by rw [← aut_repeatAdd h2 hη, f21_g1_ord7, aut_zero h2 hη])
  have hv_ge7 : 7 ≤ (η ⟨7, by decide⟩).val :=
    f21_ord3_ge7 _ hv_ne (by rw [← aut_repeatAdd h2 hη, f21_g2_ord3, aut_zero h2 hη])
  have hu_val_ne : (η ⟨1, by decide⟩).val ≠ 0 := fun h => hu_ne (Fin.ext h)
  have hrel : F21Group.add (η ⟨7, by decide⟩) ⟨(η ⟨1, by decide⟩).val, by omega⟩ =
              F21Group.add (F21Group.add ⟨(η ⟨1, by decide⟩).val, by omega⟩ ⟨(η ⟨1, by decide⟩).val, by omega⟩)
                           (η ⟨7, by decide⟩) := by
    have hfin : (⟨(η ⟨1, by decide⟩).val, by omega⟩ : Fin 21) = η ⟨1, by decide⟩ := Fin.ext rfl
    rw [hfin, ← hη.1, ← hη.1, ← hη.1, f21_conj_rel]
  rcases f21_fpf_forced ⟨(η ⟨1, by decide⟩).val, hu_lt7⟩ (η ⟨7, by decide⟩) hu_val_ne hv_ge7 hrel with hu1 | ⟨x, hx⟩
  · have hfix : η ⟨1, by decide⟩ = ⟨1, by decide⟩ := Fin.ext hu1
    exact (by decide : (⟨1, by decide⟩ : Fin 21) ≠ F21Group.zero) (hfpf _ hfix)
  · have hfin : (⟨(η ⟨1, by decide⟩).val, by omega⟩ : Fin 21) = η ⟨1, by decide⟩ := Fin.ext rfl
    rw [hfin] at hx
    have hfix : η ⟨7 + x.val, by omega⟩ = ⟨7 + x.val, by omega⟩ := by
      calc η ⟨7 + x.val, by omega⟩
          = η (F21Group.add (repeatAdd F21Group ⟨1, by decide⟩ x.val) ⟨7, by decide⟩) := by
              rw [f21_elt_coset x]
        _ = F21Group.add (repeatAdd F21Group (η ⟨1, by decide⟩) x.val) (η ⟨7, by decide⟩) := by
              rw [hη.1, aut_repeatAdd h2 hη]
        _ = ⟨7 + x.val, by omega⟩ := hx
    have hne0 : (⟨7 + x.val, by omega⟩ : Fin 21) ≠ F21Group.zero := fun h => by
      have hv := congrArg Fin.val h; dsimp only [F21Group] at hv; omega
    exact hne0 (hfpf _ hfix)

private theorem heis3_z_mod : ∀ (x1 x2 y2 y3 : Fin 3),
    (x1.val * y2.val + (x1.val + x2.val) % 3 * y3.val) % 3 =
    (x2.val * y3.val + x1.val * ((y2.val + y3.val) % 3)) % 3 := by decide

private theorem heis3_pack_div9 (x y z : Nat) (_hx : x < 3) (hy : y < 3) (hz : z < 3) :
    (9 * x + 3 * y + z) / 9 = x := by omega
private theorem heis3_pack_div3 (x y z : Nat) (_hx : x < 3) (hy : y < 3) (hz : z < 3) :
    ((9 * x + 3 * y + z) / 3) % 3 = y := by omega
private theorem heis3_pack_mod3 (x y z : Nat) (_hx : x < 3) (_hy : y < 3) (hz : z < 3) :
    (9 * x + 3 * y + z) % 3 = z := by omega

private theorem heis3_mod3_drop_mid (a b c : Nat) : (a + b % 3 + c) % 3 = (a + b + c) % 3 := by omega
private theorem heis3_mod3_drop_two (a b c : Nat) : (a % 3 + b % 3 + c) % 3 = (a + b + c) % 3 := by omega

private theorem heis3_assoc_coords (x1 y1 z1 x2 y2 z2 x3 y3 z3 : Fin 3) :
    let ab := 9 * ((x1.val + x2.val) % 3) + 3 * ((y1.val + y2.val) % 3) + (z1.val + z2.val + x1.val * y2.val) % 3
    let bc := 9 * ((x2.val + x3.val) % 3) + 3 * ((y2.val + y3.val) % 3) + (z2.val + z3.val + x2.val * y3.val) % 3
    9 * ((ab / 9 + x3.val) % 3) + 3 * (((ab / 3) % 3 + y3.val) % 3) + (ab % 3 + z3.val + ab / 9 * y3.val) % 3 =
    9 * ((x1.val + bc / 9) % 3) + 3 * ((y1.val + (bc / 3) % 3) % 3) + (z1.val + bc % 3 + x1.val * ((bc / 3) % 3)) % 3 := by
  dsimp only
  have hlt1 := Nat.mod_lt (x1.val + x2.val) (by decide : 0 < 3)
  have hlt2 := Nat.mod_lt (y1.val + y2.val) (by decide : 0 < 3)
  have hlt3 := Nat.mod_lt (z1.val + z2.val + x1.val * y2.val) (by decide : 0 < 3)
  have hlt4 := Nat.mod_lt (x2.val + x3.val) (by decide : 0 < 3)
  have hlt5 := Nat.mod_lt (y2.val + y3.val) (by decide : 0 < 3)
  have hlt6 := Nat.mod_lt (z2.val + z3.val + x2.val * y3.val) (by decide : 0 < 3)
  rw [heis3_pack_div9 _ _ _ hlt1 hlt2 hlt3, heis3_pack_div3 _ _ _ hlt1 hlt2 hlt3, heis3_pack_mod3 _ _ _ hlt1 hlt2 hlt3,
      heis3_pack_div9 _ _ _ hlt4 hlt5 hlt6, heis3_pack_div3 _ _ _ hlt4 hlt5 hlt6, heis3_pack_mod3 _ _ _ hlt4 hlt5 hlt6]
  have hX : ((x1.val + x2.val) % 3 + x3.val) % 3 = (x1.val + (x2.val + x3.val) % 3) % 3 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hY : ((y1.val + y2.val) % 3 + y3.val) % 3 = (y1.val + (y2.val + y3.val) % 3) % 3 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hZ : ((z1.val + z2.val + x1.val * y2.val) % 3 + z3.val + (x1.val + x2.val) % 3 * y3.val) % 3 =
            (z1.val + (z2.val + z3.val + x2.val * y3.val) % 3 + x1.val * ((y2.val + y3.val) % 3)) % 3 := by
    have hreL : ∀ u v w p q : Nat, (u + v + p) + (w + q) = (u + v + w) + (p + q) := by intro u v w p q; omega
    have hreR : ∀ u v w p q : Nat, (u + (v + w + p)) + q = (u + v + w) + (p + q) := by intro u v w p q; omega
    rw [Nat.add_assoc ((z1.val + z2.val + x1.val * y2.val) % 3), Nat.mod_add_mod, hreL,
        heis3_mod3_drop_mid, hreR, Nat.add_mod, Nat.add_mod (z1.val + z2.val + z3.val),
        heis3_z_mod x1 x2 y2 y3]
  rw [hX, hY, hZ]

/-- The non-abelian Heisenberg group `Heis(𝔽_3)` of order `27` (`(x, y, z) ↦ 9x + 3y + z`). -/
def Heis3Group : FinGroup 27 where
  add a b :=
    let x1 := a.val / 9; let y1 := (a.val / 3) % 3; let z1 := a.val % 3
    let x2 := b.val / 9; let y2 := (b.val / 3) % 3; let z2 := b.val % 3
    ⟨9 * ((x1 + x2) % 3) + 3 * ((y1 + y2) % 3) + (z1 + z2 + x1 * y2) % 3, by omega⟩
  neg a :=
    let x := a.val / 9; let y := (a.val / 3) % 3; let z := a.val % 3
    ⟨9 * ((3 - x) % 3) + 3 * ((3 - y) % 3) + (6 - z + x * y) % 3, by omega⟩
  zero := ⟨0, by decide⟩
  add_assoc a b c := by
    apply Fin.ext
    exact heis3_assoc_coords
      ⟨a.val / 9, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(a.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨b.val / 9, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(b.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨c.val / 9, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(c.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩
  zero_add := by decide
  add_neg := by decide

theorem heis3_nonabelian :
    ∃ a b : Fin 27, Heis3Group.add a b ≠ Heis3Group.add b a :=
  ⟨⟨9, by decide⟩, ⟨3, by decide⟩, by decide⟩

/-- Fixed-point-free automorphism `η(x, y, z) = (x + y, x, 2z + 2x² + xy) mod 3` of `Heis(𝔽_3)`. -/
def etaHeis3 : Fin 27 → Fin 27 := fun a =>
  let x := a.val / 9; let y := (a.val / 3) % 3; let z := a.val % 3
  ⟨9 * ((x + y) % 3) + 3 * x + (2 * z + 2 * x * x + x * y) % 3, by omega⟩

/-- Exact orthogonal orthomorphism partner `θ` of `etaHeis3` on `Heis(𝔽_3)` with full-rank graph `|⟨Γ(θ)⟩| = 729`. -/
def thetaHeis3 (x : Fin 27) : Fin 27 :=
  match x.val with
  | 0  => ⟨0, by decide⟩  | 1  => ⟨3, by decide⟩  | 2  => ⟨6, by decide⟩
  | 3  => ⟨2, by decide⟩  | 4  => ⟨5, by decide⟩  | 5  => ⟨8, by decide⟩
  | 6  => ⟨1, by decide⟩  | 7  => ⟨18, by decide⟩ | 8  => ⟨15, by decide⟩
  | 9  => ⟨19, by decide⟩ | 10 => ⟨25, by decide⟩ | 11 => ⟨22, by decide⟩
  | 12 => ⟨7, by decide⟩  | 13 => ⟨26, by decide⟩ | 14 => ⟨20, by decide⟩
  | 15 => ⟨21, by decide⟩ | 16 => ⟨24, by decide⟩ | 17 => ⟨14, by decide⟩
  | 18 => ⟨4, by decide⟩  | 19 => ⟨10, by decide⟩ | 20 => ⟨17, by decide⟩
  | 21 => ⟨23, by decide⟩ | 22 => ⟨13, by decide⟩ | 23 => ⟨11, by decide⟩
  | 24 => ⟨12, by decide⟩ | 25 => ⟨16, by decide⟩ | 26 => ⟨9, by decide⟩
  | _  => ⟨0, by decide⟩

def dpHeis3 : FinGroup (27 * 27) := DirectProd Heis3Group (by decide)

theorem heis3_gen_e1_0 :
    dpHeis3.add (dpHeis3.add (pairIdx (n := 27) ⟨1, by decide⟩ (thetaHeis3 ⟨1, by decide⟩))
                             (pairIdx (n := 27) ⟨24, by decide⟩ (thetaHeis3 ⟨24, by decide⟩)))
                (pairIdx (n := 27) ⟨21, by decide⟩ (thetaHeis3 ⟨21, by decide⟩)) =
    pairIdx (n := 27) ⟨9, by decide⟩ ⟨0, by decide⟩ := by decide

theorem heis3_gen_e2_0 :
    dpHeis3.add (pairIdx (n := 27) ⟨9, by decide⟩ (thetaHeis3 ⟨9, by decide⟩))
                (pairIdx (n := 27) ⟨23, by decide⟩ (thetaHeis3 ⟨23, by decide⟩)) =
    pairIdx (n := 27) ⟨3, by decide⟩ ⟨0, by decide⟩ := by decide

theorem heis3_gen_e3_0 :
    dpHeis3.add (dpHeis3.add (pairIdx (n := 27) ⟨1, by decide⟩ (thetaHeis3 ⟨1, by decide⟩))
                             (pairIdx (n := 27) ⟨21, by decide⟩ (thetaHeis3 ⟨21, by decide⟩)))
                (pairIdx (n := 27) ⟨17, by decide⟩ (thetaHeis3 ⟨17, by decide⟩)) =
    pairIdx (n := 27) ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide

theorem heis3_gen_0_e1 :
    dpHeis3.add (pairIdx (n := 27) ⟨8, by decide⟩ (thetaHeis3 ⟨8, by decide⟩))
                (pairIdx (n := 27) ⟨4, by decide⟩ (thetaHeis3 ⟨4, by decide⟩)) =
    pairIdx (n := 27) ⟨0, by decide⟩ ⟨9, by decide⟩ := by decide

theorem heis3_gen_0_e2 :
    dpHeis3.add (pairIdx (n := 27) ⟨19, by decide⟩ (thetaHeis3 ⟨19, by decide⟩))
                (pairIdx (n := 27) ⟨11, by decide⟩ (thetaHeis3 ⟨11, by decide⟩)) =
    pairIdx (n := 27) ⟨0, by decide⟩ ⟨3, by decide⟩ := by decide

theorem heis3_gen_0_e3 :
    dpHeis3.add (pairIdx (n := 27) ⟨13, by decide⟩ (thetaHeis3 ⟨13, by decide⟩))
                (pairIdx (n := 27) ⟨24, by decide⟩ (thetaHeis3 ⟨24, by decide⟩)) =
    pairIdx (n := 27) ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

theorem heis3_factor_decomp : ∀ a : Fin 27,
    Heis3Group.add
      (Heis3Group.add (repeatAdd Heis3Group ⟨3, by decide⟩ ((a.val / 3) % 3))
                      (repeatAdd Heis3Group ⟨9, by decide⟩ (a.val / 9)))
      (repeatAdd Heis3Group ⟨1, by decide⟩ (a.val % 3)) = a := by decide

theorem repeatAdd_pairIdx_left (g : Fin 27) : ∀ k : Nat,
    repeatAdd dpHeis3 (pairIdx (n := 27) g ⟨0, by decide⟩) k =
    pairIdx (n := 27) (repeatAdd Heis3Group g k) ⟨0, by decide⟩
  | 0 => rfl
  | k + 1 => by
      rw [repeatAdd, repeatAdd_pairIdx_left g k]
      change pairIdx (Heis3Group.add (fstIdx (pairIdx (repeatAdd Heis3Group g k) ⟨0, by decide⟩))
                                     (fstIdx (pairIdx g ⟨0, by decide⟩)))
                     (Heis3Group.add (sndIdx (by decide) (pairIdx (repeatAdd Heis3Group g k) ⟨0, by decide⟩))
                                     (sndIdx (by decide) (pairIdx g ⟨0, by decide⟩))) =
             pairIdx (Heis3Group.add (repeatAdd Heis3Group g k) g) ⟨0, by decide⟩
      rw [fst_pairIdx (by decide : 0 < 27), fst_pairIdx (by decide : 0 < 27),
          snd_pairIdx (by decide : 0 < 27), snd_pairIdx (by decide : 0 < 27)]
      rfl

theorem repeatAdd_pairIdx_right (g : Fin 27) : ∀ k : Nat,
    repeatAdd dpHeis3 (pairIdx (n := 27) ⟨0, by decide⟩ g) k =
    pairIdx (n := 27) ⟨0, by decide⟩ (repeatAdd Heis3Group g k)
  | 0 => rfl
  | k + 1 => by
      rw [repeatAdd, repeatAdd_pairIdx_right g k]
      change pairIdx (Heis3Group.add (fstIdx (pairIdx ⟨0, by decide⟩ (repeatAdd Heis3Group g k)))
                                     (fstIdx (pairIdx ⟨0, by decide⟩ g)))
                     (Heis3Group.add (sndIdx (by decide) (pairIdx ⟨0, by decide⟩ (repeatAdd Heis3Group g k)))
                                     (sndIdx (by decide) (pairIdx ⟨0, by decide⟩ g))) =
             pairIdx ⟨0, by decide⟩ (Heis3Group.add (repeatAdd Heis3Group g k) g)
      rw [fst_pairIdx (by decide : 0 < 27), fst_pairIdx (by decide : 0 < 27),
          snd_pairIdx (by decide : 0 < 27), snd_pairIdx (by decide : 0 < 27)]
      rfl

theorem heis3_add_zero : ∀ a : Fin 27, Heis3Group.add a ⟨0, by decide⟩ = a := by decide

theorem dpHeis3_add_pairIdx (a1 b1 a2 b2 : Fin 27) :
    dpHeis3.add (pairIdx a1 b1) (pairIdx a2 b2) =
    pairIdx (Heis3Group.add a1 a2) (Heis3Group.add b1 b2) := by
  dsimp only [dpHeis3, DirectProd]
  rw [fst_pairIdx (by decide : 0 < 27), fst_pairIdx (by decide : 0 < 27),
      snd_pairIdx (by decide : 0 < 27), snd_pairIdx (by decide : 0 < 27)]

theorem heis3_dp_decomp (p : Fin (27 * 27)) :
    let a := fstIdx p
    let b := sndIdx (by decide) p
    dpHeis3.add
      (dpHeis3.add
        (dpHeis3.add (repeatAdd dpHeis3 (pairIdx (n := 27) ⟨3, by decide⟩ ⟨0, by decide⟩) ((a.val / 3) % 3))
                     (repeatAdd dpHeis3 (pairIdx (n := 27) ⟨9, by decide⟩ ⟨0, by decide⟩) (a.val / 9)))
        (repeatAdd dpHeis3 (pairIdx (n := 27) ⟨1, by decide⟩ ⟨0, by decide⟩) (a.val % 3)))
      (dpHeis3.add
        (dpHeis3.add (repeatAdd dpHeis3 (pairIdx (n := 27) ⟨0, by decide⟩ ⟨3, by decide⟩) ((b.val / 3) % 3))
                     (repeatAdd dpHeis3 (pairIdx (n := 27) ⟨0, by decide⟩ ⟨9, by decide⟩) (b.val / 9)))
        (repeatAdd dpHeis3 (pairIdx (n := 27) ⟨0, by decide⟩ ⟨1, by decide⟩) (b.val % 3))) = p := by
  dsimp only
  rw [repeatAdd_pairIdx_left, repeatAdd_pairIdx_left, repeatAdd_pairIdx_left,
      repeatAdd_pairIdx_right, repeatAdd_pairIdx_right, repeatAdd_pairIdx_right,
      dpHeis3_add_pairIdx, dpHeis3_add_pairIdx, dpHeis3_add_pairIdx, dpHeis3_add_pairIdx, dpHeis3_add_pairIdx,
      heis3_factor_decomp, heis3_factor_decomp]
  simp only [heis3_add_zero, show Heis3Group.add ⟨0, by decide⟩ (sndIdx (by decide) p) = sndIdx (by decide) p from Heis3Group.zero_add _,
             pairIdx_fst_snd (by decide : 0 < 27)]

private theorem inj_of_left_inv {n : Nat} {f g : Fin n → Fin n}
    (h : ∀ x : Fin n, g (f x) = x) : ∀ x y : Fin n, f x = f y → x = y :=
  fun x y hxy => by rw [← h x, ← h y, hxy]

private def invThetaHeis3 (x : Fin 27) : Fin 27 :=
  match x.val with
  | 0 => ⟨0, by decide⟩   | 1 => ⟨6, by decide⟩   | 2 => ⟨3, by decide⟩   | 3 => ⟨1, by decide⟩
  | 4 => ⟨18, by decide⟩  | 5 => ⟨4, by decide⟩   | 6 => ⟨2, by decide⟩   | 7 => ⟨12, by decide⟩
  | 8 => ⟨5, by decide⟩   | 9 => ⟨26, by decide⟩  | 10 => ⟨19, by decide⟩ | 11 => ⟨23, by decide⟩
  | 12 => ⟨24, by decide⟩ | 13 => ⟨22, by decide⟩ | 14 => ⟨17, by decide⟩ | 15 => ⟨8, by decide⟩
  | 16 => ⟨25, by decide⟩ | 17 => ⟨20, by decide⟩ | 18 => ⟨7, by decide⟩  | 19 => ⟨9, by decide⟩
  | 20 => ⟨14, by decide⟩ | 21 => ⟨15, by decide⟩ | 22 => ⟨11, by decide⟩ | 23 => ⟨21, by decide⟩
  | 24 => ⟨16, by decide⟩ | 25 => ⟨10, by decide⟩ | 26 => ⟨13, by decide⟩ | _ => ⟨0, by decide⟩

private def invEtaHeis3 (x : Fin 27) : Fin 27 :=
  match x.val with
  | 0 => ⟨0, by decide⟩   | 1 => ⟨2, by decide⟩   | 2 => ⟨1, by decide⟩   | 3 => ⟨16, by decide⟩
  | 4 => ⟨15, by decide⟩  | 5 => ⟨17, by decide⟩  | 6 => ⟨22, by decide⟩  | 7 => ⟨21, by decide⟩
  | 8 => ⟨23, by decide⟩  | 9 => ⟨3, by decide⟩   | 10 => ⟨5, by decide⟩  | 11 => ⟨4, by decide⟩
  | 12 => ⟨11, by decide⟩ | 13 => ⟨10, by decide⟩ | 14 => ⟨9, by decide⟩  | 15 => ⟨24, by decide⟩
  | 16 => ⟨26, by decide⟩ | 17 => ⟨25, by decide⟩ | 18 => ⟨6, by decide⟩  | 19 => ⟨8, by decide⟩
  | 20 => ⟨7, by decide⟩  | 21 => ⟨12, by decide⟩ | 22 => ⟨14, by decide⟩ | 23 => ⟨13, by decide⟩
  | 24 => ⟨20, by decide⟩ | 25 => ⟨19, by decide⟩ | 26 => ⟨18, by decide⟩ | _ => ⟨0, by decide⟩

private def invThSubIdHeis3 (x : Fin 27) : Fin 27 :=
  match x.val with
  | 0 => ⟨0, by decide⟩   | 1 => ⟨4, by decide⟩   | 2 => ⟨21, by decide⟩  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩   | 5 => ⟨1, by decide⟩   | 6 => ⟨17, by decide⟩  | 7 => ⟨2, by decide⟩
  | 8 => ⟨3, by decide⟩   | 9 => ⟨16, by decide⟩  | 10 => ⟨9, by decide⟩  | 11 => ⟨8, by decide⟩
  | 12 => ⟨13, by decide⟩ | 13 => ⟨18, by decide⟩ | 14 => ⟨11, by decide⟩ | 15 => ⟨10, by decide⟩
  | 16 => ⟨15, by decide⟩ | 17 => ⟨14, by decide⟩ | 18 => ⟨19, by decide⟩ | 19 => ⟨22, by decide⟩
  | 20 => ⟨25, by decide⟩ | 21 => ⟨26, by decide⟩ | 22 => ⟨7, by decide⟩  | 23 => ⟨12, by decide⟩
  | 24 => ⟨20, by decide⟩ | 25 => ⟨23, by decide⟩ | 26 => ⟨24, by decide⟩ | _ => ⟨0, by decide⟩

private def invThSubEtHeis3 (x : Fin 27) : Fin 27 :=
  match x.val with
  | 0 => ⟨0, by decide⟩   | 1 => ⟨7, by decide⟩   | 2 => ⟨25, by decide⟩  | 3 => ⟨13, by decide⟩
  | 4 => ⟨1, by decide⟩   | 5 => ⟨26, by decide⟩  | 6 => ⟨24, by decide⟩  | 7 => ⟨14, by decide⟩
  | 8 => ⟨2, by decide⟩   | 9 => ⟨11, by decide⟩  | 10 => ⟨6, by decide⟩  | 11 => ⟨17, by decide⟩
  | 12 => ⟨12, by decide⟩ | 13 => ⟨23, by decide⟩ | 14 => ⟨10, by decide⟩ | 15 => ⟨18, by decide⟩
  | 16 => ⟨9, by decide⟩  | 17 => ⟨22, by decide⟩ | 18 => ⟨15, by decide⟩ | 19 => ⟨20, by decide⟩
  | 20 => ⟨3, by decide⟩  | 21 => ⟨4, by decide⟩  | 22 => ⟨16, by decide⟩ | 23 => ⟨19, by decide⟩
  | 24 => ⟨21, by decide⟩ | 25 => ⟨5, by decide⟩  | 26 => ⟨8, by decide⟩  | _ => ⟨0, by decide⟩

private theorem etaHeis3_hom_z : ∀ (x1 y1 x2 y2 : Fin 3),
    (2 * (x1.val * y2.val) + 2 * ((x1.val + x2.val) % 3) * ((x1.val + x2.val) % 3) +
     (x1.val + x2.val) % 3 * ((y1.val + y2.val) % 3)) % 3 =
    ((2 * x1.val * x1.val + x1.val * y1.val) + (2 * x2.val * x2.val + x2.val * y2.val) +
     (x1.val + y1.val) % 3 * x2.val) % 3 := by decide

private theorem etaHeis3_hom_coords (x1 y1 z1 x2 y2 z2 : Fin 3) :
    let ab := 9 * ((x1.val + x2.val) % 3) + 3 * ((y1.val + y2.val) % 3) + (z1.val + z2.val + x1.val * y2.val) % 3
    let ea := 9 * ((x1.val + y1.val) % 3) + 3 * x1.val + (2 * z1.val + 2 * x1.val * x1.val + x1.val * y1.val) % 3
    let eb := 9 * ((x2.val + y2.val) % 3) + 3 * x2.val + (2 * z2.val + 2 * x2.val * x2.val + x2.val * y2.val) % 3
    9 * ((ab / 9 + (ab / 3) % 3) % 3) + 3 * (ab / 9) + (2 * (ab % 3) + 2 * (ab / 9) * (ab / 9) + ab / 9 * ((ab / 3) % 3)) % 3 =
    9 * ((ea / 9 + eb / 9) % 3) + 3 * (((ea / 3) % 3 + (eb / 3) % 3) % 3) + (ea % 3 + eb % 3 + ea / 9 * ((eb / 3) % 3)) % 3 := by
  dsimp only
  have h1 := Nat.mod_lt (x1.val + x2.val) (by decide : 0 < 3)
  have h2 := Nat.mod_lt (y1.val + y2.val) (by decide : 0 < 3)
  have h3 := Nat.mod_lt (z1.val + z2.val + x1.val * y2.val) (by decide : 0 < 3)
  have h4 := Nat.mod_lt (x1.val + y1.val) (by decide : 0 < 3)
  have h5 := Nat.mod_lt (2 * z1.val + 2 * x1.val * x1.val + x1.val * y1.val) (by decide : 0 < 3)
  have h6 := Nat.mod_lt (x2.val + y2.val) (by decide : 0 < 3)
  have h7 := Nat.mod_lt (2 * z2.val + 2 * x2.val * x2.val + x2.val * y2.val) (by decide : 0 < 3)
  rw [heis3_pack_div9 _ _ _ h1 h2 h3, heis3_pack_div3 _ _ _ h1 h2 h3, heis3_pack_mod3 _ _ _ h1 h2 h3,
      heis3_pack_div9 _ _ _ h4 x1.isLt h5, heis3_pack_div3 _ _ _ h4 x1.isLt h5, heis3_pack_mod3 _ _ _ h4 x1.isLt h5,
      heis3_pack_div9 _ _ _ h6 x2.isLt h7, heis3_pack_div3 _ _ _ h6 x2.isLt h7, heis3_pack_mod3 _ _ _ h6 x2.isLt h7]
  have hX : ((x1.val + x2.val) % 3 + (y1.val + y2.val) % 3) % 3 =
            ((x1.val + y1.val) % 3 + (x2.val + y2.val) % 3) % 3 := by
    have h4p : ∀ p q r s : Nat, (p + q) + (r + s) = (p + r) + (q + s) := by intro p q r s; omega
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, h4p]
  have hZ : (2 * ((z1.val + z2.val + x1.val * y2.val) % 3) +
             2 * ((x1.val + x2.val) % 3) * ((x1.val + x2.val) % 3) +
             (x1.val + x2.val) % 3 * ((y1.val + y2.val) % 3)) % 3 =
            ((2 * z1.val + 2 * x1.val * x1.val + x1.val * y1.val) % 3 +
             (2 * z2.val + 2 * x2.val * x2.val + x2.val * y2.val) % 3 +
             (x1.val + y1.val) % 3 * x2.val) % 3 := by
    have hreL : ∀ u v p q r : Nat, 2 * (u + v + p) + (q + r) = (2 * u + 2 * v) + (2 * p + q + r) := by
      intro u v p q r; omega
    have hreR : ∀ u v p1 p2 q1 q2 r : Nat,
        (u + p1 + p2) + (v + q1 + q2) + r = (u + v) + ((p1 + p2) + (q1 + q2) + r) := by
      intro u v p1 p2 q1 q2 r; omega
    have hL : (2 * ((z1.val + z2.val + x1.val * y2.val) % 3) +
               2 * ((x1.val + x2.val) % 3) * ((x1.val + x2.val) % 3) +
               (x1.val + x2.val) % 3 * ((y1.val + y2.val) % 3)) % 3 =
              ((2 * z1.val + 2 * z2.val) +
               (2 * (x1.val * y2.val) +
                2 * ((x1.val + x2.val) % 3) * ((x1.val + x2.val) % 3) +
                (x1.val + x2.val) % 3 * ((y1.val + y2.val) % 3))) % 3 := by
      rw [Nat.add_assoc (2 * ((z1.val + z2.val + x1.val * y2.val) % 3)),
          Nat.add_mod (2 * _), Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hreL]
    have hR : ((2 * z1.val + 2 * x1.val * x1.val + x1.val * y1.val) % 3 +
               (2 * z2.val + 2 * x2.val * x2.val + x2.val * y2.val) % 3 +
               (x1.val + y1.val) % 3 * x2.val) % 3 =
              ((2 * z1.val + 2 * z2.val) +
               ((2 * x1.val * x1.val + x1.val * y1.val) +
                (2 * x2.val * x2.val + x2.val * y2.val) +
                (x1.val + y1.val) % 3 * x2.val)) % 3 := by
      rw [heis3_mod3_drop_two, hreR]
    rw [hL, hR, Nat.add_mod, Nat.add_mod (2 * z1.val + 2 * z2.val), etaHeis3_hom_z x1 y1 x2 y2]
  rw [hX, hZ]

private theorem etaHeis3_hom : ∀ a b : Fin 27,
    etaHeis3 (Heis3Group.add a b) = Heis3Group.add (etaHeis3 a) (etaHeis3 b) := by
  intro a b
  apply Fin.ext
  exact etaHeis3_hom_coords
    ⟨a.val / 9, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(a.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
    ⟨b.val / 9, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(b.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩

/-- **FIRST-EVER NON-ABELIAN `MCOQLS` CONSTRUCTION 3.2 WITNESS (`Heis(𝔽_3)`, ORDER `27`):**
    `(thetaHeis3, etaHeis3)` literally satisfies ALL Construction 3.2 axioms on the
    non-abelian Heisenberg group `Heis(𝔽_3)`! -/
theorem c32_sat_heis3 : IsConstruction32Pair Heis3Group (by decide) thetaHeis3 etaHeis3 := by
  have h2 : IsTwoSidedGroup Heis3Group := ⟨heis3_add_zero, by decide⟩
  have hAut : IsGroupAut Heis3Group etaHeis3 :=
    ⟨etaHeis3_hom, inj_of_left_inv (g := invEtaHeis3) (by decide)⟩
  have hEtaOrtho : IsOrthomorphism Heis3Group etaHeis3 :=
    (aut_isOrthomorphism_iff_fpf h2 hAut).mpr (by decide)
  have hThOrtho : IsOrthomorphism Heis3Group thetaHeis3 :=
    ⟨inj_of_left_inv (g := invThetaHeis3) (by decide),
     inj_of_left_inv (g := invThSubIdHeis3) (by decide)⟩
  have hOrth : ∀ x y : Fin 27,
      Heis3Group.add (thetaHeis3 x) (Heis3Group.neg (etaHeis3 x)) =
      Heis3Group.add (thetaHeis3 y) (Heis3Group.neg (etaHeis3 y)) → x = y :=
    inj_of_left_inv (g := invThSubEtHeis3) (by decide)
  refine ⟨by decide, hAut, ⟨hThOrtho, hEtaOrtho, hOrth⟩, ?_⟩
  intro H ⟨hH0, ⟨p_out, hp_out⟩, hHadd, _⟩
  apply Classical.byContradiction
  intro hnot
  have hG : ∀ x : Fin 27, H (pairIdx x (thetaHeis3 x)) = true := fun x =>
    Classical.byContradiction fun hne => hnot ⟨x, by cases h : H (pairIdx x (thetaHeis3 x)) <;> simp_all⟩
  have hmul : ∀ (g : Fin (27 * 27)), H g = true → ∀ (c : Nat), H (repeatAdd dpHeis3 g c) = true := by
    intro g hg c
    induction c with
    | zero => exact hH0
    | succ k ih => exact hHadd _ _ ih hg
  have he10 : H (pairIdx (n := 27) ⟨9, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← heis3_gen_e1_0]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hG _)
  have he20 : H (pairIdx (n := 27) ⟨3, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← heis3_gen_e2_0]; exact hHadd _ _ (hG _) (hG _)
  have he30 : H (pairIdx (n := 27) ⟨1, by decide⟩ ⟨0, by decide⟩) = true := by
    rw [← heis3_gen_e3_0]; exact hHadd _ _ (hHadd _ _ (hG _) (hG _)) (hG _)
  have h0e1 : H (pairIdx (n := 27) ⟨0, by decide⟩ ⟨9, by decide⟩) = true := by
    rw [← heis3_gen_0_e1]; exact hHadd _ _ (hG _) (hG _)
  have h0e2 : H (pairIdx (n := 27) ⟨0, by decide⟩ ⟨3, by decide⟩) = true := by
    rw [← heis3_gen_0_e2]; exact hHadd _ _ (hG _) (hG _)
  have h0e3 : H (pairIdx (n := 27) ⟨0, by decide⟩ ⟨1, by decide⟩) = true := by
    rw [← heis3_gen_0_e3]; exact hHadd _ _ (hG _) (hG _)
  have htrue : H p_out = true := by
    rw [← heis3_dp_decomp p_out]
    exact hHadd _ _
      (hHadd _ _ (hHadd _ _ (hmul _ he20 _) (hmul _ he10 _)) (hmul _ he30 _))
      (hHadd _ _ (hHadd _ _ (hmul _ h0e2 _) (hmul _ h0e1 _)) (hmul _ h0e3 _))
  rw [htrue] at hp_out; exact absurd hp_out (by decide)

end

end QLDF.MCOQLS
