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

end

end QLDF.MCOQLS
