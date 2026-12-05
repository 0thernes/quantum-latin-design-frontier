<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Statement Fidelity Audit (`docs/STATEMENT_FIDELITY.md`)

Every headline theorem in `lean/Challenge.lean` and `lean/Solution.lean` is audited
line-by-line against its literal mathematical definition in the 2026 quantum combinatorial
design literature (`arXiv:2607.19969v2`, `arXiv:2608.12607v1`, `arXiv:2609.24653v1`,
`arXiv:2609.29070v1`).

## 1. Core Definitions Audit

| Mathematical Concept | Literature Source | Lean 4.35.0 Symbol (`lean/QLDF/`) | Fidelity Verdict |
| --- | --- | --- | --- |
| Quantum Latin Square `QLS(v)` | Musto–Vicary (2016); `arXiv:2607.19969v2` Def. 2.1 | `QLDF.QuantumLatin.IsQLS` | **Exact literal match**: every row `Q i` and every column `fun i => Q i j` is an orthonormal basis (`IsONB`: `⟨u_r, u_s⟩ = δ_{rs}`). |
| Projective Ray Equivalence `|u⟩ ~ |v⟩` | `arXiv:2607.19969v2` Sec. 2 | `QLDF.QuantumLatin.RayEq` + `rayEq_unit_phase` | **Exact literal match**: `∃ c ≠ 0, u = c • v`; proved equivalent to unit-modulus phase `star c * c = 1` for unit vectors (`rayEq_unit_phase`). |
| Cardinality `card(Q) = c` | `arXiv:2607.19969v2` Def. 2.2 | `QLDF.QuantumLatin.HasCardinality` | **Exact literal match**: existence of `c` pairwise ray-distinct representatives covering and hit by the `v²` entries of `Q`. |
| Maximal-Cardinality Idempotent Symmetric QLS `MCISQLS(n)` | `arXiv:2609.24653v1` Def. 2.1 | `QLDF.QuantumLatin.IsMCISQLS` | **Exact literal match**: `IsQLS Q`, symmetry `Q i j ~ Q j i`, idempotence `Q i i ~ |i⟩`, and maximal cardinality `n(n+1)/2`. |
| Punctured Orthonormal Array `D_k` | `arXiv:2607.19969v2` (punctured QLS bridges) | `QLDF.QuantumLatin.IsPuncturedArray` | **Exact literal match**: `(k+1) × (k+1)` array in `K^k` with diagonal punctured so every off-diagonal row and column of `k` entries is orthonormal. |
| Construction 3.2 Pair `(θ, η)` for `MCOQLS(n)` | `arXiv:2609.29070v1` Constr. 3.2 | `QLDF.MCOQLS.IsConstruction32Pair` | **Exact literal match**: `θ(0) = 0`, `η ∈ Aut(G)`, orthogonal orthomorphisms `(θ, η)` (`θ`, `θ - id`, `η`, `η - id`, `θ - η` bijective), and full-rank graph `Γ(θ)` not contained in any proper subgroup of `G × G`. |

## 2. Headline Theorems Audit (All 17 Palomar 6-Kernel Targets)

| # | Palomar Symbol (`Challenge.lean` / `Solution.lean`) | Scope & Field Specialization | Non-Vacuity Witness |
| --- | --- | --- | --- |
| 1 | `theorem_qls23_card_528` | Universal over `StarField K` with `s23, a` (`6a²+11a+6=0`) | `NonVacuity.nonvacuity_qls23_card_528` over `ℚ(√(-23))` |
| 2 | `theorem_qls7_card_41` | Universal over `StarField K` with `s7, a` (`2a²+3a+2=0`) | `NonVacuity.nonvacuity_qls7_card_41` over `ℚ(√(-7))` |
| 3 | `theorem_qls7_card_45` | Universal over `StarField K` with `s7, w` (`w²-w+1=0`) | `NonVacuity.nonvacuity_qls7_card_45` over `ℚ(√(-3))` |
| 4 | `theorem_d5_card_11` | `IsPuncturedArray (d5_11 z a b) ∧ IsQLS (diagExt ...)` over `StarField K` (cardinality `11` verified in paper/oracles) | `NonVacuity.nonvacuity_d5_card_11` over `Q5baI = ℚ(√5, b, a, i)` + SymPy/80-digit mpmath |
| 5 | `theorem_d5_card_20` | `IsPuncturedArray (cyclicSchurPunctured ...)` over `StarField K` with `I, ζ_5, h, hd` (cardinality `20` & `ℂ` inhabitation in paper/mpmath) | `ℂ` specialization + 80-digit mpmath (`err < 10⁻⁵⁰`) |
| 6 | `theorem_qls7_real_o4_and_comp34` | `IsONB (realO4_V ...)` and `IsQLS (comp34QLS7 ...)` over `StarField K` (specific cardinalities `{37,38,39,40,42}` in paper/oracles) | `ℝ ⊂ ℂ` & `ℚ(i) ⊂ ℂ` |
| 7 | `theorem_bridge_isQLS` | `IsQLS (bridgeQLS A B C D)` for ALL `k ≥ 1` (`bridgeQLS_card_additive` proved separately in `QLDF/QuantumLatin.lean`) | Instantiated via `QLS(4), QLS(3), D_4` (`nonvacuity_qls4_c16`) |
| 8 | `theorem_spectrum_all_101` | Pure finite `Nat`/list arithmetic covering lemma (`19+13+68+1=101`; base squares cited from `2607.19969v2` & `2608.12607v1`) | Pure `Nat` arithmetic (zero hypotheses) |
| 9 | `theorem_mcisqls_7_family` | Infinite real curve `3a²+b²+c²=1, (a-b)c=a(a+b)` | `nonvacuity_mcisqls_7_ratK` over `ℚ = RatK` |
| 10 | `theorem_mcisqls_7_ratK` | Concrete zero-hypothesis `MCISQLS(7)` over `ℚ = RatK` | Zero hypotheses (self-inhabiting!) |
| 11 | `theorem_mcisqls_7_genus0_curve` | Exact genus-0 rational curve `(t(t-1), t-1, t(t+1))/(2t²-t+1)` over ANY `StarField K` | Instantiated at every `t ∈ ℚ \ {0, ±1}` (tested across 120 Hypothesis cases + `t = 2..23`) |
| 12 | `theorem_mcisqls_8_complex` | First-ever `MCISQLS(n)` for `n ≡ 0 (mod 4)` (`n = 8`) | `NonVacuity.nonvacuity_mcisqls_8_complex` over `ℚ(√5, √6, i)` |
| 13 | `theorem_mcisqls_9_golden` | Golden-Ratio `MCISQLS(9)` (`n ≡ 1 (mod 4)`) on `ℤ_3 × ℤ_3` | `NonVacuity.nonvacuity_mcisqls_9_golden` over `ℚ(√5)` |
| 14 | `theorem_mcisqls_11_flat` | Flat pure-rational `±1/3` primitive prime `MCISQLS(11)` (`n ≡ 3 (mod 4)`, `card = 66`) over `ℚ = RatK` | Zero hypotheses (self-inhabiting over `RatK`!) |
| 15 | `theorem_mcisqls_multiplicative_closure` | Universal parity-free closure `MCISQLS(n) × MCISQLS(m) × MCQLS(m) → MCISQLS(n·m)` | Instantiated by any pair from `{7, 8, 9, 11, 4k+2}` |
| 16 | `theorem_mcoqls_obstructions_and_witnesses` | Infinite `ℤ_{2k}` UNSAT + `ℤ_3, ℤ_2×ℤ_2, ℤ_5` UNSAT + `𝔽_9, ℤ_11` SAT | Pure finite group theory (zero hypotheses) |
| 17 | `theorem_mcoqls_nonabelian_frontier` | Universal FPF-automorphism theorem + UNSAT on all 7 non-abelian groups of order `≤ 12` (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) & `F_21` + SAT on `Heis(𝔽_3)` (`|G|=27`, `|⟨Γ⟩|=729`) | Pure finite group theory (zero hypotheses) |

## 3. Explicit Scope Boundary Notes

- `theorem_spectrum_all_101` proves the exact arithmetic combination of bridge bands and
  direct constructions (`19 + 13 + 68 + 1 = 101`) while `theorem_bridge_isQLS`, `bridgeQLS_card_additive`,
  `theorem_qls23_card_528`, `theorem_qls7_card_41`, `theorem_qls7_card_45`, `theorem_d5_card_11`,
  `theorem_d5_card_20`, and `theorem_qls7_real_o4_and_comp34` prove the structural QLS/punctured-array
  constructions; `D_5(11)` now carries an explicit constructive Lean `StarField` tower
  (`NonVacuity.nonvacuity_d5_card_11`), while a concrete algebraic tower inside `NonVacuity.lean` for
  `D_5(20)` remains tracked in `LIMITATIONS.md` (currently verified to 80 digits in `mpmath`).
- `MCOQLS` abelian obstructions for `ℤ_7`, `ℤ_2 × ℤ_4`, and `ℤ_2³` are certified by CaDiCaL 1.9.5 +
  our independent Safe Rust (`#![forbid(unsafe_code)]`) DRAT checker rather than inside the Lean
  kernel; all smaller abelian groups (`ℤ_{2k}`, `ℤ_3`, `ℤ_2 × ℤ_2`, `ℤ_5`), BOTH abelian threshold
  SAT witnesses (`𝔽_9`, `ℤ_11`), ALL 7 non-abelian groups of order `≤ 12` + `F_21` (UNSAT), AND
  `Heis(𝔽_3)` (SAT, order `27`) ARE kernel-checked in Lean 4.35.0.
