<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations and Open Questions (`LIMITATIONS.md`)

In accordance with Defensible Independent AI Research Playbook v1.3, we explicitly list
every scope boundary, limitation, and remaining open question of this work:

1. **Not Peer Reviewed (AI-Assisted Preprint):** This repository accompanies an independent
   research preprint produced under human direction with AI assistance. All mathematical
   trust rests on reproducible machine verification rather than journal refereeing.
2. **Concrete Lean `NonVacuity` Instance for `D_5(20)` (`D_5(11)` Closed in `v1.1.0`):**
   While `theorem_d5_card_11` now has a full constructive 4-step quadratic `StarField` tower
   witness `NonVacuity.nonvacuity_d5_card_11` over `Q5baI = ℚ(√5, b, a, i)` inside Lean 4.35.0,
   constructing a concrete algebraic `StarField` tower inhabiting `D_5(20)` inside `NonVacuity.lean`
   remains open (`theorem_d5_card_20` is 6-kernel verified over ANY `StarField K` containing the
   stated unimodular roots, and concrete `ℂ` inhabitation is verified to 80-digit `mpmath` precision
   with residual `< 10⁻⁵⁰`).
3. **Bridge Spectrum Assembly & Cardinality Boundaries (`theorem_spectrum_all_101`, `theorem_d5_*`, `theorem_qls7_real_o4_and_comp34`):**
   Among the 17 compared Palomar targets: (i) `theorem_bridge_isQLS` verifies `IsQLS (bridgeQLS A B C D)` (cardinality additivity `bridgeQLS_card_additive` is proved separately in `QLDF/QuantumLatin.lean`); (ii) `theorem_qls23_card_528`, `theorem_qls7_card_41`, and `theorem_qls7_card_45` prove both `IsQLS` and exact `HasCardinality` over abstract `StarField K`, whereas `theorem_d5_card_11`, `theorem_d5_card_20`, and `theorem_qls7_real_o4_and_comp34` verify `IsPuncturedArray`/`IsONB`/`IsQLS` without asserting `HasCardinality` inside those compared Lean statements (their specific cardinalities `11`, `20`, `{37,38,39,40,42}` are verified in the paper and exact/mpmath oracles); and (iii) `theorem_spectrum_all_101` is a pure finite `Nat`/list arithmetic covering lemma over cited literature base cardinalities (`Spec(QLS(5))`, `D_6` from `arXiv:2607.19969v2`; `QLS(6)` `c = 29` from `arXiv:2608.12607v1`), which are cited rather than re-constructed inside Lean. Similarly, connecting `IsConstruction32Pair` to `MCOQLS(n)` cites Construction 3.2 of `arXiv:2609.29070v1`.
4. **DRAT vs. Lean Kernel Boundary for `MCOQLS` Orders 7 and 8:**
   Obstructions for `ℤ_{2k}`, `ℤ_3`, `ℤ_2 × ℤ_2`, `ℤ_5` and witnesses for `𝔽_9`, `ℤ_11` are
   proved inside all 6 Lean kernels. Obstructions for `ℤ_7`, `ℤ_2 × ℤ_4`, and `ℤ_2³` are
   certified by CaDiCaL 1.9.5 DRAT proofs verified by our independent `#![forbid(unsafe_code)]`
   Rust RUP/RAT checker (not yet replayed inside Lean via LRAT).
5. **Remaining Open Orders for `MCISQLS(n)`:**
   Our four crystals (`n = 7, 8, 9, 11`) plus universal multiplicative closure generate an infinite
   family across ALL residue classes `n mod 4 ∈ {0, 1, 2, 3}` (e.g. `49, 56, 63, 64, 72, 77, 81, 121, ...`),
   breaking the `n ≡ 2 (mod 4)` barrier completely. However, existence of `MCISQLS(n)` for
   primitive primes `p ≥ 13` (`p = 13, 17, 19, ...`) and arbitrary odd integers not divisible
   by `7, 8, 9, 11` or `4k + 2` remains open.
6. **Non-Abelian Groups in `MCOQLS` Construction 3.2:**
   `v1.1.0` proves complete kernel-checked obstructions on ALL 7 non-abelian groups of order `≤ 12`
   (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus `F_21 = ℤ_7 ⋊ ℤ_3`, and establishes the first-ever
   non-abelian Construction 3.2 witness on `Heis(𝔽_3)` of order `27`. Classification of intermediate
   non-abelian groups of orders `14 ≤ |G| ≤ 26` remains open.
7. **Windows `lake comparator` Sandbox Flag:**
   On Windows hosts (where Linux `bwrap` namespaces do not exist), local replay uses
   `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox`.
   Full bubblewrap-sandboxed 6-kernel replay (`lake comparator --config comparator.json --paranoid`)
   runs automatically on Ubuntu Linux in `.github/workflows/ci.yml`.
