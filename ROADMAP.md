<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Roadmap

## Completed in v1.0.0

- **Chain Link 1 (`arXiv:2607.19969v2` Table 6):** 101/101 remaining open QLS cardinality cases closed (`v = 7, 9, 11, 23`), establishing `Spec(QLS(v)) = [v, v^2] \ {v + 1}` for all `v >= 6`.
- **Chain Link 2 (`arXiv:2609.24653v1`):** `n ≡ 2 (mod 4)` barrier broken via exact `MCISQLS(7)` genus-0 rational curve (`g_tt = 4/(2t^2 - t + 1)^2`, `L = 4π/√7`), `MCISQLS(8)` in `(1/6)ℤ[i,√5,√6]` (9-qubit `S = 3` bits), `MCISQLS(9)` Golden-Ratio crystal in `(1/6)ℤ[√5]`, and universal parity-free multiplicative closure.
- **Chain Link 3 (`arXiv:2609.29070v1`):** Infinite `ℤ_{2k}` obstruction, Lean + CaDiCaL/Rust DRAT UNSAT horizon across all abelian groups of order `≤ 8`, and optimal exact Construction 3.2 witnesses on `𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11`.
- **Verification Stack:** Lean 4.35.0 6-kernel (`lake comparator --paranoid`) over 15 headline theorems, Eshkol AD, Moonlab 9-qubit, QGTL, QRNG CHSH, NASM ASM + C11, C++20, Zig 128-bit, Safe Rust DRAT checker, SymPy/100-digit mpmath, AMS-LaTeX zero-overfull PDF, and interactive `/blueprint/`.

## Completed in v1.1.0

- **Flat Pure-Rational Primitive Prime `MCISQLS(11)` (`theorem_mcisqls_11_flat`):** Closed `p = 11` with an explicit `±1/3` pure-rational matrix over `ℚ = RatK` (`card = 66`), verified across all 6 Lean 4.35.0 kernels and cross-checked in C11/ASM, Zig, Safe Rust, and Python (`90/90` sign-flip mutants killed).
- **Non-Abelian `MCOQLS` Construction 3.2 Frontier (`theorem_mcoqls_nonabelian_frontier`):** Proved complete obstructions across ALL 7 non-abelian groups of order `≤ 12` (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus `F_21 = ℤ_7 ⋊ ℤ_3`, AND constructed an explicit machine-checked non-abelian witness on `Heis(𝔽_3)` (`|G| = 27`, `|⟨Γ(θ)⟩| = 729`; priority relative to prior non-abelian orthomorphism literature is unknown).
- **Constructive Lean `NonVacuity` for `D_5(11)` (`NonVacuity.nonvacuity_d5_card_11`):** Explicit degree-16 4-step quadratic `StarField` tower `Q5baI = ℚ(√5, b, a, i) = ℚ(ζ_5, 5^{-1/4}, i)` inside Lean 4.35.0.
- **Archival Submission Packets (`submission/`):** Ready-to-upload `zenodo.json`, `orcid_work.bib`, `orcid_work.json`, clean-room verified `palomar_bundle.tar.gz`, and `SUBMISSION_CHECKLIST.md`.

## Future Directions (v1.2+)

1. **Concrete Lean `NonVacuity` Tower & `HasCardinality` Proof for `D_5(20)`:** Extend the `NonVacuity.lean` algebraic tower framework (complete for `D_5(11)`) to inhabit our exact closed-form complex radical witness `h = (1, q_g q_a, i q_a q_b, q_g q_b)` and prove 20 pairwise distinct rays constructively inside Lean (currently proved outside Lean via exact `Fraction` quotient-algebra arithmetic with `|⟨u|v⟩|² ∈ {0, 1/3}` and 100-digit `mpmath`).
2. **Primitive Prime `MCISQLS(p)` Crystals for `p ≥ 13` (`p = 13, 17, 19, ...`):** Generalize the `±1/3` / involution crystal ansatz beyond `{7, 8, 9, 11}` and the multiplicative closure semigroup `⟨7, 8, 9, 11, 4k+2⟩`.
3. **Intermediate Non-Abelian Groups (`14 ≤ |G| ≤ 26`) for `MCOQLS` Construction 3.2:** Classify the exact minimal non-abelian order between `|G| = 12` (all UNSAT) and `Heis(𝔽_3)` at `|G| = 27` (SAT), alongside `F_21` (already proved UNSAT).
4. **LRAT Kernel-Verified Import:** Import the CaDiCaL UNSAT certificates for `ℤ_7, ℤ_2 × ℤ_4, ℤ_2^3` directly into Lean via a verified RUP/LRAT kernel checker.
