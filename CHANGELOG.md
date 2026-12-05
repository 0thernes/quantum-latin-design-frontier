<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Changelog

All notable changes to **Quantum Latin Design Frontier** are documented here following
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning.

## [1.1.0] - 2026-11-27

### Added
- **Flat Pure-Rational Primitive Prime `MCISQLS(11)` Crystal (`theorem_mcisqls_11_flat`):** Explicit primitive prime `MCISQLS(11)` crystal over `ℚ` (`RatK`, zero square roots), built from an explicit `11 × 11` matrix-symmetric and `ℤ_11`-involution-symmetric `±1/3` real orthogonal matrix (`card = 66`), verified across all 6 Lean 4.35.0 kernels and cross-checked in C11/ASM, Zig 128-bit, Safe Rust, and Python (`90/90` sign-flip mutants killed).
- **Non-Abelian `MCOQLS` Construction 3.2 Frontier (`theorem_mcoqls_nonabelian_frontier`):** Proved the universal two-sided FPF-automorphism characterization (`aut_isOrthomorphism_iff_fpf`), complete kernel-checked Construction 3.2 obstructions on ALL 7 non-abelian groups of order `≤ 12` (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus the Frobenius group `F_21 = ℤ_7 ⋊ ℤ_3`, AND an explicit machine-checked non-abelian Construction 3.2 witness on the Heisenberg group `Heis(𝔽_3)` of order `27` with polynomial FPF automorphism `η(x,y,z) = (x+y, x, 2z + 2x^2 + xy) mod 3` and full-rank graph `|⟨Γ(θ)⟩| = 729 = 27^2` (priority relative to prior non-abelian orthomorphism literature is unknown).
- **Constructive Lean 4.35.0 `NonVacuity` Witness for `D_5(11)` (`NonVacuity.nonvacuity_d5_card_11`):** Explicit degree-16 4-step quadratic `StarField` tower `Q5baI = ℚ(√5, b, a, i) = ℚ(ζ_5, 5^{-1/4}, i)` eliminating the `D_5(11)` non-vacuity limitation from `v1.0.0`.
- **External Archival & Platform Submission Packets (`submission/`):** Ready-to-upload `zenodo.json`, `orcid_work.bib`, `orcid_work.json`, clean-room verified `palomar_bundle.tar.gz`, and `SUBMISSION_CHECKLIST.md`.

### Changed
- Expanded the 6-kernel Palomar verification suite from 15 → **17 headline theorems** (`28` total audited declarations in `VerifyAxioms.lean`: 17 `Solution.*` + 8 `NonVacuity.*` + 3 `AdversarialTests.*`, `4,677` / `4,680` checked declarations).
- Upgraded `data/witnesses.json` (`schema_version: "1.1.0"`), polyglot native verifiers (C11/ASM `7/7`, Zig `5/5`, Safe Rust `5/5` tests + 9/9 DRAT, pytest `13/13`), AMS-LaTeX manuscript (`11` balanced pages, `0.00 pt` overfull hboxes), and interactive `/blueprint/` dependency graph.

## [1.0.0] - 2026-11-27

### Added
- **Lean 4.35.0 Zero-Mathlib 6-Kernel Proof Suite (`lean/`):** 15 headline theorems verified across all 6 independent kernels (`lean`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`), 7 concrete algebraic-field non-vacuity witnesses (`NonVacuity.lean`), 3 adversarial sharpness/mutation-kill theorems (`AdversarialTests.lean`), and verbatim axiom audit (`VerifyAxioms.lean`).
- **Eshkol v1.3.6-evolve Discovery (`eshkol/mcisqls7_manifold.esk`):** Automated forward-mode AD discovery and verification of the exact genus-0 rational `MCISQLS(7)` curve `(t(t-1), t-1, t(t+1)) / (2t^2 - t + 1)` with exact Fubini-Study metric `g_tt(t) = 4/(2t^2 - t + 1)^2` and projective geodesic arc length `L = 4π/√7`.
- **Multi-Language & Tsotchke Differential Oracles (`native/`):** x86-64 NASM Assembly (`qldf_dot.asm`), C11 (`qldf_verify.c`), Moonlab 9-qubit simulator (`moonlab_verify.c`), QGTL metric verifier (`qgtl_manifold.c`), QRNG CHSH Bell + 10,000-mutant fuzzer (`qrng_search.c`), C++20 (`qldf_verify.cpp`), Zig 128-bit (`native/zig/`), and Safe Rust `#![forbid(unsafe_code)]` oracle + independent RUP/RAT DRAT verifier (`native/rust/`).
- **SAT/DRAT Certificate Suite (`certificates/`):** Exact DIMACS CNF + CaDiCaL 1.9.5 DRAT UNSAT proofs for `MCOQLS` Construction 3.2 across finite abelian groups of order `3..8`, verified by our independent Safe Rust DRAT checker.
- **Independent Python Oracle, Property Tests & Publication Figures (`python/`, `scripts/`, `tests/`):** Exact SymPy/Fraction/100-digit mpmath oracle, pytest + Hypothesis suite, 4 vector PDF figures + social preview PNG, live citation/retraction checker, README axiom-verbatim checker, and DigiCert RFC 3161 + OpenTimestamps stamper.
- **AMS-LaTeX White Paper & Interactive WCAG AA Blueprint (`paper/`, `dist/`, `blueprint/`):** Zero-overfull-hbox frozen PDF, standalone arXiv tarball, interactive dependency graph & QGTL explorer, Build Standard v1.2.0 manifest (`repo.yaml`), and 3-cycle hardening logs (`docs/HARDENING_INDEX.md`, `docs/HARDENING_LOG.md`).
