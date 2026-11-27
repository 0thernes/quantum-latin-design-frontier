<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Changelog

All notable changes to **Quantum Latin Design Frontier** are documented here following
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning.

## [1.0.0] - 2026-11-27

### Added
- **Lean 4.35.0 Zero-Mathlib 6-Kernel Proof Suite (`lean/`):** 15 headline theorems verified across all 6 independent kernels (`lean`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`), 7 concrete algebraic-field non-vacuity witnesses (`NonVacuity.lean`), 3 adversarial sharpness/mutation-kill theorems (`AdversarialTests.lean`), and verbatim axiom audit (`VerifyAxioms.lean`).
- **Eshkol v1.3.6-evolve Discovery (`eshkol/mcisqls7_manifold.esk`):** Automated forward-mode AD discovery and verification of the exact genus-0 rational `MCISQLS(7)` curve `(t(t-1), t-1, t(t+1)) / (2t^2 - t + 1)` with exact Fubini-Study metric `g_tt(t) = 4/(2t^2 - t + 1)^2` and projective geodesic arc length `L = 4π/√7`.
- **Multi-Language & Tsotchke Differential Oracles (`native/`):** x86-64 NASM Assembly (`qldf_dot.asm`), C11 (`qldf_verify.c`), Moonlab 9-qubit simulator (`moonlab_verify.c`), QGTL metric verifier (`qgtl_manifold.c`), QRNG CHSH Bell + 10,000-mutant fuzzer (`qrng_search.c`), C++20 (`qldf_verify.cpp`), Zig 128-bit (`native/zig/`), and Safe Rust `#![forbid(unsafe_code)]` oracle + independent RUP/RAT DRAT verifier (`native/rust/`).
- **SAT/DRAT Certificate Suite (`certificates/`):** Exact DIMACS CNF + CaDiCaL 1.9.5 DRAT UNSAT proofs for `MCOQLS` Construction 3.2 across finite abelian groups of order `3..8`, verified by our independent Safe Rust DRAT checker.
- **Independent Python Oracle, Property Tests & Publication Figures (`python/`, `scripts/`, `tests/`):** Exact SymPy/Fraction/100-digit mpmath oracle, pytest + Hypothesis suite, 4 vector PDF figures + social preview PNG, live citation/retraction checker, README axiom-verbatim checker, and DigiCert RFC 3161 + OpenTimestamps stamper.
- **AMS-LaTeX White Paper & Interactive WCAG AA Blueprint (`paper/`, `dist/`, `blueprint/`):** Zero-overfull-hbox frozen PDF, standalone arXiv tarball, interactive dependency graph & QGTL explorer, Build Standard v1.2.0 manifest (`repo.yaml`), and 3-cycle hardening logs (`docs/HARDENING_INDEX.md`, `docs/HARDENING_LOG.md`).
