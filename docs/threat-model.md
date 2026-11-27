<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Threat Model & Epistemic Integrity Analysis

## Assets Protected

1. **Mathematical Soundness:** No false theorem, vacuous hypothesis bundle, hidden axiom,
   or unverified `sorry` masquerades as a machine-checked result.
2. **Statement Fidelity:** Formal Lean definitions (`IsQLS`, `HasCardinality`, `IsMCISQLS`,
   `IsPuncturedArray`, `IsConstruction32Pair`) match the published 2026 literature verbatim.
3. **Certificate Integrity:** CaDiCaL DRAT UNSAT proofs genuinely refute the exact CNF encoding
   of `IsConstruction32Pair`, checked by an independent `#![forbid(unsafe_code)]` Rust verifier.
4. **Artifact & Priority Provenance:** Frozen PDF, arXiv tarball, Lean files, and evidence logs
   are tamper-evident via `MANIFEST.sha256`, DigiCert RFC 3161 TSA, OpenTimestamps, and Software Heritage.

## Threat Scenarios & Mitigations

| Threat | Failure Mode | Concrete Mitigation in This Repo |
| --- | --- | --- |
| T1: Lean kernel bug or `native_decide` trust leak | Single-kernel bug or unverified compiler evaluation accepts unsound term | Zero `native_decide` (`VerifyAxioms.lean` forbids `Lean.ofReduceBool`); 6 independent kernels (`lean`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) + negative tamper test |
| T2: Vacuous universal `StarField` hypotheses | Theorem quantified over `{K} [StarField K]` with unsatisfiable algebraic equations | `lean/NonVacuity.lean` constructs explicit algebraic `StarField` instances (`ℚ`, `ℚ(i)`, `ℚ(√(-3))`, `ℚ(√(-7))`, `ℚ(√(-23))`, `ℚ(√5)`, `ℚ(√5, √6, i)`) inhabiting every headline hypothesis |
| T3: Weakened or distorted formal definitions | Formal `IsQLS` or `IsMCISQLS` drops orthogonality, symmetry, or distinctness | `lean/AdversarialTests.lean` proves `¬ HasCardinality Q 3` for `QLS(2)`, kills single-sign mutant of `M7`, and `docs/STATEMENT_FIDELITY.md` audits every definition line-by-line |
| T4: Floating-point cancellation or silent C/ASM UB | Rounding hides nonzero inner product or integer overflow wraps silently | Exact integer / quadratic-ring arithmetic (`i64`/`i128`/Python unbounded `int`/`Fraction`), dual-ABI NASM checked against C11, C++20, Zig 128-bit, Safe Rust, and SymPy; 100-digit `mpmath` for transcendental checks |
| T5: Bogus DRAT proof or SAT solver bug | Solver outputs empty clause without valid RUP/RAT chain | Independent Safe Rust (`#![forbid(unsafe_code)]`) RUP/RAT DRAT verifier with negative unit test rejecting bogus empty clauses |
| T6: README / paper drift from kernel evidence | Claims diverge from actual Lean axiom output or live citations | `scripts/check_readme_axioms.py` enforces verbatim `#print axioms` match; `scripts/check_citations.py` checks HTTP-200 + Crossref retractions live |
| T7: Build / supply-chain tampering | Unpinned toolchain or altered release PDF | Pinned `lean/lean-toolchain` (`v4.35.0`), committed `lean/lake-manifest.json`, `MANIFEST.sha256`, DigiCert RFC 3161 `.tsr`, OpenTimestamps `.ots`, SLSA provenance in CI |
