<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AGENTS.md — Canonical Agent Instructions (Build Standard v1.2.0)

This is the single canonical source of instructions for AI agents and automated tooling
operating in **Quantum Latin Design Frontier (`quantum-latin-design-frontier`)**.
(`CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, and `llms.txt` point here.)

## Project Overview

Machine-verified resolution of three linked 2026 open frontiers in Quantum Combinatorial Design Theory:
1. **Chain Link 1 (`arXiv:2607.19969v2`, Table 6):** Closure of all 101 remaining open QLS cardinality cases (`v = 7, 9, 11, 23`), establishing `Spec(QLS(v)) = [v, v²] \ {v + 1}` for all `v ≥ 6`.
2. **Chain Link 2 (`arXiv:2609.24653v1`):** Breaking the `n ≡ 2 (mod 4)` barrier for `MCISQLS(n)` via a rational 1-parameter `ℤ_7`-cyclic `MCISQLS(7)` family (`3a²+b²+c²=1, (a-b)c=a(a+b)`, `t ∉ {0, 1, -1}` over `ℚ`, `g_tt = 4/(2t² - t + 1)²`, `L = 4π/√7`), complex `MCISQLS(8)` in `(1/6)ℤ[i,√5,√6]` (9-qubit `S = 3` bits), Golden-Ratio `MCISQLS(9)` in `(1/6)ℤ[√5]`, flat pure-rational `±1/3` primitive prime `MCISQLS(11)` over `ℚ`, and universal parity-free multiplicative closure.
3. **Chain Link 3 (`arXiv:2609.29070v1`):** Exact `MCOQLS` Construction 3.2 obstructions (`ℤ_{2k}` infinite theorem, Lean/DRAT UNSAT across all abelian groups of order `≤ 8`, and Lean 6-kernel UNSAT across all 7 non-abelian groups of order `≤ 12` plus `F_21`), optimal abelian witnesses on `𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11`, and an explicit machine-checked non-abelian witness on `Heis(𝔽_3)` (`|G| = 27`, `|⟨Γ(θ)⟩| = 729`; priority relative to prior non-abelian orthomorphism literature is unknown).

## Hard Rules (Build Standard v1.2.0 R1–R8)

- **R1 (Nothing blocks commits/pushes):** CI is report-only. Never install git hooks, branch protection, or commit/tag signing.
- **R2 (Work straight on `main`):** Do not create PR templates or require PRs.
- **R4 (Omit explicitly forbidden artifacts):** Never add Dependabot/Renovate, PR templates, `.github/copilot-instructions.md`, or `FUNDING.yml`.
- **R6 (Zero fabrication):** Never fabricate benchmarks, citations, DOIs, or axiom outputs. Every claim in `README.md` and `paper/main.tex` must match verbatim verification logs.
- **R7 (10-class hardening taxonomy):** Classify every defect in `docs/HARDENING_LOG.md` into exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.

## Verification Commands

- **Lean 4.35.0 6-Kernel Proof Suite:** `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh Solution && lake comparator --config comparator.json --paranoid`
- **Safe Rust + Independent DRAT Checker:** `cd native/rust && cargo test --release && cargo run --release`
- **Zig 128-bit Oracle:** `cd native/zig && zig build test && zig build run`
- **Eshkol v1.3.6-evolve AD:** `eshkol-run -r eshkol/mcisqls7_manifold.esk`
- **Python SymPy / 100-digit mpmath / pytest:** `.venv/Scripts/python -m qldf.oracle && .venv/Scripts/pytest`
- **Citation & README Axiom Audits:** `.venv/Scripts/python scripts/check_citations.py && .venv/Scripts/python scripts/check_readme_axioms.py`
- **AMS-LaTeX PDF (zero overfull hboxes):** `cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates`

## Epistemic Integrity Boundaries

Always maintain the strict 4-tier epistemic separation in `CLAIMS.md` and `LIMITATIONS.md`:
1. Lean 4.35.0 6-kernel theorems (axioms strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero Mathlib).
2. CaDiCaL 1.9.5 + Safe Rust independent DRAT UNSAT proofs.
3. Exact symbolic (`SymPy`/`Fraction`), 100-digit `mpmath`, Eshkol AD, Moonlab 9-qubit, QGTL, QRNG, NASM/C11/C++20/Zig differential checks.
4. Remaining open problems (primitive prime `MCISQLS(p)` for `p ≥ 13`, Lean `NonVacuity` tower for `D_5(20)`, non-abelian `MCOQLS` groups of intermediate orders `14 ≤ |G| ≤ 26`).
