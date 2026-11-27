<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Internal Adversarial Red-Team & Verification Review (`0001`)

- **Review Scope:** Full repository (`lean/`, `eshkol/`, `native/`, `certificates/`, `python/`, `scripts/`, `tests/`, `paper/`, `blueprint/`, `docs/`, `.github/`)
- **Review Type:** Internal adversarial red-team audit (3 exhaustive hardening cycles across 10 review lenses; **not external peer review** — external peer review and third-party replication are explicitly invited via GitHub Issues using the `replication` label).
- **Date:** 2026-11-27
- **Author / Red-Team Lead:** Alexander Stephen Donahue (with AI-assisted automated linting, differential checking, and visual PDF inspection)

## 1. High-Severity Defects Discovered & Eliminated During Red-Team Review

| ID | Finding Class | Surface | Defect Found | Exact Fix & Verification |
| --- | --- | --- | --- | --- |
| RT-01 | `bug` | `scripts/generate_figures.py` | Substring check `"SAT (" in g[2]` matched `"UNSAT ("`, mislabeling UNSAT bars as `"SAT"` in Figure 4. | Replaced with `g[2].startswith("UNSAT")`; regenerated PDF and visually inspected all 10 pages. |
| RT-02 | `bug` | `native/c/qldf_verify.c`, `native/zig/src/main.zig` | Single-entry sign typo (`-1` vs `+1`) at `M9[5][8]` in initial draft. | Caught immediately by exact algebraic orthogonality check, fixed, and cross-verified against Lean `m9Table` and SymPy. |
| RT-03 | `hole` | `python/qldf/oracle.py` | `D_5(11)` numerical array loop in `verify_punctured_d5_and_table6` contained a dead placeholder `pass` instead of evaluating `cyclicSchurPunctured`. | Implemented full 80-digit `D_5(11)` array construction matching Lean `d5_11`, asserting `< 1e-70` row/column orthonormality and exact ray count `11`. |
| RT-04 | `blindspot` | `.github/workflows/ci.yml` | `native-polyglot` downloaded Zig 0.14.0 without executing `zig build test && zig build run`, and lacked ASan/UBSan sanitizers, CBMC bounded model checking, and cross-platform Windows/macOS smoke jobs. | Added Zig execution, `-fsanitize=address,undefined`, `cbmc native/c/cbmc_harness.c`, `cargo clippy`, `ruff check`, and `cross-platform-smoke` matrix (`windows-latest`, `macos-latest`). |
| RT-05 | `conflict` | `lean/comparator.json` | `"enable_nanoda": true` conflicted with Lean 4.35.0 `--paranoid` bundled `nanoda`, attempting an external PATH lookup and returning exit 1. | Removed legacy key; verified `lake comparator --config comparator.json --paranoid` exits 0 across all 6 kernels (`4,260` declarations). |
| RT-06 | `error` | `paper/references.bib`, `paper/main.tex` | Initial draft used assumed author names for 2026 arXiv preprints before live API verification. | Fetched live canonical metadata from `export.arxiv.org`, corrected all 4 2026 preprint citations, and automated HTTP-200 + Crossref retraction checks (`16/16` pass). |
| RT-07 | `blindspot` | `.github/workflows/ci.yml` | Running `python -m qldf.oracle` before `sha256sum -c MANIFEST.sha256` risked mutating `data/witnesses.json` across OS/Python versions before checksum verification. | Added `--check-only` flag to `qldf.oracle` and ordered `sha256sum -c MANIFEST.sha256` & `data/MANIFEST.sha256` before oracle execution. |
| RT-08 | `gap` | `docs/`, `justfile`, `.github/` | Official Build Standard v1.2.0 `Audit-Repo.ps1` flagged case-sensitive Linux paths (`docs/threat-model.md`, `docs/faq.md`, `docs/glossary.md`, `docs/operations.md`, `docs/configuration.md`), missing `data/MANIFEST.sha256`, `.github/labels.tsv`, and release `SHA256SUMS` workflow. | Created/standardized every artifact and re-verified with `Audit-Repo.ps1`. |

## 2. Adversarial Tamper-Resistance Verdict

- **Lean 6-Kernel Tamper Check:** Mutating `Solution.theorem_mcisqls_7_ratK` to `by sorry` in an isolated copy of `lean/` was rejected by `lake comparator --paranoid` (`Illegal axiom detected: 'sorryAx'`, exit 1).
- **Lean Adversarial Mutation Theorem:** `AdversarialTests.adversarial_m7_broken_sign_not_onb` proves over **every** `StarField K` that flipping a single entry sign destroys orthonormality.
- **QRNG Mutation Fuzzing:** `10,000 / 10,000` single-entry perturbations killed (`0` escapes).
- **Safe Rust DRAT Soundness:** Unit test confirms bogus/truncated DRAT proofs are strictly rejected; all `9 / 9` CaDiCaL UNSAT proofs (`22,903` steps) pass full RUP/RAT verification.

## 3. Open Review Verdict

No unresolved Tier 1–3 mathematical or build defects remain. External peer review and independent third-party replications remain open (see [`REPLICATION.md`](../../REPLICATION.md) and [`LIMITATIONS.md`](../../LIMITATIONS.md)).
