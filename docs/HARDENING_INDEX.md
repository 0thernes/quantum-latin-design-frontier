<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Repository Hardening Index & Table of Contents (`docs/HARDENING_INDEX.md`)

Complete audited inventory of all **138 tracked repository artifacts** (**67,005 source lines**, **2,961,428 bytes** excluding git-ignored build caches `.venv/`, `lean/.lake/`, `native/bin/`, `native/rust/target/`, `native/zig/.zig-cache/`, `paper/build/`) examined across all three hardening cycles (see [`docs/HARDENING_LOG.md`](HARDENING_LOG.md)).

## Table of Contents by Verification Surface

1. **Root Governance, Manifests & Agent Entry Points** (`README.md`, `AGENTS.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `repo.yaml`, `MANIFEST.sha256`)
2. **Lean 4.35.0 Zero-Mathlib 6-Kernel Proof Suite** (`lean/`)
3. **Eshkol AD Manifold Engine** (`eshkol/`)
4. **Polyglot Native & Tsotchke Oracles** (`native/`: x86-64 NASM ASM, C11, Moonlab, QGTL, QRNG, libFuzzer, CBMC, C++20, Zig 128-bit, Safe Rust)
5. **CaDiCaL CNF & DRAT UNSAT Certificates + Oracle Data** (`certificates/`, `data/`)
6. **Python Symbolic/100-Digit Oracle, Scripts, Tests & Examples** (`python/`, `scripts/`, `tests/`, `examples/`)
7. **AMS-LaTeX Manuscript, Okabe–Ito Vector Figures & Frozen Distribution** (`paper/`, `dist/`)
8. **Interactive WCAG AA Blueprint & Documentation** (`blueprint/`, `docs/`, `.github/`)

## Complete File Inventory

| Path | Type | Lines | Bytes |
| --- | --- | --- | --- |
| `.editorconfig` | text | 19 | 282 |
| `.env.example` | text | 12 | 466 |
| `.gitattributes` | text | 10 | 178 |
| `.gitignore` | text | 43 | 567 |
| `AGENTS.md` | text | 39 | 3526 |
| `CHANGELOG.md` | text | 15 | 2316 |
| `CITATION.cff` | text | 25 | 1035 |
| `CLAIMS.md` | text | 62 | 5658 |
| `CLAUDE.md` | text | 1 | 11 |
| `CODE_OF_CONDUCT.md` | text | 21 | 987 |
| `CONTRIBUTING.md` | text | 26 | 1371 |
| `ERRATA.md` | text | 12 | 635 |
| `GEMINI.md` | text | 1 | 13 |
| `LICENSE` | text | 187 | 10480 |
| `LICENSE-PAPER` | text | 22 | 1102 |
| `LIMITATIONS.md` | text | 42 | 3323 |
| `README.md` | text | 162 | 12406 |
| `REPLICATION.md` | text | 89 | 4016 |
| `ROADMAP.md` | text | 16 | 2130 |
| `SECURITY.md` | text | 26 | 1328 |
| `SUPPORT.md` | text | 9 | 549 |
| `THIRD_PARTY_NOTICES.md` | text | 20 | 2084 |
| `UPGRADING.md` | text | 21 | 1579 |
| `VERSION` | text | 1 | 6 |
| `a.out.exe.tmp.o` | binary | — | 557488 |
| `justfile` | text | 55 | 2503 |
| `llms-full.txt` | text | 410 | 31312 |
| `llms.txt` | text | 16 | 935 |
| `pyproject.toml` | text | 44 | 961 |
| `repo-standard.schema.json` | text | 245 | 5417 |
| `repo.yaml` | text | 118 | 10607 |
| `.cursor/rules/build-standard.mdc` | text | 7 | 295 |
| `.github/labels.tsv` | text | 17 | 1163 |
| `.github/ISSUE_TEMPLATE/bug_report.md` | text | 19 | 335 |
| `.github/ISSUE_TEMPLATE/math_finding.md` | text | 23 | 606 |
| `.github/workflows/ci.yml` | text | 191 | 8128 |
| `.github/workflows/release.yml` | text | 50 | 1642 |
| `.hypothesis/.gitignore` | text | 9 | 429 |
| `.hypothesis/constants/3c4b6564f695498c` | text | 4 | 806 |
| `.hypothesis/constants/6d56298c362d940e` | text | 4 | 748 |
| `.hypothesis/constants/96eabf307f8680f8` | text | 4 | 136 |
| `blueprint/index.html` | text | 306 | 16169 |
| `certificates/mcoqls_c32_z2x2x2.cnf` | text | 6274 | 89506 |
| `certificates/mcoqls_c32_z2x2x2.drat` | text | 4952 | 87561 |
| `certificates/mcoqls_c32_z2xz2.cnf` | text | 522 | 6277 |
| `certificates/mcoqls_c32_z2xz2.drat` | text | 484 | 6520 |
| `certificates/mcoqls_c32_z2xz4.cnf` | text | 6226 | 85002 |
| `certificates/mcoqls_c32_z2xz4.drat` | text | 5386 | 86491 |
| `certificates/mcoqls_c32_z3.cnf` | text | 190 | 2145 |
| `certificates/mcoqls_c32_z3.drat` | text | 191 | 2404 |
| `certificates/mcoqls_c32_z4.cnf` | text | 510 | 6017 |
| `certificates/mcoqls_c32_z4.drat` | text | 472 | 6422 |
| `certificates/mcoqls_c32_z5.cnf` | text | 1129 | 13774 |
| `certificates/mcoqls_c32_z5.drat` | text | 1009 | 13895 |
| `certificates/mcoqls_c32_z6.cnf` | text | 2176 | 26783 |
| `certificates/mcoqls_c32_z6.drat` | text | 1919 | 27510 |
| `certificates/mcoqls_c32_z7.cnf` | text | 3812 | 47979 |
| `certificates/mcoqls_c32_z7.drat` | text | 3176 | 45560 |
| `certificates/mcoqls_c32_z8.cnf` | text | 6214 | 83872 |
| `certificates/mcoqls_c32_z8.drat` | text | 5314 | 84021 |
| `certificates/summary.json` | text | 92 | 1782 |
| `data/MANIFEST.sha256` | text | 20 | 1953 |
| `data/witnesses.json` | text | 130 | 2213 |
| `dist/Donahue_2026_quantum_latin_design_frontier.pdf` | binary | — | 337319 |
| `dist/arxiv_submission.tar.gz` | binary | — | 187664 |
| `docs/HARDENING_LOG.md` | text | 164 | 19419 |
| `docs/MEGA_ATLAS_CROSSWALK.md` | text | 23 | 1957 |
| `docs/STATEMENT_FIDELITY.md` | text | 52 | 5905 |
| `docs/architecture.md` | text | 62 | 4672 |
| `docs/configuration.md` | text | 33 | 2538 |
| `docs/faq.md` | text | 34 | 2714 |
| `docs/glossary.md` | text | 35 | 3785 |
| `docs/operations.md` | text | 35 | 2446 |
| `docs/run-log.md` | text | 20 | 3257 |
| `docs/threat-model.md` | text | 25 | 3050 |
| `docs/adr/0001-zero-mathlib-starfield.md` | text | 37 | 2069 |
| `docs/adr/0002-genus0-rational-manifold.md` | text | 31 | 1608 |
| `docs/evidence/citation_audit.json` | text | 185 | 4741 |
| `docs/evidence/comparator_6kernel.txt` | text | 54 | 4892 |
| `docs/evidence/rust_drat_verification.txt` | text | 14 | 858 |
| `docs/evidence/verify_axioms.txt` | text | 25 | 2390 |
| `docs/evidence/timestamps/MANIFEST.sha256.alice.ots` | binary | — | 272 |
| `docs/evidence/timestamps/MANIFEST.sha256.bob.ots` | binary | — | 340 |
| `docs/evidence/timestamps/MANIFEST.sha256.tsq` | binary | — | 59 |
| `docs/evidence/timestamps/MANIFEST.sha256.tsr` | binary | — | 5995 |
| `docs/evidence/timestamps/MANIFEST.sha256.tsr.txt` | text | 19 | 507 |
| `docs/media/social-preview.png` | binary | — | 87466 |
| `docs/reviews/0001-internal-red-team-audit.md` | text | 31 | 4606 |
| `eshkol/mcisqls7_manifold.esk` | text | 95 | 3140 |
| `examples/quick_verify_mcisqls7.py` | text | 40 | 1517 |
| `lean/AdversarialTests.lean` | text | 221 | 12376 |
| `lean/Challenge.lean` | text | 190 | 9506 |
| `lean/NonVacuity.lean` | text | 817 | 46004 |
| `lean/PalomarChallenge.lean` | text | 40 | 1645 |
| `lean/PalomarSolution.lean` | text | 38 | 1842 |
| `lean/QLDF.lean` | text | 10 | 287 |
| `lean/Solution.lean` | text | 80 | 3017 |
| `lean/VerifyAxioms.lean` | text | 41 | 1785 |
| `lean/comparator.json` | text | 27 | 838 |
| `lean/formalization.yaml` | text | 42 | 1697 |
| `lean/lake-manifest.json` | text | 6 | 136 |
| `lean/lakefile.toml` | text | 31 | 539 |
| `lean/lean-toolchain` | text | 1 | 25 |
| `lean/QLDF/Algebra.lean` | text | 547 | 19506 |
| `lean/QLDF/MCISQLSCrystals.lean` | text | 1682 | 85885 |
| `lean/QLDF/MCOQLS.lean` | text | 773 | 38534 |
| `lean/QLDF/QuantumLatin.lean` | text | 1088 | 55335 |
| `lean/QLDF/SpectrumClosures.lean` | text | 1603 | 99189 |
| `lean/QLDF/SpectrumHadamard.lean` | text | 1406 | 81896 |
| `native/asm/qldf_dot.asm` | text | 133 | 3937 |
| `native/c/cbmc_harness.c` | text | 88 | 3232 |
| `native/c/fuzz_qldf_dot.c` | text | 79 | 2719 |
| `native/c/moonlab_verify.c` | text | 176 | 7977 |
| `native/c/qgtl_manifold.c` | text | 115 | 4587 |
| `native/c/qldf_verify.c` | text | 455 | 18255 |
| `native/c/qrng_search.c` | text | 118 | 4526 |
| `native/cpp/qldf_verify.cpp` | text | 167 | 7913 |
| `native/rust/Cargo.lock` | text | 7 | 160 |
| `native/rust/Cargo.toml` | text | 11 | 288 |
| `native/rust/src/main.rs` | text | 431 | 14850 |
| `native/zig/build.zig` | text | 27 | 936 |
| `native/zig/src/main.zig` | text | 187 | 6172 |
| `paper/main.tex` | text | 592 | 35755 |
| `paper/references.bib` | text | 182 | 6079 |
| `paper/figures/fig1_spectrum_roadmap.pdf` | binary | — | 45828 |
| `paper/figures/fig2_mcisqls7_manifold_qgtl.pdf` | binary | — | 73713 |
| `paper/figures/fig3_crystal_atlas.pdf` | binary | — | 36307 |
| `paper/figures/fig4_mcoqls_obstructions.pdf` | binary | — | 31037 |
| `python/qldf/__init__.py` | text | 5 | 185 |
| `python/qldf/oracle.py` | text | 494 | 21598 |
| `scripts/audit_repo_consistency.py` | text | 200 | 6992 |
| `scripts/check_citations.py` | text | 116 | 4176 |
| `scripts/check_readme_axioms.py` | text | 71 | 2704 |
| `scripts/export_drat.py` | text | 231 | 8128 |
| `scripts/finalize_manifests.py` | text | 213 | 9114 |
| `scripts/generate_figures.py` | text | 425 | 17799 |
| `scripts/stamp_timestamps.py` | text | 90 | 3198 |
| `tests/test_qldf.py` | text | 134 | 4620 |
