<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Repository Hardening Index & Table of Contents (`docs/HARDENING_INDEX.md`)

Complete audited inventory of all **150 tracked repository artifacts** (**71,247 source lines**, **3,422,901 bytes** excluding git-ignored build caches `.venv/`, `lean/.lake/`, `native/bin/`, `native/rust/target/`, `native/zig/.zig-cache/`, `paper/build/`) examined across all three hardening cycles (see [`docs/HARDENING_LOG.md`](HARDENING_LOG.md)).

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
| `.gitignore` | text | 47 | 657 |
| `.zenodo.json` | text | 36 | 5188 |
| `AGENTS.md` | text | 39 | 4028 |
| `CHANGELOG.md` | text | 27 | 4551 |
| `CITATION.cff` | text | 26 | 1089 |
| `CLAIMS.md` | text | 65 | 10951 |
| `CLAUDE.md` | text | 1 | 11 |
| `CODE_OF_CONDUCT.md` | text | 21 | 987 |
| `CONTRIBUTING.md` | text | 26 | 1371 |
| `ERRATA.md` | text | 45 | 4063 |
| `GEMINI.md` | text | 1 | 13 |
| `LICENSE` | text | 201 | 11350 |
| `LICENSE-PAPER` | text | 22 | 1102 |
| `LIMITATIONS.md` | text | 56 | 7228 |
| `README.md` | text | 172 | 18654 |
| `REPLICATION.md` | text | 89 | 4016 |
| `ROADMAP.md` | text | 23 | 3475 |
| `SECURITY.md` | text | 26 | 1328 |
| `SUPPORT.md` | text | 9 | 549 |
| `THIRD_PARTY_NOTICES.md` | text | 20 | 2084 |
| `UPGRADING.md` | text | 22 | 1996 |
| `VERSION` | text | 1 | 6 |
| `a.out.exe.tmp.o` | binary | — | 557488 |
| `formalization.yaml` | text | 235 | 13470 |
| `justfile` | text | 55 | 2503 |
| `llms-full.txt` | text | 432 | 43968 |
| `llms.txt` | text | 17 | 1166 |
| `pyproject.toml` | text | 44 | 961 |
| `repo-standard.schema.json` | text | 245 | 5417 |
| `repo.yaml` | text | 118 | 10657 |
| `.cursor/rules/build-standard.mdc` | text | 7 | 295 |
| `.github/labels.tsv` | text | 17 | 1163 |
| `.github/ISSUE_TEMPLATE/bug_report.md` | text | 19 | 335 |
| `.github/ISSUE_TEMPLATE/math_finding.md` | text | 23 | 606 |
| `.github/workflows/ci.yml` | text | 191 | 8140 |
| `.github/workflows/palomar-preflight.yml` | text | 53 | 2053 |
| `.github/workflows/release.yml` | text | 52 | 1751 |
| `blueprint/index.html` | text | 309 | 18212 |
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
| `data/witnesses.json` | text | 229 | 3886 |
| `dist/Donahue_2026_quantum_latin_design_frontier.pdf` | binary | — | 370101 |
| `dist/arxiv_submission.tar.gz` | binary | — | 193025 |
| `docs/AI.md` | text | 42 | 3515 |
| `docs/HARDENING_LOG.md` | text | 183 | 21770 |
| `docs/MEGA_ATLAS_CROSSWALK.md` | text | 24 | 2350 |
| `docs/STATEMENT_FIDELITY.md` | text | 57 | 8684 |
| `docs/architecture.md` | text | 62 | 4800 |
| `docs/configuration.md` | text | 33 | 2538 |
| `docs/faq.md` | text | 34 | 2777 |
| `docs/glossary.md` | text | 35 | 3834 |
| `docs/operations.md` | text | 35 | 2446 |
| `docs/run-log.md` | text | 23 | 4656 |
| `docs/threat-model.md` | text | 25 | 3050 |
| `docs/adr/0001-zero-mathlib-starfield.md` | text | 37 | 2069 |
| `docs/adr/0002-genus0-rational-manifold.md` | text | 34 | 2011 |
| `docs/evidence/citation_audit.json` | text | 185 | 4780 |
| `docs/evidence/comparator_6kernel.txt` | text | 49 | 4446 |
| `docs/evidence/rust_drat_verification.txt` | text | 16 | 1021 |
| `docs/evidence/verify_axioms.txt` | text | 28 | 2683 |
| `docs/evidence/timestamps/MANIFEST.sha256.alice.ots` | binary | — | 272 |
| `docs/evidence/timestamps/MANIFEST.sha256.bob.ots` | binary | — | 235 |
| `docs/evidence/timestamps/MANIFEST.sha256.tsq` | binary | — | 59 |
| `docs/evidence/timestamps/MANIFEST.sha256.tsr` | binary | — | 5995 |
| `docs/evidence/timestamps/MANIFEST.sha256.tsr.txt` | text | 19 | 507 |
| `docs/media/social-preview.png` | binary | — | 87466 |
| `docs/reviews/0001-internal-red-team-audit.md` | text | 31 | 4606 |
| `eshkol/mcisqls7_manifold.esk` | text | 95 | 3140 |
| `examples/quick_verify_mcisqls7.py` | text | 40 | 1517 |
| `lean/AdversarialTests.lean` | text | 221 | 12376 |
| `lean/Challenge.lean` | text | 207 | 11544 |
| `lean/NonVacuity.lean` | text | 1396 | 79008 |
| `lean/PalomarChallenge.lean` | text | 800 | 51182 |
| `lean/PalomarSolution.lean` | text | 40 | 2057 |
| `lean/QLDF.lean` | text | 10 | 287 |
| `lean/Solution.lean` | text | 89 | 3446 |
| `lean/VerifyAxioms.lean` | text | 46 | 1966 |
| `lean/comparator.json` | text | 29 | 927 |
| `lean/formalization.yaml` | text | 235 | 13470 |
| `lean/lake-manifest.json` | text | 6 | 136 |
| `lean/lakefile.toml` | text | 31 | 539 |
| `lean/lean-toolchain` | text | 1 | 25 |
| `lean/QLDF/Algebra.lean` | text | 547 | 23261 |
| `lean/QLDF/MCISQLSCrystals.lean` | text | 1774 | 88093 |
| `lean/QLDF/MCOQLS.lean` | text | 1413 | 79260 |
| `lean/QLDF/QuantumLatin.lean` | text | 1089 | 56255 |
| `lean/QLDF/SpectrumClosures.lean` | text | 1608 | 99603 |
| `lean/QLDF/SpectrumHadamard.lean` | text | 1400 | 80828 |
| `native/asm/qldf_dot.asm` | text | 133 | 3937 |
| `native/c/cbmc_harness.c` | text | 101 | 4162 |
| `native/c/fuzz_qldf_dot.c` | text | 79 | 2719 |
| `native/c/moonlab_verify.c` | text | 176 | 7977 |
| `native/c/qgtl_manifold.c` | text | 115 | 4587 |
| `native/c/qldf_verify.c` | text | 540 | 21728 |
| `native/c/qrng_search.c` | text | 118 | 4526 |
| `native/cpp/qldf_verify.cpp` | text | 167 | 7913 |
| `native/rust/Cargo.lock` | text | 7 | 160 |
| `native/rust/Cargo.toml` | text | 11 | 288 |
| `native/rust/src/main.rs` | text | 539 | 18828 |
| `native/zig/build.zig` | text | 27 | 936 |
| `native/zig/src/main.zig` | text | 307 | 10060 |
| `paper/main.tex` | text | 813 | 52737 |
| `paper/references.bib` | text | 182 | 6079 |
| `paper/figures/fig1_spectrum_roadmap.pdf` | binary | — | 45828 |
| `paper/figures/fig2_mcisqls7_manifold_qgtl.pdf` | binary | — | 73713 |
| `paper/figures/fig3_crystal_atlas.pdf` | binary | — | 36307 |
| `paper/figures/fig4_mcoqls_obstructions.pdf` | binary | — | 31037 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/MANIFEST.sha256` | text | 138 | 12483 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/README.md` | text | 5 | 736 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/docs/evidence/timestamps/MANIFEST.sha256.alice.ots` | binary | — | 272 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/docs/evidence/timestamps/MANIFEST.sha256.bob.ots` | binary | — | 305 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/docs/evidence/timestamps/MANIFEST.sha256.tsq` | binary | — | 59 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/docs/evidence/timestamps/MANIFEST.sha256.tsr` | binary | — | 5996 |
| `provenance/history/3a03efcf921bac63f92228a27906c8b7bbaf8f1e/docs/evidence/timestamps/MANIFEST.sha256.tsr.txt` | text | 19 | 507 |
| `python/qldf/__init__.py` | text | 5 | 185 |
| `python/qldf/oracle.py` | text | 858 | 34827 |
| `scripts/audit_repo_consistency.py` | text | 205 | 7137 |
| `scripts/check_citations.py` | text | 116 | 4176 |
| `scripts/check_readme_axioms.py` | text | 71 | 2704 |
| `scripts/export_drat.py` | text | 231 | 8128 |
| `scripts/finalize_manifests.py` | text | 212 | 8939 |
| `scripts/generate_figures.py` | text | 425 | 17799 |
| `scripts/stamp_timestamps.py` | text | 90 | 3198 |
| `submission/SUBMISSION_CHECKLIST.md` | text | 48 | 3432 |
| `submission/orcid_work.bib` | text | 11 | 705 |
| `submission/orcid_work.json` | text | 54 | 2366 |
| `submission/palomar_bundle.tar.gz` | binary | — | 130089 |
| `submission/zenodo.json` | text | 47 | 4740 |
| `tests/test_qldf.py` | text | 238 | 8812 |
