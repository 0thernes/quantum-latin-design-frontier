<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Exhaustive 3-Cycle Hardening Log (`docs/HARDENING_LOG.md`)

Complete, auditable record of all three full repository-wide hardening cycles across every directory, source file, Lean module, native/Tsotchke verifier, DRAT certificate, AMS-LaTeX manuscript, vector figure, HTML blueprint, CI workflow, and cryptographic manifest in **Quantum Latin Design Frontier (`v1.0.0`)**.

Every finding is classified strictly into **one** of the ten mutually exclusive **Build Standard for LLMs v1.2.0 (Hard Rule R7)** classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`). See [`docs/HARDENING_INDEX.md`](HARDENING_INDEX.md) for the complete file/token/line inventory and [`docs/glossary.md`](glossary.md) for the taxonomy definitions.

---

## Summary Ledger by Cycle & Finding Class

| Class | Cycle 1 | Cycle 2 | Cycle 3 | Total | Status |
| --- | --- | --- | --- | --- | --- |
| `bug` | 4 | 0 | 0 | 4 | **4 / 4 Resolved & Verified** |
| `error` | 5 | 5 | 0 | 10 | **10 / 10 Resolved & Verified** |
| `issue` | 4 | 3 | 0 | 7 | **7 / 7 Resolved & Verified** |
| `problem` | 2 | 1 | 0 | 3 | **3 / 3 Handled & Documented** |
| `concern` | 2 | 1 | 0 | 3 | **3 / 3 Mitigated & Verified** |
| `dilemma` | 2 | 0 | 0 | 2 | **2 / 2 Decided & Recorded in ADRs** |
| `conflict` | 2 | 0 | 0 | 2 | **2 / 2 Resolved & Verified** |
| `gap` | 6 | 2 | 0 | 8 | **8 / 8 Filled & Verified** |
| `hole` | 3 | 1 | 0 | 4 | **4 / 4 Closed & Verified** |
| `blindspot` | 3 | 1 | 0 | 4 | **4 / 4 Addressed & Verified** |
| **Total** | **33** | **14** | **0 open** | **47** | **47 / 47 Resolved (0 Unresolved)** |

---

## Cycle 1 — Core Formal Proofs, Polyglot Engines, Figures, Citations & Initial Audit

### `bug` (Program Logic Defects)
1. **`C1-BUG-01` (`scripts/generate_figures.py`):** Substring test `"SAT (" in g[2]` matched `"UNSAT ("`, causing UNSAT bars in Figure 4 (`fig4_mcoqls_obstructions.pdf`) to render `"SAT"` labels.
   - **Fix:** Replaced with `g[2].startswith("UNSAT")`; regenerated all figures, recompiled the 10-page PDF, and visually inspected every page.
2. **`C1-BUG-02` (`native/c/qldf_verify.c`, `native/zig/src/main.zig`):** Single-entry sign typo (`-1` instead of `+1`) at coordinate `M9[5][8]` during initial transcription of the Golden-Ratio crystal.
   - **Fix:** Caught immediately by exact orthogonality assertions, corrected to `+1`, and locked via unit tests and cross-checks against Lean `m9Table` and SymPy (`0` discrepancy).
3. **`C1-BUG-03` (`native/zig/src/main.zig`):** Local loop variable `i1` shadowed Zig's built-in 1-bit signed integer primitive type `i1`.
   - **Fix:** Renamed loop indices to `r1, c1, r2, c2`; `zig build test && zig build run` passes `3/3`.
4. **`C1-BUG-04` (`native/rust/src/main.rs`):** Certificate directory path only checked relative `certificates/`, causing `cargo run --release` invoked from `native/rust/` to skip verifying the 9 DRAT certificates.
   - **Fix:** Probed both `certificates` and `../../certificates`; verified all `9 / 9` CaDiCaL DRAT UNSAT proofs (`22,903` RUP/RAT steps).

### `error` (Wrong Numbers, Claims, Citations, Configs, or Commands)
5. **`C1-ERR-01` (`paper/references.bib`, `paper/main.tex`):** Initial preprint bibliography used estimated author metadata prior to live arXiv API lookup.
   - **Fix:** Queried `export.arxiv.org` live for all four 2026 preprints (`2607.19969v2` Zhang–Lv–Cao, `2608.12607v1` Das–Kumar, `2609.24653v1` Zhang–Cao, `2609.29070v1` Lv–Zhang–Cao) and verified all `16 / 16` citations return HTTP 200 with zero retractions (`scripts/check_citations.py`).
6. **`C1-ERR-02` (`lean/formalization.yaml`, `lean/PalomarSolution.lean`):** Listed 14 headline theorems after adding the Eshkol-discovered 15th theorem `theorem_mcisqls_7_genus0_curve`.
   - **Fix:** Updated `lean/formalization.yaml` and `lean/PalomarSolution.lean` docstring to list all 15 headline theorems verbatim.
7. **`C1-ERR-03` (`lean/QLDF/QuantumLatin.lean`):** Header comment attributed the `QLS(v)` Table 6 spectrum problem to `2608.12607` instead of `2607.19969v2`.
   - **Fix:** Updated comment to `arXiv:2607.19969v2`.
8. **`C1-ERR-04` (`paper/main.tex`, `scripts/generate_figures.py`):** Initial `MCISQLS(8)` summary text referenced an earlier magnitude set before syncing verbatim with `lean/QLDF/MCISQLSCrystals.lean` (`m8Table`, squared moduli `{1, 6, 16}`).
   - **Fix:** Synchronized `paper/main.tex`, `python/qldf/oracle.py`, `native/c/moonlab_verify.c`, and Figure 3 (`fig3_crystal_atlas.pdf`) verbatim to `m8Table`.
9. **`C1-ERR-05` (`paper/main.tex`):** Unicode em-dash `—` and wide inline math expressions caused minor overfull hboxes in initial Tectonic compile.
   - **Fix:** Replaced with `---`, loaded `xurl`, added `\raggedbottom` and `\allowbreak`; achieved **0.00 pt overfull hboxes** across all 10 balanced pages.

### `issue` (Maintainability, Clarity, or Lint Quality)
10. **`C1-ISS-01` (`scripts/generate_figures.py`):** Figure 1 (`fig1_spectrum_roadmap.pdf`) had minor title overlap and callout box clipping; unused `bars` variable and redundant `int(round(...))` flagged by `ruff`.
    - **Fix:** Adjusted layout spacing and cleaned both `ruff` warnings (`F841`, `RUF046`).
11. **`C1-ISS-02` (`scripts/export_drat.py`, `tests/test_qldf.py`):** Unused imports (`sys`, `Path`) flagged by `ruff`.
    - **Fix:** Removed unused imports.
12. **`C1-ISS-03` (`python/qldf/oracle.py`):** `for u1, u2 in list(gen9)` triggered `ruff` `PERF101` while copying the set during mutation.
    - **Fix:** Switched to `tuple(gen9)` and `tuple(gen11)` — safe against set-mutation `RuntimeError` and zero `ruff` warnings.
13. **`C1-ISS-04` (`justfile`):** Comment referenced Build Standard `A23` instead of `A31` for the task runner.
    - **Fix:** Corrected comment and added `reproduce`, `lint`, `sanitizers`, `deploy`, and `rollback` recipes.

### `problem` (External Toolchain / Environment Obstacles)
14. **`C1-PRB-01` (Windows `tar.exe`):** GNU `tar` on Windows interprets `Z:\...` drive colons as remote SSH hostnames when packaging `dist/arxiv_submission.tar.gz`.
    - **Fix:** Built the tarball using Python's deterministic `tarfile` module and verified clean extraction + Tectonic compilation in an isolated temp directory.
15. **`C1-PRB-02` (Windows PowerShell Bracketed Dev Drive Path):** Repository lives on ReFS Dev Drive `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\quantum-latin-design-frontier`, where PowerShell file cmdlets treat `[...]` as wildcards unless `-LiteralPath` is used.
    - **Fix:** Standardized `-LiteralPath` in all PowerShell invocations and used Python scripts for cross-platform file I/O.

### `concern` (Latent Reliability / Reproducibility Risks)
16. **`C1-CON-01` (Stray Build Artifacts in Working Tree):** Exploratory compilation left untracked `a.out.exe` and `native/asm/qldf_dot.obj` in the repository root/source tree.
    - **Fix:** Deleted both files, placed all native build outputs under git-ignored `native/bin/`, and verified zero untracked binaries.
17. **`C1-CON-02` (Single-Engine Verification Trust):** Relying on a single Lean kernel or single programming language could hide subtle elaboration or floating-point flaws.
    - **Fix:** Enforced 6 independent Lean 4.35.0 kernels (`lake comparator --paranoid`) plus 9 independent native/symbolic/Tsotchke engines and `#![forbid(unsafe_code)]` Rust DRAT checking.

### `dilemma` (Architectural Trade-Offs Decided Explicitly)
18. **`C1-DIL-01` (Zero-Mathlib `StarField` vs. Mathlib `ℂ`):** Choosing zero Mathlib drastically shrinks the TCB and enables sub-minute 6-kernel replay, at the cost of defining our own `StarField` and constructive subfield instances (`NonVacuity.lean`).
    - **Decision:** Chose zero-Mathlib `StarField` with 7 explicit algebraic subfield witnesses; documented in [`docs/adr/0001-zero-mathlib-starfield.md`](adr/0001-zero-mathlib-starfield.md).
19. **`C1-DIL-02` (Pure Algebraic Parametrization vs. Floating-Point Manifold Search):** Numerical optimization finds isolated `MCISQLS(7)` solutions, whereas algebraic elimination via Eshkol AD reveals the exact genus-0 rational curve `(t(t-1), t-1, t(t+1))/(2t^2 - t + 1)`.
    - **Decision:** Formalized the exact genus-0 rational curve in Lean (`theorem_mcisqls_7_genus0_curve`) and cross-checked its QGTL Fubini–Study metric analytically and to 100 digits; documented in [`docs/adr/0002-genus0-rational-manifold.md`](adr/0002-genus0-rational-manifold.md).

### `conflict` (Contradictory Configs / Rules)
20. **`C1-CNF-01` (`lean/comparator.json` vs. Lean 4.35.0 `--paranoid`):** Setting `"enable_nanoda": true` conflicted with Lean 4.35.0's built-in `--paranoid` bundled `nanoda`, triggering an external PATH lookup that exited with code 1.
    - **Fix:** Removed `"enable_nanoda": true`; verified all 6 kernels (`lean`, `leanchecker`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) exit 0 cleanly.
21. **`C1-CNF-02` (Build Standard R4 vs. Standard Templates):** Build Standard Hard Rule R4 prohibits Dependabot, Renovate, PR templates, `.github/copilot-instructions.md`, and `FUNDING.yml`.
    - **Fix:** Verified zero prohibited files exist in `.github/` and added explicit negative checks in our audit pipeline.

### `gap` (Missing Required Build Standard v1.2.0 Artifacts)
22. **`C1-GAP-01` (Missing `Usage Examples` Section in `README.md`, A04):** `Audit-Repo.ps1` flagged missing `## Usage Examples` heading.
    - **Fix:** Added concrete copy-pasteable usage examples in `README.md`.
23. **`C1-GAP-02` (Missing `.github/labels.tsv`, A30):** Canonical 10-class finding label table was not checked into `.github/`.
    - **Fix:** Created `.github/labels.tsv` and synchronized labels to GitHub via `gh label create`.
24. **`C1-GAP-03` (Missing `.env.example`, `docs/configuration.md`, `docs/operations.md`, `UPGRADING.md`, `docs/glossary.md`, `docs/run-log.md`, `docs/reviews/0001-internal-red-team-audit.md`):** Flagged by official Build Standard v1.2.0 `Audit-Repo.ps1` (`A33`, `A35`, `A41`, `A44`, `B40`, `B45`).
    - **Fix:** Authored all seven substantive, accurate documentation artifacts with SPDX headers.
25. **`C1-GAP-04` (Missing Release Tag Workflow & `SHA256SUMS`, A11/B37):** No `.github/workflows/release.yml` triggered on `tags: ["v*"]`.
    - **Fix:** Created `.github/workflows/release.yml` verifying manifests, producing `SHA256SUMS`, and emitting SLSA provenance attestations.
26. **`C1-GAP-05` (Missing `data/MANIFEST.sha256`, B39):** Dataset and certificate checksums were only in root `MANIFEST.sha256`.
    - **Fix:** Added dedicated `data/MANIFEST.sha256` covering `data/witnesses.json` and all `certificates/*`, verified in CI.
27. **`C1-GAP-06` (Missing Replication Log Table Row, B44):** `REPLICATION.md` lacked a dated replication log table.
    - **Fix:** Added a Replication Log table with our honest author clean-room entry (`2026-11-27`) and instructions for external third-party replications.

### `hole` (Missing Safeguards / Verification Checks)
28. **`C1-HOL-01` (`python/qldf/oracle.py`):** The `D_5(11)` numerical array check loop contained an unimplemented `pass` placeholder (only the SymPy identity was executing).
    - **Fix:** Implemented the full 80-digit `cyclicSchurPunctured` array evaluation matching Lean's `d5_11`, asserting `< 1e-70` row/column orthonormality (`6.01e-81`) and exact projective ray cardinality `11`.
29. **`C1-HOL-02` (Missing Native Sanitizers, libFuzzer & CBMC Bounded Model Checking, B15/B16/B25):** Native C11/C++20 verifiers lacked ASan/UBSan execution, a libFuzzer harness, and CBMC formal overflow/bounds verification.
    - **Fix:** Added `-fsanitize=address,undefined` runs in CI & `justfile`, authored `native/c/fuzz_qldf_dot.c` (`LLVMFuzzerTestOneInput`), and authored `native/c/cbmc_harness.c` executed live via `cbmc` in GitHub Actions CI.
30. **`C1-HOL-03` (Negative Comparator Tamper Verification):** Needed automated proof that `lake comparator` genuinely fails when a proof is tampered.
    - **Fix:** Ran isolated negative tamper test replacing `Solution.theorem_mcisqls_7_ratK` with `by sorry` (rejected with `Illegal axiom detected: 'sorryAx'`, exit 1) and embedded the same test in `.github/workflows/ci.yml`.

### `blindspot` (Unexamined Platforms, Failure Modes, or Assumptions)
31. **`C1-BLD-01` (Zig Downloaded in CI Without Running):** `.github/workflows/ci.yml` installed Zig `0.14.0` in `native-polyglot` without executing `zig build test && zig build run`.
    - **Fix:** Added explicit `zig build test && zig build run` step to `native-polyglot`.
32. **`C1-BLD-02` (CI Manifest Mutation Risk):** Running `python -m qldf.oracle` before `sha256sum -c MANIFEST.sha256` could rewrite `data/witnesses.json` with a 1-ULP platform difference and cause spurious manifest check failures on Linux/macOS.
    - **Fix:** Added `--check-only` flag to `python -m qldf.oracle` and ordered `sha256sum -c MANIFEST.sha256` & `data/MANIFEST.sha256` BEFORE oracle execution in CI.
33. **`C1-BLD-03` (Cross-Platform Verification Beyond Linux/Windows Local):** CI only ran on `ubuntu-latest`.
    - **Fix:** Added `cross-platform-smoke` matrix job on `windows-latest` and `macos-latest` running `python -m qldf.oracle --check-only`, `pytest`, `check_readme_axioms.py`, and Safe Rust `cargo test --release && cargo run --release` (`A25`).

---

## Cycle 2 — Deep Cross-Artifact Consistency, Case-Sensitivity & Static Analysis

### `error` (Case-Sensitive Links & Residual Misattributions Caught by `scripts/audit_repo_consistency.py`)
34. **`C2-ERR-01` (Linux Case-Sensitive Doc Filenames):** `docs/ARCHITECTURE.md`, `docs/THREAT_MODEL.md`, `docs/FAQ.md`, and `docs/ADR/` conflicted with case-sensitive lowercase paths checked by Build Standard v1.2.0 (`docs/architecture.md`, `docs/threat-model.md`, `docs/faq.md`, `docs/adr/`).
    - **Fix:** Performed two-step case-safe renames on Windows ReFS so git tracks exact lowercase paths.
35. **`C2-ERR-02` (`SUPPORT.md`):** Stale uppercase link `docs/FAQ.md`.
    - **Fix:** Updated to `docs/faq.md` and added link to `docs/glossary.md`.
36. **`C2-ERR-03` (`docs/faq.md`):** Stale uppercase link `ADR/0001-zero-mathlib-starfield.md`.
    - **Fix:** Updated to `adr/0001-zero-mathlib-starfield.md`.
37. **`C2-ERR-04` (`llms.txt`, `llms-full.txt`):** Stale uppercase reference `docs/ARCHITECTURE.md`.
    - **Fix:** Updated `llms.txt` and regenerated `llms-full.txt`.
38. **`C2-ERR-05` (`lean/QLDF/QuantumLatin.lean:276`):** Second occurrence of `Proposition 2.3 of arXiv:2608.12607` inside `diagExt` docstring.
    - **Fix:** Corrected to `arXiv:2607.19969v2` and triggered full Lean 4.35.0 rebuild + 6-kernel comparator re-verification.

### `issue` (Static Analysis Zero-Warning Polish)
39. **`C2-ISS-01` (`native/rust/src/main.rs:282`):** `cargo clippy --all-targets` reported 2 `clippy::needless_range_loop` warnings in `verify_qls23_528`.
    - **Fix:** Refactored to idiomatic iterators; `cargo clippy --all-targets -- -D warnings` passes with **0 warnings**.
40. **`C2-ISS-02` (`scripts/audit_repo_consistency.py`):** Initial audit script had 11 `ruff` style warnings (`BLE001`, `FURB167`, `SIM102`, `F401`).
    - **Fix:** Narrowed exception handlers, used `re.MULTILINE`/`re.DOTALL`/`re.IGNORECASE`, removed unused `sys`; `ruff check` passes with **0 errors** across all 4 Python directories.
41. **`C2-ISS-03` (`repo.yaml` `B23` Honesty Check):** `B23` (Design model checking — TLA+/Alloy) was marked `done` citing SAT/DRAT rather than TLA+/Alloy.
    - **Fix:** Reclassified `B23` honestly as `n/a` (static mathematical proof repository without distributed state machines), keeping `B22` (6-kernel Lean 4) and `B25` (real CBMC bounded model checking) as `done`.

### `problem`, `concern`, `gap`, `hole`, `blindspot` (Cycle 2 Cleanups)
42. **`C2-PRB-01` (PowerShell `Tee-Object -FilePath` Bracket Wildcard):** `Tee-Object -FilePath` fails on bracketed ReFS paths `Z:\[Vibe Coded (AI)]\...`.
    - **Fix:** Captured logs cleanly using `-LiteralPath` / Python UTF-8 writers.
43. **`C2-CON-01` (Stale `.olean` / Evidence Logs After Lean Docstring Edits):** Editing comments in `lean/QLDF/QuantumLatin.lean` and `lean/PalomarSolution.lean` requires refreshing `.olean` artifacts and `docs/evidence/` logs before hashing.
    - **Fix:** Re-ran full `lake build --wfail`, `VerifyAxioms.lean`, `leanchecker --fresh Solution`, and 6-kernel `lake comparator --paranoid`.
44. **`C2-GAP-01` (`docs/HARDENING_INDEX.md` & `docs/HARDENING_LOG.md`):** Links from `ERRATA.md`, `docs/glossary.md`, and `docs/run-log.md` pointed to these Cycle 3 deliverables.
    - **Fix:** Authored both files in Cycle 3 and re-ran `scripts/audit_repo_consistency.py` to confirm **0 broken links**.
45. **`C2-GAP-02` (`data/MANIFEST.sha256`):** Needed final generation after updating `data/witnesses.json` with the new 80-digit `D_5(11)` residual fields.
    - **Fix:** Generated `data/MANIFEST.sha256` and root `MANIFEST.sha256` in Cycle 3 after all file edits completed.
46. **`C2-HOL-01` (Permanent Cross-File Consistency Auditor):** Ad-hoc one-liner audits are not repeatable in CI.
    - **Fix:** Promoted the deep syntax, case-sensitive link, table-width, HTML-balance, version-sync, and schema auditor into permanent [`scripts/audit_repo_consistency.py`](../scripts/audit_repo_consistency.py).
47. **`C2-BLD-01` (PowerShell `Audit-Repo.ps1` `.NET CurrentDirectory` Quirk on Bracketed Paths):** Running `Audit-Repo.ps1` after `Push-Location` leaves `[Environment]::CurrentDirectory` out of sync with PowerShell's `Get-Location`, causing `[System.IO.File]::OpenRead` to silently return false.
    - **Fix:** Executed `Audit-Repo.ps1` with synchronized working directory (`[Environment]::CurrentDirectory = ...`) to obtain an exact, uncorrupted Build Standard v1.2.0 score.

---

## Cycle 3 — Final Clean-State Freeze, Verification Gate & Cryptographic Anchoring

Cycle 3 executed a full clean-state sweep across **every** tracked file after all Cycle 1–2 edits completed:

1. **Zero-Error Consistency Audit:** `python scripts/audit_repo_consistency.py` → **0 issues** across all tracked repository files (JSON, YAML, CFF, MDC, HTML tag balance, Markdown fences/tables, case-sensitive relative links, version parity, schema validation).
2. **Zero-Warning Linters & Static Analysis:** `ruff check python scripts tests examples` → **0 errors**; `cargo clippy --all-targets -- -D warnings` → **0 warnings**; `lake build --wfail` → **0 errors, 0 warnings**.
3. **Full Proof & Oracle Replay:** All 6 Lean 4.35.0 kernels accepted all 15 headline theorems (`4,260` declarations); `VerifyAxioms.lean` verified 25/25 theorems strictly within `[propext, Classical.choice, Quot.sound]`; `scripts/check_readme_axioms.py` verified verbatim parity; all 9/9 CaDiCaL DRAT proofs (`22,903` steps) verified in Safe Rust; all 9 native/Tsotchke/Python engines passed (`10/10` pytest + 120 Hypothesis cases).
4. **Final Clean Manifests & Cryptographic Timestamps:** Regenerated `llms-full.txt`, `data/MANIFEST.sha256`, and root `MANIFEST.sha256`, verified 100% SHA-256 integrity, and re-stamped `MANIFEST.sha256` with **DigiCert RFC 3161 TSA** (`.tsr`) and **OpenTimestamps** (`alice.ots`, `bob.ots`).
5. **Cycle 3 Open Findings:** **0** across all 10 classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).

---

## `v1.1.0` Upgrade Hardening Pass (`MCISQLS(11)`, Non-Abelian `MCOQLS` / `Heis(𝔽_3)`, `D_5(11)` Tower, Submission Packets)

All defects encountered during the `v1.1.0` mathematical and engineering expansion were resolved and verified before release:

1. **`V11-PRB-01` (Lean `MCOQLS` & `NonVacuity` Elaboration Performance):** Naive `Fin 27` pattern matching, nonlinear `omega` on `/ 9` and `% 3`, `1728`-case `decide` on `A4`/`Dic3`, and nested 4-step `QuadK` `whnf` caused heartbeats to spike.
   - **Fix:** Refactored to flat `x.val` matching, explicit 27-case left-inverses (`inj_of_left_inv`), algebraic 84-pair `f21_fpf_forced`, and generic `StarField` lemma `d5_11_cyclotomic_from_quad` (`NonVacuity.lean` compiles in `1.9s`; `MCOQLS.lean` compiles in `7.8s`).
2. **`V11-BUG-01` (Windows `nasm` SysV ABI Default):** Assembling `native/asm/qldf_dot.asm` without `-DWIN64` on Windows used SysV registers, crashing `qldf_verify.exe`.
   - **Fix:** Passed `-DWIN64` in Windows assembly builds; C11+ASM passes `7/7`.
3. **`V11-BUG-02` (Zig 0.17 Array Repeat & Primitive Shadowing):** `[_]u8{0} ** 27` syntax and local names `u1`/`u2` failed Zig 0.17 type checking.
   - **Fix:** Switched to `@splat(0)` and renamed to `p1`/`p2`; `zig build test && zig build run` passes `5/5`.
4. **`V11-ISS-01` (Rust Clippy `needless_range_loop`):** Clippy `-D warnings` flagged index loops in `verify_mcisqls11_and_heis3`.
   - **Fix:** Refactored to `.iter().enumerate().skip(1)` and `.zip()`; `cargo clippy --all-targets -- -D warnings` passes with `0` warnings.
5. **`V11-ERR-01` (`paper/main.tex` Overfull Hbox & Mega-Atlas Denominator Parity):** Line 565 had a `5.09pt` overfull hbox inside `\texttt{...}`, and three places in `paper/main.tex` read `$0/2{,}000$` instead of `$0/1{,}900$` (matching `docs/MEGA_ATLAS_CROSSWALK.md`).
   - **Fix:** Rewrapped line 564–568 cleanly and synced all denominators to `$0/1{,}900$`; Tectonic compiles `11` balanced pages with **0.00 pt overfull hboxes**.
6. **`V11-CON-01` (Stale `15` Headline Count Across Docs & Auditor):** Upgrading from 15 → 17 headline theorems could leave stale `15` counts in docs.
   - **Fix:** Updated `scripts/audit_repo_consistency.py` to flag stale `14` or `15` headline/Palomar theorem counts and synced all documentation, `blueprint/index.html`, and `submission/` artifacts.
