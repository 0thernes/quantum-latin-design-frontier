<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# System Architecture

## Verification Defense-in-Depth Architecture

This repository implements a five-layer, cross-language verification architecture for
three linked open frontiers in Quantum Combinatorial Design Theory:

```text
+-----------------------------------------------------------------------------+
| LAYER 1: FORMAL PROOF CORE (Lean 4.35.0, Zero Mathlib, 17 Headline Thms)    |
|  QLDF/Algebra.lean -> QuantumLatin.lean -> {MCISQLSCrystals, MCOQLS,        |
|  SpectrumHadamard, SpectrumClosures} -> Challenge/Solution -> 6 Kernels     |
|  (lean, leanchecker --paranoid, lean4lean, nanoda_bin, con-leche, con-ron)  |
|  + NonVacuity.lean (8 concrete algebraic StarFields) + AdversarialTests     |
+-----------------------------------------------------------------------------+
                                      |
                                      v
+-----------------------------------------------------------------------------+
| LAYER 2: TSOTCHKE SCIENTIFIC ENGINES                                        |
|  * Eshkol v1.3.6-evolve AD: genus-0 curve tangent flatness & metric         |
|  * Moonlab (libquantumsim): 9-qubit MCISQLS(8) tripartite entropy S = 3 bit |
|  * QGTL: Fubini-Study g_tt = 4/(2t^2-t+1)^2, Berry A_t = 0, L = 4pi/sqrt(7) |
|  * QRNG: CHSH Bell witness (S > 2.8) + 10,000-mutant adversarial fuzzer     |
+-----------------------------------------------------------------------------+
                                      |
                                      v
+-----------------------------------------------------------------------------+
| LAYER 3: POLYGLOT EXACT INTEGER / ALGEBRAIC DIFFERENTIAL ORACLES            |
|  * x86-64 NASM Assembly (Win64 + SysV ELF64 dual ABI) + C11 (7 exact checks)|
|  * C++20 Ring8 Z[i,sqrt(5),sqrt(6)] & Gaussian Z[i] verifier                |
|  * Zig 128-bit exact integer/quadratic verifier + unit tests                |
|  * Safe Rust (#![forbid(unsafe_code)]) oracle + RUP/RAT DRAT proof checker  |
+-----------------------------------------------------------------------------+
                                      |
                                      v
+-----------------------------------------------------------------------------+
| LAYER 4: SYMBOLIC, 100-DIGIT & SAT/DRAT PIPELINE (Python 3.12)              |
|  * SymPy + Fraction + 100-digit mpmath oracle (python/qldf/oracle.py)       |
|  * CaDiCaL 1.9.5 CNF/DRAT UNSAT exporter (scripts/export_drat.py)           |
|  * Pytest + Hypothesis property tests + Okabe-Ito vector PDF figures        |
+-----------------------------------------------------------------------------+
                                      |
                                      v
+-----------------------------------------------------------------------------+
| LAYER 5: SCHOLARLY PUBLICATION & CRYPTOGRAPHIC PROVENANCE                   |
|  * AMS-LaTeX zero-overfull PDF (paper/main.tex -> dist/*.pdf + tarball)     |
|  * Live citation/retraction audit + verbatim README axiom checker           |
|  * Interactive WCAG AA /blueprint/ + SHA-256 + DigiCert RFC 3161 + OTS      |
+-----------------------------------------------------------------------------+
```

## Module Dependency Graph (`lean/`)

1. `QLDF.Algebra` — zero-import `StarRing`, `StarField`, `finSum`, `RatK`.
2. `QLDF.QuantumLatin` — literal definitions (`IsQLS`, `RayEq`, `HasCardinality`, `IsMCQLS`, `IsMCISQLS`, `IsPuncturedArray`) and core structural theorems (`phiHadamard_isQLS`, `diagExt_isQLS`, `bridgeQLS_isQLS`, `cyclicSchurPunctured_isPunctured`, `blockTensorMCISQLS_core`).
3. `QLDF.MCISQLSCrystals` — `groupTensor_isMCISQLS`, `mcisqls_7_family`, `mcisqls_7_rational`, `mcisqls_7_ratK`, `mcisqls_7_genus0_curve`, `mcisqls_8_complex`, `mcisqls_9_golden`, `mcisqls_11_flat`, `blockTensorMCISQLS_isMCISQLS`.
4. `QLDF.MCOQLS` — `FinGroup`, `IsTwoSidedGroup`, `IsConstruction32Pair`, `aut_isOrthomorphism_iff_fpf`, `zmod_even_no_orthomorphism`, `c32_unsat_zmod_even`, `c32_unsat_z3`, `c32_unsat_z2xz2`, `c32_unsat_z5`, `c32_sat_z3xz3`, `c32_sat_z11`, `c32_unsat_{s3,d4,q8,d5,a4,d6,dic3,f21}`, `c32_sat_heis3`.
5. `QLDF.SpectrumHadamard` — `qls23_card_528`, `qls7_card_41`, `qls7_card_45`, `qls4_c4`, `qls4_c16`, `d4_c5`.
6. `QLDF.SpectrumClosures` — `d5_c11_isPunctured`, `d5_c20_hankel_isPunctured`, `realO4_V_isONB`, `comp34QLS7_isQLS`, `bridgeQLS_card_additive`, `spectrum_closure_v7_all_19`, `spectrum_closure_v9_all_13`, `spectrum_closure_v11_all_68`, `newly_closed_count_101`.
7. `Challenge` / `Solution` / `PalomarChallenge` / `PalomarSolution` — Palomar 6-kernel statement/solution boundary.
8. `NonVacuity` & `AdversarialTests` & `VerifyAxioms` — constructive field witnesses, mutation/boundary kills, and axiom auditing.
