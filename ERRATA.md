<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Errata and Corrections Log

This file records every post-release mathematical, formalization, computational, or
typographical correction to **Quantum Latin Design Frontier (`v1.1.0`)**.

- **v1.1.0 Palomar Review Editorial & Mathematical Remediation (2026-12-05):**
  1. **Coefficient-Field Correction for `D_5(11)` (`paper/main.tex` Section 3.2, Remark 3.2; `theorem_d5_card_11`):**
     An earlier draft loosely placed the displayed `D_5(11)` construction inside `ℚ(ζ_5)`.
     Under ordinary complex conjugation, any self-conjugate `b ∈ ℚ(ζ_5)` lies in the maximal
     real subfield `ℚ(ζ_5)^+ = ℚ(√5)`, where every square has nonnegative field norm
     `N_{ℚ(√5)/ℚ}(b²) ≥ 0`. However, `2a² + b² = 1` and `a² = b²(z + z⁴)` with
     `z + z⁴ = (-1 ± √5)/2` force `b² = ±1/√5`, whose norm from `ℚ(√5)` to `ℚ` is `-1/5 < 0`.
     Consequently `b ∉ ℚ(ζ_5)`: `ζ_5 = e^{2πi/5}` supplies the cyclotomic phase, while the real
     amplitudes `b = 5^{-1/4}` and `a = √((5 - √5)/10) = 1/(2 sin(2π/5))` lie in the real
     degree-8 subfield `ℚ(√5, 5^{-1/4}, a) ⊂ ℝ`, giving the degree-16 composite coefficient
     field `ℚ(ζ_5, a, b) = ℚ(ζ_5, 5^{-1/4}, i) = ℚ(√5, b, a, i) ⊂ ℂ` matching Lean's
     `NonVacuity.Q5baI` (the Lean proofs themselves were unaffected and already constructed `Q5baI`).
  2. **Bridge Formula Layout (`paper/main.tex` Section 3.1, Eq. (3.2); `theorem_bridge_isQLS`):**
     Replaced a mismatched piecewise formula in the manuscript with Lean's exact
     `QLDF.QuantumLatin.bridgeQLS` block layout (`C` in upper-left `k × k` block in `V₂`,
     truncated `A`/`B` in rectangular blocks in `V₁`, matched `A(k, c-k)` on lower-right
     diagonal in `V₁`, punctured `D` off-diagonal in lower-right `V₂`) and explicitly stated
     the entrywise phase-matching condition `B(i, k) = φ_i A(k, i)` (`φ_i^* φ_i = 1`).
  3. **Order-23 Björck `B_23` Second Factor (`paper/main.tex` Section 1 & 3.2; `python/qldf/oracle.py`; `theorem_qls23_card_528`):**
     Corrected `Φ(B_23, π B_23^*)` in the manuscript and Python oracle to match Lean's exact
     compared definition `QLDF.SpectrumHadamard.qls23`, which uses the **unstarred** entrywise
     second factor `B_23(σ(r), j)` with `σ = (1 2)`.
  4. **`D_5(20)` Hypotheses & 20-Distinct-Ray Witness (`paper/main.tex`, `python/qldf/oracle.py`, `tests/test_qldf.py`; `theorem_d5_card_20`):**
     Explicitly documented the inverse-DFT phase-shift input hypotheses on `(h, hd)` and the
     fact that Lean's `IsPuncturedArray` theorem alone admits degenerate 4-ray solutions
     (`h ≡ 1, hd ≡ z⁴`), and added an explicit closed-form complex radical witness
     `h = (1, q_g q_a, i q_a q_b, q_g q_b)` verified exactly over `ℚ` (`|⟨u|v⟩|² ∈ {0, 1/3}`
     across all 190 pairs, proving 20 distinct rays outside Lean) plus 100-digit `mpmath` checks.
  5. **Real `O(4)` & `comp(3,4)` Input Conditions (`theorem_qls7_real_o4_and_comp34`), Order-7 `MCISQLS(7)` Scope / Exclusions (`t ∉ {0, 1, -1}`, abstract field hypotheses, external genus-0 remark), and `Heis(𝔽_3)` Priority Clarification:**
     Explicitly documented the `realO4_V` balance equation `(r₀²)c₃² + (r₁²)c₁² = (r₀²)s₃² + (r₁²)s₁²`,
     corrected `P_4 = diag(1, I, -1, -I, 1)` and documented `comp34QLS7`'s ONB input hypotheses,
     scoped `MCISQLS(7)` strictly to the `ℤ_7`-cyclic `groupTensor` family, and removed priority
     claims for the `Heis(𝔽_3)` witness (stating that priority relative to prior literature on
     non-abelian orthomorphisms / equivalent formulations is unknown).
- **v1.0.0 (2026-11-27):** Initial frozen release. All defects discovered during pre-release
  hardening Cycles 1–3 are documented in [`docs/HARDENING_LOG.md`](docs/HARDENING_LOG.md).

If you find an error, please open an issue or email `0_0@0thernes.art`. Confirmed findings
will be logged here with exact commit SHAs and affected theorem/section identifiers.
