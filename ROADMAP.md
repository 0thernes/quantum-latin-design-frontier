<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Roadmap

## Completed in v1.0.0

- **Chain Link 1 (`arXiv:2607.19969v2` Table 6):** 101/101 remaining open QLS cardinality cases closed (`v = 7, 9, 11, 23`), establishing `Spec(QLS(v)) = [v, v^2] \ {v + 1}` for all `v >= 6`.
- **Chain Link 2 (`arXiv:2609.24653v1`):** `n ≡ 2 (mod 4)` barrier broken via exact `MCISQLS(7)` genus-0 rational curve (`g_tt = 4/(2t^2 - t + 1)^2`, `L = 4π/√7`), `MCISQLS(8)` in `(1/6)ℤ[i,√5,√6]` (9-qubit `S = 3` bits), `MCISQLS(9)` Golden-Ratio crystal in `(1/6)ℤ[√5]`, and universal parity-free multiplicative closure.
- **Chain Link 3 (`arXiv:2609.29070v1`):** Infinite `ℤ_{2k}` obstruction, Lean + CaDiCaL/Rust DRAT UNSAT horizon across all abelian groups of order `≤ 8`, and optimal exact Construction 3.2 witnesses on `𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11`.
- **Verification Stack:** Lean 4.35.0 6-kernel (`lake comparator --paranoid`) over 15 headline theorems, Eshkol AD, Moonlab 9-qubit, QGTL, QRNG CHSH, NASM ASM + C11, C++20, Zig 128-bit, Safe Rust DRAT checker, SymPy/100-digit mpmath, AMS-LaTeX zero-overfull PDF, and interactive `/blueprint/`.

## Future Directions (v1.1+)

1. **Direct Lean Formalization of Cardinality Surjectivity for All Bridge Instances:** Upgrade the arithmetic bridge spectrum cover (`Stmt_Spectrum_All101`) to carry constructive concrete `D_5(11)`/`D_5(20)` `StarField` non-vacuity witnesses inside `NonVacuity.lean` via cyclotomic field tower `ℚ(ζ_5, i)` (currently proved universally over arbitrary `StarField K` in Lean and verified at 80-digit mpmath / SymPy in Python).
2. **Primitive Prime `MCISQLS(p)` Crystals for `p = 11, 13, 17`:** Generalize the `ℤ_p` involution crystal ansatz beyond `n ∈ {7, 8, 9}` and the multiplicative closure semigroup `⟨7, 8, 9, 4k+2⟩`.
3. **Non-Abelian Groups for `MCOQLS` Construction 3.2:** Extend the DRAT/Lean analysis beyond finite abelian groups to `S_3, D_4, Q_8, A_4, D_5`.
4. **LRAT Kernel-Verified Import:** Import the CaDiCaL UNSAT certificates for `ℤ_7, ℤ_2 × ℤ_4, ℤ_2^3` directly into Lean via a verified RUP/LRAT kernel checker.
