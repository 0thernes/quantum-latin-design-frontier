<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Frequently Asked Questions (FAQ)

### 1. Are all results in this paper peer reviewed?
**No.** This work is an independent research preprint (AI-assisted under human direction),
explicitly labeled as not peer reviewed. Instead of asking readers to take claims on faith,
every headline theorem is machine-checked across 6 independent Lean 4.35.0 kernels and
cross-checked by 9 independent native, symbolic, and SAT/DRAT verification engines.

### 2. Why did you avoid Mathlib in the Lean 4 proof suite?
Avoiding Mathlib keeps the trusted base tiny, eliminates multi-gigabyte dependency downloads,
allows clean cold compilation in ~70 seconds, and ensures fast, deterministic replay across
all 6 Palomar kernels (`lean`, `leanchecker`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`).
See [`docs/adr/0001-zero-mathlib-starfield.md`](adr/0001-zero-mathlib-starfield.md).

### 3. Does your `StarField K` formalization cover the complex numbers `ℂ`?
Yes. Any theorem proved over an arbitrary commutative `StarField K` satisfying explicit
algebraic equations (e.g., `I² = -1, star I = -I`, `s5² = 5, star s5 = s5`) specializes
immediately to `ℂ` with standard complex conjugation. Moreover, `lean/NonVacuity.lean`
constructs exact algebraic subfields of `ℂ` (`ℚ`, `ℚ(i)`, `ℚ(√(-3))`, `ℚ(√(-7))`,
`ℚ(√(-23))`, `ℚ(√5)`, `ℚ(√5, √6, i)`, `ℚ(√5, b, a, i)`) inside Lean itself, proving non-vacuity constructively.

### 4. What exactly is machine-checked in Lean vs. checked by DRAT/Python?
See [`CLAIMS.md`](../CLAIMS.md) for the strict 4-tier epistemic boundary table separating:
(1) Lean 4.35.0 6-kernel theorems, (2) CaDiCaL + Safe Rust DRAT UNSAT proofs,
(3) Symbolic/100-digit/Moonlab/Eshkol/QGTL/QRNG differential checks, and (4) Remaining open problems.

### 5. Why are Eshkol, Moonlab, QGTL, QRNG, NASM, C11, C++20, Zig, and Rust all included?
Each engine serves a distinct, non-redundant mathematical role:
- **Eshkol AD** discovered the exact rational parameterization of our `ℤ_7`-cyclic `MCISQLS(7)` curve (`3a²+b²+c²=1, (a-b)c=a(a+b)`).
- **Moonlab (`libquantumsim`)** simulates the literal 9-qubit tripartite Choi/QLS state of `MCISQLS(8)` (`8 = 2³`), verifying 1-uniformity (`S(A)=S(B)=S(C)=3.0` bits).
- **QGTL** computes the projective Fubini-Study metric `g_tt(t) = 4/(2t² - t + 1)²` and geodesic arc length `4π/√7`.
- **QRNG** runs a CHSH Bell-certified statistical generator (`S > 2.8`) driving 10,000 adversarial mutations against `MCISQLS(7)`.
- **x86-64 NASM ASM, C11, C++20, Zig 128-bit, and Safe Rust** provide independent exact-arithmetic differential oracles across five distinct toolchains, plus an independent `#![forbid(unsafe_code)]` Rust RUP/RAT DRAT checker.
