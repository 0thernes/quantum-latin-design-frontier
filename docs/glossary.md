<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Glossary & Finding-Class Taxonomy (`docs/glossary.md`)

## 1. Mathematical & Formal Verification Terms

| Term | Definition |
| --- | --- |
| **QLS(`v`)** | **Quantum Latin Square** of order `v`: a `v × v` array of unit vectors in `ℂ^v` whose rows and columns each form an orthonormal basis (Musto & Vicary 2016). |
| **Cardinality `c`** | Number of distinct **projective rays** (equivalence classes under multiplication by unit-modulus scalars `e^{iθ}`) appearing in a `QLS(v)`. Always `v ≤ c ≤ v²` and `c ≠ v + 1`. |
| **Punctured Array `D_n(c)`** | An `n × n` array in `ℂ^{n-1}` with empty diagonal whose off-diagonal entries in every row and column form an orthonormal basis of `ℂ^{n-1}`, spanning `c` projective rays. Diagonal extension yields a `QLS(n)` of cardinality `c + 1`. |
| **MCISQLS(`n`)** | **Maximal-Cardinality Idempotent Symmetric QLS** of order `n`: symmetric (`Q_{ij} = Q_{ji}`), idempotent (`Q_{ii} = |i⟩`), achieving the maximum possible cardinality `n(n+1)/2`. |
| **MCOQLS(`n`)** | **Mutually Commuting/Orthogonal QLS** pair of order `n` constructed via full-rank graph factorizations `Γ(θ)` and group automorphisms `η` on a finite group `G` (`arXiv:2609.29070v1`, Construction 3.2). |
| **Fubini–Study Metric `g_{tt}`** | Riemannian pullback metric on complex projective space `ℂP^{d-1}` measuring infinitesimal quantum state distinguishability along a 1-parameter family `|ψ(t)⟩`: `g_{tt} = ⟨∂_t ψ|∂_t ψ⟩ - |⟨ψ|∂_t ψ⟩|²`. |
| **Berry Connection `A_t`** | Geometric U(1) gauge potential `A_t = i⟨ψ(t)|∂_t ψ(t)⟩`; identically zero on our rational 1-parameter `ℤ_7`-cyclic `MCISQLS(7)` curve (`3a²+b²+c²=1, (a-b)c=a(a+b)`). |
| **1-Uniform State / AME** | A multipartite pure quantum state whose every single-party reduced density matrix is maximally mixed (`S(A) = S(B) = S(C) = log₂ 8 = 3` bits for our 9-qubit `MCISQLS(8)` state). |
| **StarField (`K`)** | Zero-Mathlib Lean 4 algebraic typeclass capturing a commutative field equipped with an involutive ring automorphism `star` (complex conjugation or identity), enabling exact proof checking without floating-point arithmetic. |
| **Palomar 6-Kernel Comparator** | Lean 4.35.0 verification protocol checking that `Solution` proves `Challenge` verbatim across 6 independent type-checking kernels (`lean`, `leanchecker`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) with only `[propext, Classical.choice, Quot.sound]`. |
| **DRAT Certificate** | **Deletion Resolution Asymmetric Tautology** machine-checkable proof of Boolean unsatisfiability (UNSAT) emitted by CaDiCaL 1.9.5 and independently verified by our Safe Rust `#![forbid(unsafe_code)]` RUP/RAT checker. |

## 2. Build Standard v1.2.0 Finding Classes (Hard Rule R7)

Every defect logged in [`docs/HARDENING_LOG.md`](HARDENING_LOG.md) and every GitHub issue label in [`.github/labels.tsv`](../.github/labels.tsv) uses one of these exact ten mutually exclusive classes:

| Class | Meaning |
| --- | --- |
| bug | Code does something different from its spec or intent (a defect in program logic) |
| error | Wrong number, claim, doc, config, version, build or command |
| issue | Works and is not wrong, but is unclear, inconsistent, fragile or hard to maintain |
| problem | External obstacle (network, account, toolchain) blocks progress |
| concern | Risk that has not caused harm yet (security, cost, legal, reliability) |
| dilemma | Trade-off between valid options; the owner decides |
| conflict | Two requirements or rules contradict each other |
| gap | Something required or expected is missing; nothing present is wrong |
| hole | Missing check or safeguard, so a defect could pass unnoticed |
| blindspot | A user, platform, failure mode or assumption nobody has examined yet |
