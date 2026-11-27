<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0001: Zero-Mathlib Generic `StarField` Formalization Architecture

- **Status:** Accepted (2026-11-27)
- **Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`)

## Context

Formalizing 2026 quantum combinatorial designs (`QLS`, `MCISQLS`, `MCOQLS`) requires
complex/algebraic inner-product spaces over `ℚ`, `ℚ(i)`, `ℚ(√(-3))`, `ℚ(√(-7))`,
`ℚ(√(-23))`, `ℚ(√5)`, `ℚ(ζ_5)`, and `ℚ(√5, √6, i)`. Importing full Mathlib adds
>2 GB of `.olean` dependencies, slow 6-kernel replay times, and massive transitive
trusted codebases that can complicate Palomar 6-kernel (`lean`, `leanchecker`,
`lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) checks.

## Decision

Define a minimal, self-contained, zero-Mathlib `StarRing` and `StarField` hierarchy
in `lean/QLDF/Algebra.lean` together with an exact constructive rational field `RatK`
(`ℚ` as a `Quotient` over `Int × {d : Int // d ≠ 0}`) and a generic quadratic extension
functor `QuadK K d conjNeg` in `lean/NonVacuity.lean`.

## Consequences

- **Positive:**
  1. Every theorem holds universally over ANY commutative `StarField K` satisfying the
     stated algebraic equations (including `ℂ` as an immediate specialization), while
     `NonVacuity.lean` proves every hypothesis bundle is constructively inhabited by
     explicit exact algebraic number fields (`ℚ`, `ℚ(i)`, `ℚ(√(-3))`, `ℚ(√(-7))`,
     `ℚ(√(-23))`, `ℚ(√5)`, `ℚ(√5, √6, i)`).
  2. Zero external Lean packages (`lake-manifest.json` has zero third-party deps),
     fast cold builds (~70 s), and 100% compatibility with all 6 independent kernels.
  3. Axioms are auditable down to the bare Lean core: strictly `[propext, Classical.choice, Quot.sound]`.
- **Negative:**
  - Elementary ring normalization lemmas (`mul_four_swap`, `add_four_swap`, `finSum_split`)
    must be proved manually without `ring` or `linarith`. This trade-off yields smaller,
    transparent proof terms that verify rapidly in `nanoda_bin`, `con-leche`, and `con-ron`.
