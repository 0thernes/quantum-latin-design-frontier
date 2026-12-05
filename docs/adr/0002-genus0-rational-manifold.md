<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0002: Elevation of Eshkol-Discovered Genus-0 Rational `MCISQLS(7)` Curve to Headline Theorem

- **Status:** Accepted (2026-11-27)
- **Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`)

## Context

While probing the 1-parameter algebraic curve `3a² + b² + c² = 1`, `(a - b)c = a(a + b)`
(`abc ≠ 0`) inside the specified `ℤ_7`-cyclic `groupTensor` `MCISQLS(7)` ansatz `matM7(a, b, c)`
using Eshkol v1.3.6-evolve forward-mode automatic differentiation (`eshkol/mcisqls7_manifold.esk`)
to verify tangent orthonormality, the unnormalized norm squared along `a = t, b = 1, c = t(t+1)/(t-1)`
simplified identically to an exact rational square:
`3t² + 1 + (t(t+1)/(t-1))² = ((2t² - t + 1) / (t - 1))²`.

## Decision

Promote this rational 1-parameter parameterization
`(a(t), b(t), c(t)) = (t(t - 1), t - 1, t(t + 1)) / (2t² - t + 1)`
(requiring `star t = t` and `t, t - 1, t + 1, 2t² - t + 1 ≠ 0` over an abstract `StarField K`,
and excluding `t ∈ {0, 1, -1}` over `ℚ`) to a first-class 6-kernel machine-verified theorem
(`Solution.theorem_mcisqls_7_genus0_curve` in `lean/QLDF/MCISQLSCrystals.lean`) and compute
its exact projective Fubini-Study quantum geometric tensor (`g_tt(t) = 4/(2t² - t + 1)²`,
Berry connection `A_t ≡ 0`, geodesic arc length `L = 4π/√7`) across Eshkol AD, QGTL
(`native/c/qgtl_manifold.c`), and SymPy/100-digit `mpmath` (`python/qldf/oracle.py`).
The genus-0 classification of the two antipodal components `2a² - ab + b² = ±(a - b)` via
birational inverse `t = a/b` is noted as an external algebraic-geometry remark outside Lean.

## Consequences

- Proves not only that a single rational `MCISQLS(7)` exists (`t = 2 ⇒ (2/7, 1/7, 6/7)`),
  but that **infinitely many exact rational `MCISQLS(7)` crystals** parameterize this
  `ℤ_7`-cyclic `matM7` subfamily cleanly over `ℚ` (for every `t ∈ ℚ \ {0, 1, -1}`),
  demonstrating genuine scientific discovery directly aided by exact dual-number AD.
