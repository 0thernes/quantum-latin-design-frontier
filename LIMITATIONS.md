<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations and Open Questions (`LIMITATIONS.md`)

In accordance with Defensible Independent AI Research Playbook v1.3, we explicitly list
every scope boundary, limitation, and remaining open question of this work:

1. **Not Peer Reviewed (AI-Assisted Preprint):** This repository accompanies an independent
   research preprint produced under human direction with AI assistance. All mathematical
   trust rests on reproducible machine verification rather than journal refereeing.
2. **Concrete Lean `NonVacuity` Instances for Cyclotomic `D_5(11)` and `D_5(20)`:**
   While `theorem_d5_card_11` and `theorem_d5_card_20` are 6-kernel verified over ANY
   `StarField K` containing the stated algebraic elements (`ζ_5, a, b` and `I, ζ_5, h, hd`),
   explicit finite-extension `StarField` towers inhabiting `D_5(11)` and `D_5(20)` inside
   `NonVacuity.lean` are deferred to v1.1. Concrete `ℂ` inhabitation is currently verified
   symbolically in SymPy (`D_5(11)`) and to 80-digit `mpmath` precision (`D_5(20)`, residual `< 10⁻⁵⁰`).
3. **Bridge Spectrum Assembly (`theorem_spectrum_all_101`):**
   The Lean proof suite verifies: (i) the general `(k+1, k)` bridge `theorem_bridge_isQLS`
   and cardinality additivity `bridgeQLS_card_additive`, (ii) every new primitive crystal
   (`B_23`, `B_7`, `P_7(1)`, `D_5(11)`, `D_5(20)`, `Real O(4)`, `comp(3,4)`, `QLS(4)`), and
   (iii) the exact arithmetic closure of all 101 Table 6 cases. Linking every previously published
   literature base cardinality (e.g., `Spec(QLS(5))` and `D_6` from `arXiv:2607.19969v2` and
   `QLS(6)` `c = 29` from `arXiv:2608.12607v1`) as an explicit constructive `Vec K v` inside Lean is outside v1.0 scope
   and explicitly cited from those upstream preprints.
4. **DRAT vs. Lean Kernel Boundary for `MCOQLS` Orders 7 and 8:**
   Obstructions for `ℤ_{2k}`, `ℤ_3`, `ℤ_2 × ℤ_2`, `ℤ_5` and witnesses for `𝔽_9`, `ℤ_11` are
   proved inside all 6 Lean kernels. Obstructions for `ℤ_7`, `ℤ_2 × ℤ_4`, and `ℤ_2³` are
   certified by CaDiCaL 1.9.5 DRAT proofs verified by our independent `#![forbid(unsafe_code)]`
   Rust RUP/RAT checker (not yet replayed inside Lean via LRAT).
5. **Remaining Open Orders for `MCISQLS(n)`:**
   Our three crystals (`n = 7, 8, 9`) plus universal multiplicative closure generate an infinite
   family across ALL residue classes `n mod 4 ∈ {0, 1, 2, 3}` (e.g. `49, 56, 63, 64, 72, 81, ...`),
   breaking the `n ≡ 2 (mod 4)` barrier completely. However, existence of `MCISQLS(n)` for
   primitive primes `p ≥ 11` (`p = 11, 13, 17, 19, ...`) and arbitrary odd integers not divisible
   by `7, 8, 9` or `4k + 2` remains open.
6. **Non-Abelian Groups in `MCOQLS` Construction 3.2:**
   Our exhaustive obstruction analysis for order `≤ 8` covers all finite abelian groups; non-abelian
   groups (`S_3, D_4, Q_8`) are not included in the DRAT certificate table.
7. **Windows `lake comparator` Sandbox Flag:**
   On Windows hosts (where Linux `bwrap` namespaces do not exist), local replay uses
   `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox`.
   Full bubblewrap-sandboxed 6-kernel replay (`lake comparator --config comparator.json --paranoid`)
   runs automatically on Ubuntu Linux in `.github/workflows/ci.yml`.
