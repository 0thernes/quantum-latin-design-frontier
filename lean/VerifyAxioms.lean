-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

module

public import Solution
public import NonVacuity
public import AdversarialTests

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom dependencies of every headline theorem in `Solution` and
every non-vacuity / adversarial witness. Every theorem must depend ONLY on Lean's
standard foundational axioms `[propext, Classical.choice, Quot.sound]` (a subset
thereof), with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, and ZERO custom axioms.
-/

#print axioms Solution.theorem_qls23_card_528
#print axioms Solution.theorem_qls7_card_41
#print axioms Solution.theorem_qls7_card_45
#print axioms Solution.theorem_d5_card_11
#print axioms Solution.theorem_d5_card_20
#print axioms Solution.theorem_qls7_real_o4_and_comp34
#print axioms Solution.theorem_bridge_isQLS
#print axioms Solution.theorem_spectrum_all_101
#print axioms Solution.theorem_mcisqls_7_family
#print axioms Solution.theorem_mcisqls_7_ratK
#print axioms Solution.theorem_mcisqls_7_genus0_curve
#print axioms Solution.theorem_mcisqls_8_complex
#print axioms Solution.theorem_mcisqls_9_golden
#print axioms Solution.theorem_mcisqls_multiplicative_closure
#print axioms Solution.theorem_mcoqls_obstructions_and_witnesses
#print axioms Solution.theorem_mcisqls_11_flat
#print axioms Solution.theorem_mcoqls_nonabelian_frontier
#print axioms NonVacuity.nonvacuity_qls23_card_528
#print axioms NonVacuity.nonvacuity_qls7_card_41
#print axioms NonVacuity.nonvacuity_qls7_card_45
#print axioms NonVacuity.nonvacuity_d5_card_11
#print axioms NonVacuity.nonvacuity_mcisqls_7_ratK
#print axioms NonVacuity.nonvacuity_mcisqls_8_complex
#print axioms NonVacuity.nonvacuity_mcisqls_9_golden
#print axioms NonVacuity.nonvacuity_qls4_c16
#print axioms AdversarialTests.adversarial_qls2_no_card_3
#print axioms AdversarialTests.adversarial_m7_broken_sign_not_onb
#print axioms AdversarialTests.adversarial_c32_z2_unsat
