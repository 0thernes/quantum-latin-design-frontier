module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar 6-Kernel Comparator Solution (`PalomarSolution.lean`)

Exports all 17 headline theorems matching `PalomarChallenge.lean` verbatim with zero `sorry`.
-/

namespace Palomar

open Challenge

@[expose] public section

theorem theorem_qls23_card_528 : Stmt_QLS23_Card528 := Solution.theorem_qls23_card_528
theorem theorem_qls7_card_41 : Stmt_QLS7_Card41 := Solution.theorem_qls7_card_41
theorem theorem_qls7_card_45 : Stmt_QLS7_Card45 := Solution.theorem_qls7_card_45
theorem theorem_d5_card_11 : Stmt_D5_Card11 := Solution.theorem_d5_card_11
theorem theorem_d5_card_20 : Stmt_D5_Card20 := Solution.theorem_d5_card_20
theorem theorem_qls7_real_o4_and_comp34 : Stmt_QLS7_RealO4_And_Comp34 := Solution.theorem_qls7_real_o4_and_comp34
theorem theorem_bridge_isQLS : Stmt_Bridge_IsQLS := Solution.theorem_bridge_isQLS
theorem theorem_spectrum_all_101 : Stmt_Spectrum_All101 := Solution.theorem_spectrum_all_101
theorem theorem_mcisqls_7_family : Stmt_MCISQLS_7_Family := Solution.theorem_mcisqls_7_family
theorem theorem_mcisqls_7_ratK : Stmt_MCISQLS_7_RatK := Solution.theorem_mcisqls_7_ratK
theorem theorem_mcisqls_7_genus0_curve : Stmt_MCISQLS_7_Genus0_Curve := Solution.theorem_mcisqls_7_genus0_curve
theorem theorem_mcisqls_8_complex : Stmt_MCISQLS_8_Complex := Solution.theorem_mcisqls_8_complex
theorem theorem_mcisqls_9_golden : Stmt_MCISQLS_9_Golden := Solution.theorem_mcisqls_9_golden
theorem theorem_mcisqls_multiplicative_closure : Stmt_MCISQLS_MultiplicativeClosure := Solution.theorem_mcisqls_multiplicative_closure
theorem theorem_mcoqls_obstructions_and_witnesses : Stmt_MCOQLS_Obstructions_And_Witnesses := Solution.theorem_mcoqls_obstructions_and_witnesses
theorem theorem_mcisqls_11_flat : Stmt_MCISQLS_11_Flat := Solution.theorem_mcisqls_11_flat
theorem theorem_mcoqls_nonabelian_frontier : Stmt_MCOQLS_NonAbelian_Frontier := Solution.theorem_mcoqls_nonabelian_frontier

end

end Palomar
