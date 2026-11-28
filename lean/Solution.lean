module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

/-!
# Verified Proof Solutions (`Solution.lean`)

Proves every statement in `Challenge.lean` with ZERO `sorry`, ZERO `admit`, ZERO custom axioms,
and ZERO Mathlib dependencies (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace Solution

open Challenge
open QLDF.Algebra
open QLDF.QuantumLatin
open QLDF.MCISQLSCrystals
open QLDF.MCOQLS
open QLDF.SpectrumHadamard
open QLDF.SpectrumClosures

@[expose] public section

theorem theorem_qls23_card_528 : Stmt_QLS23_Card528 :=
  fun hs hsne ha hq h5 h11 h23 => qls23_card_528 hs hsne ha hq h5 h11 h23

theorem theorem_qls7_card_41 : Stmt_QLS7_Card41 :=
  fun hs hsne ha hq h3 h7 => qls7_card_41 hs hsne ha hq h3 h7

theorem theorem_qls7_card_45 : Stmt_QLS7_Card45 :=
  fun hs hsne hw hc h2 h3 => qls7_card_45 hs hsne hw hc h2 h3

theorem theorem_d5_card_11 : Stmt_D5_Card11 :=
  fun z a b hz5 hzs hzc har hbr hab hn =>
    ⟨d5_c11_isPunctured z a b hz5 hzs hzc har hbr hab hn,
     qls5_c12_isQLS z a b hz5 hzs hzc har hbr hab hn⟩

theorem theorem_d5_card_20 : Stmt_D5_Card20 :=
  fun I z h4 hI2 hIs hz5 hzs h hd hh hhd hm =>
    d5_c20_hankel_isPunctured I z h4 hI2 hIs hz5 hzs h hd hh hhd hm

theorem theorem_qls7_real_o4_and_comp34 : Stmt_QLS7_RealO4_And_Comp34 :=
  ⟨fun c1 s1 c3 s3 r0 r1 hc1 hs1 hc3 hs3 hr0 hr1 hcs1 hcs3 hr hbal =>
     realO4_V_isONB c1 s1 c3 s3 r0 r1 hc1 hs1 hc3 hs3 hr0 hr1 hcs1 hcs3 hr hbal,
   fun I hI2 hIs v u a w2 w3 e f he hf hr3 hc3 hr4 hc4 =>
     comp34QLS7_isQLS I hI2 hIs v u a w2 w3 e f he hf hr3 hc3 hr4 hc4⟩

theorem theorem_bridge_isQLS : Stmt_Bridge_IsQLS :=
  fun hA hB hC hD ph hph halign => bridgeQLS_isQLS hA hB hC hD ph hph halign

theorem theorem_spectrum_all_101 : Stmt_Spectrum_All101 :=
  ⟨spectrum_closure_v7_all_19, spectrum_closure_v9_all_13, spectrum_closure_v11_all_68, newly_closed_count_101⟩

theorem theorem_mcisqls_7_family : Stmt_MCISQLS_7_Family :=
  fun a b c ha hb hc hane hbne hcne hn ho => mcisqls_7_family a b c ha hb hc hane hbne hcne hn ho

theorem theorem_mcisqls_7_ratK : Stmt_MCISQLS_7_RatK :=
  mcisqls_7_ratK

theorem theorem_mcisqls_7_genus0_curve : Stmt_MCISQLS_7_Genus0_Curve :=
  fun t htr ht0 ht1 htp1 hden => mcisqls_7_genus0_curve t htr ht0 ht1 htp1 hden

theorem theorem_mcisqls_8_complex : Stmt_MCISQLS_8_Complex :=
  fun I s5 s6 hI2 hIs hs5 hs5s hs6 hs6s h6 => mcisqls_8_complex I s5 s6 hI2 hIs hs5 hs5s hs6 hs6s h6

theorem theorem_mcisqls_9_golden : Stmt_MCISQLS_9_Golden :=
  fun s5 hs5 hs5s h6 => mcisqls_9_golden s5 hs5 hs5s h6

theorem theorem_mcisqls_multiplicative_closure : Stmt_MCISQLS_MultiplicativeClosure := by
  intro K _ n m hm A B C hA hB hC
  exact blockTensorMCISQLS_isMCISQLS hm hA hB hC

theorem theorem_mcoqls_obstructions_and_witnesses : Stmt_MCOQLS_Obstructions_And_Witnesses :=
  ⟨c32_unsat_zmod_even, c32_unsat_z3, c32_unsat_z2xz2, c32_unsat_z5, c32_sat_z3xz3, c32_sat_z11⟩

theorem theorem_mcisqls_11_flat : Stmt_MCISQLS_11_Flat :=
  ⟨fun h3 => mcisqls_11_flat h3, mcisqls_11_flat_ratK⟩

theorem theorem_mcoqls_nonabelian_frontier : Stmt_MCOQLS_NonAbelian_Frontier :=
  ⟨fun {_n} {_G} h2 {_η} hη => aut_isOrthomorphism_iff_fpf h2 hη,
   c32_unsat_s3, c32_unsat_d4, c32_unsat_q8, c32_unsat_d5,
   c32_unsat_a4, c32_unsat_d6, c32_unsat_dic3, c32_unsat_f21,
   heis3_nonabelian, c32_sat_heis3⟩

end

end Solution
