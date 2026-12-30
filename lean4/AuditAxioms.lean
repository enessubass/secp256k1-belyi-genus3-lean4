/-
  AuditAxioms.lean
  ================
  Kernel axiom audit for all 39 theorems across BelyiAmicableCore and FermatImpossibility.
  CI verifies zero occurrences of `sorryAx`, `ofReduceBool` (native_decide), or custom axioms.
-/
import BelyiAmicableCore
import FermatImpossibility

-- BelyiAmicableCore (27 theorems)
#print axioms Secp256k1BelyiCore.eisenstein_norm_P
#print axioms Secp256k1BelyiCore.eisenstein_norm_N
#print axioms Secp256k1BelyiCore.secp_mod12
#print axioms Secp256k1BelyiCore.mirror_mod12
#print axioms Secp256k1BelyiCore.beta1_cubic_unit
#print axioms Secp256k1BelyiCore.lam1_cubic_unit
#print axioms Secp256k1BelyiCore.pi_kills_beta1
#print axioms Secp256k1BelyiCore.varpi_kills_lam1
#print axioms Secp256k1BelyiCore.belyi_s3_cubic_discriminant
#print axioms Secp256k1BelyiCore.semaev_f4_mordell_leading_block
#print axioms Secp256k1BelyiCore.genus3_G_lift_exact
#print axioms Secp256k1BelyiCore.genus3_A2_order_div_by_3
#print axioms Secp256k1BelyiCore.belyi_pole_period2_ua
#print axioms Secp256k1BelyiCore.belyi_pole_period2_ub
#print axioms Secp256k1BelyiCore.belyi_Ls3_swap_ab
#print axioms Secp256k1BelyiCore.belyi_Ls3_swap_ba
#print axioms Secp256k1BelyiCore.belyi_L2_swap_ab
#print axioms Secp256k1BelyiCore.belyi_L2_swap_ba
#print axioms Secp256k1BelyiCore.gcd_k_3_cases
#print axioms Secp256k1BelyiCore.riemann_hurwitz_div2_exact
#print axioms Secp256k1BelyiCore.riemann_hurwitz_genus_nondiv3
#print axioms Secp256k1BelyiCore.riemann_hurwitz_genus_div3
#print axioms Secp256k1BelyiCore.riemann_hurwitz_exact_equation
#print axioms Secp256k1BelyiCore.semaev_f3_sym12
#print axioms Secp256k1BelyiCore.semaev_f3_sym23
#print axioms Secp256k1BelyiCore.semaev_f3_mu3_equivariant_universal
#print axioms Secp256k1BelyiCore.semaev_f4_exact_18terms

-- FermatImpossibility (12 theorems)
#print axioms FermatImpossibility.iter_strict_decrease
#print axioms FermatImpossibility.no_strict_descent_on_cycle
#print axioms FermatImpossibility.no_strict_descent_along_orbit
#print axioms FermatImpossibility.no_parity_from_symmetric_coord
#print axioms FermatImpossibility.coprime_pow_right
#print axioms FermatImpossibility.padic_formal_group_blindness
#print axioms FermatImpossibility.padic_arbitrary_lift_depends_only_on_error
#print axioms FermatImpossibility.secp256k1_N_odd
#print axioms FermatImpossibility.secp256k1_N_ge_3
#print axioms FermatImpossibility.secp256k1_coprime_NP
#print axioms FermatImpossibility.secp256k1_no_x_parity
#print axioms FermatImpossibility.secp256k1_padic_blindness_all_precisions
#print axioms FermatImpossibility.diffSum_telescopes
#print axioms FermatImpossibility.cycle_zero_average_drift
#print axioms FermatImpossibility.secp256k1_coprime_N_A2
#print axioms FermatImpossibility.secp256k1_A2_kills_N_torsion
#print axioms FermatImpossibility.semaev_coppersmith_gap
