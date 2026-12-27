/-
  YMNative/Audit.lean
  Re-exports all main native Jaffe–Witten theorems and prints their Lean axioms
  to verify zero custom axioms and zero sorry.
-/

import YMNative.SpectrumGap
import YMNative.ReflectionPositivity
import YMNative.GaugeAndTriviality
import YMNative.ContinuumLimit
import YMNative.CurvatureRebound

namespace YMNative.Audit

-- 1. Spectrum & Mass Gap (Jaffe–Witten §4 & Footnote 2)
#print axioms YMNative.hasMassGap_iff_subset
#print axioms YMNative.massGapFinite_iff_bounded_gaps
#print axioms YMNative.trivialVacuumSpectrum_unbounded_gap
#print axioms YMNative.trivialVacuumSpectrum_not_massGapFinite
#print axioms YMNative.weak_existence_does_not_preserve_mass_gap

-- 2. Osterwalder–Schrader Reflection Positivity & Clustering (Jaffe–Witten §3, §5 eq. (2), §6.5)
#print axioms YMNative.OSSystem.os_cauchy_schwarz
#print axioms YMNative.OSSystem.osNull_iff_radical
#print axioms YMNative.OSSystem.osHilbertInner_eq_zero_iff
#print axioms YMNative.OSSystem.transfer_preserves_null
#print axioms YMNative.OSSystem.osTransfer_symm
#print axioms YMNative.OSSystem.iterTransfer_norm_decay
#print axioms YMNative.OSSystem.exponential_clustering_sq
#print axioms YMNative.OSSystem.exponential_clustering_normalized

-- 3. Non-Abelian Simple Gauge Algebra & Gaussian Triviality Filter (Jaffe–Witten §1, §4, §6.2)
#print axioms YMNative.u1_isAbelian
#print axioms YMNative.u1_not_simple
#print axioms YMNative.u1_curvature_linear
#print axioms YMNative.su2_not_abelian
#print axioms YMNative.su2_curvature_nonlinear
#print axioms YMNative.su2_isSimple
#print axioms YMNative.gaussian_S4c_eq_zero
#print axioms YMNative.gaussian_not_nontrivial
#print axioms YMNative.massGap_and_RP_do_not_imply_nontrivial

-- 4. Continuum-Limit Watershed (a > 0 vs. a = 0, Bishop Moduli & Martin-Löf Σ-Witnesses)
#print axioms YMNative.collapseSeq_gap_collapses
#print axioms YMNative.uvDivergeSeq_diverges
#print axioms YMNative.surviveSeq_tends_to
#print axioms YMNative.continuum_limit_0_over_0_trichotomy
#print axioms YMNative.scalingWindow_iff_linearBand
#print axioms YMNative.tendsTo_pos_implies_scalingWindow
#print axioms YMNative.tendsTo_pos_implies_Δ_lat_tends_zero
#print axioms YMNative.tendsTo_pos_implies_ξ_lat_diverges
#print axioms YMNative.constructiveLimit_pos_implies_Δ_lat_limit_zero
#print axioms YMNative.constructiveLimit_pos_implies_ξ_lat_diverges
#print axioms YMNative.superlinear_gap_collapses
#print axioms YMNative.superlinear_corrLength_collapses
#print axioms YMNative.every_latticeSequence_pointwisePositive
#print axioms YMNative.uniformContinuumGap_implies_pointwisePositive
#print axioms YMNative.tendsToZero_not_uniformContinuumGap
#print axioms YMNative.uniformGapWitness_rules_out_collapse
#print axioms YMNative.pointwisePositive_not_implies_uniformContinuumGap
#print axioms YMNative.uniformContinuumGap_iff_linearLowerBound

-- 5. Curvature–Rebound & Braking-Switch Mechanism (Caswell–Jones 2-Loop, Discrete RG, Lichnerowicz & Bridge)
#print axioms YMNative.rat_le_ratUpperNat
#print axioms YMNative.pure_suN_b0_pos
#print axioms YMNative.pure_suN_b1_pos
#print axioms YMNative.pure_suN_beta2_strictly_neg
#print axioms YMNative.pure_suN_no_ir_fixed_point
#print axioms YMNative.conformal_window_ir_fixed_point
#print axioms YMNative.suN_conformal_window_ir_fixed_point
#print axioms YMNative.su3_nf12_banks_zaks
#print axioms YMNative.su2_nf9_banks_zaks
#print axioms YMNative.u1_abelian_no_antiscreening
#print axioms YMNative.rgFlow_rebound_linear_growth
#print axioms YMNative.rgFlow_rebound_strictly_increasing
#print axioms YMNative.rgFlow_rebounds_to_strong_coupling
#print axioms YMNative.pure_suN_rebound_lower_bound
#print axioms YMNative.pure_suN_rg_rebounds_to_strong_coupling
#print axioms YMNative.conformal_neg_beta2_factored
#print axioms YMNative.conformal_step_trapped
#print axioms YMNative.conformal_fixed_point_traps_flow
#print axioms YMNative.su3_nf12_flow_trapped
#print axioms YMNative.u1_flat_ricci_and_casimir_zero
#print axioms YMNative.su2_killing_eq
#print axioms YMNative.su2_ricci_einstein_pos
#print axioms YMNative.su2_casimir_eq_two_id
#print axioms YMNative.lichnerowicz_spectral_gap_bound
#print axioms YMNative.su2_lichnerowicz_gap
#print axioms YMNative.rg_rebound_implies_linearBand
#print axioms YMNative.rg_rebound_implies_scalingWindow
#print axioms YMNative.rg_rebound_implies_uniformGapWitness
#print axioms YMNative.rg_rebound_rules_out_collapse
#print axioms YMNative.conformal_trapping_prevents_os_rebound

end YMNative.Audit
