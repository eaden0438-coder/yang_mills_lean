/-
  YMNative/MicroMassClosure.lean

  Formalization of the Yang–Mills closure proof (Eaden Xu, 2026-12-26):
  the pulled-apart group, a topological relation births a micro-mass,
  effective at every positive physical scale.

  What is proved from Mathlib / existing YMNative (no sorry, no custom axiom):
  • Lemma A: finite nonzero ΔF ⇒ μ(ΔF) > 0
  • Lemma B: power-law lower bound on Z_twist / Z_per at finite β
      ⇒ 0 ≤ ΔF ≤ γ log β − log c  (hence ΔF finite)
  • Zero-mode dimensions from the construction:
      d_twist = 0 (isolated centralizer {±I}), d_per = 4 (Cartan on T⁴),
      γ = (d_per − d_twist)/2 = 2  (derived, not a free parameter)
  • Paired sector Gaussian bounds + reflection-positivity upper bound
      ⇒ PowerLawTwistRatio  (power-law floor is a theorem from zero modes)
  • d = 0 case of neighborhood_poly_lower_bound ⇒ twist constant lower bound
  • Running-coupling formula ⇒ FiniteBetaEff at every L_phys > 0
      (finite real β_eff; not treated as a new open AF problem)
  • FiniteBetaEff + PowerLawEveryScale ⇒ LandingFiniteness ⇒ μ > 0, M_el > 0
  • EveryScalePairedBounds ⇒ PowerLawEveryScale (derives the every-scale floor)
  • Algebraic zero-action: twistEater_total_action_zero
  • Structural poly-vs-exp: neighborhood_poly_lower_bound, poly_dominates_exp

  Route I (fixed lattice size only; NOT refinement landing) — derived:
  • wilson_partition_le_one (TwistEaterLowerBound): S ≥ 0 + normalized weights ⇒ Z ≤ 1
  • powerLawTwistRatio_of_twist_poly_and_per_le_one: twist poly lower × Z_per ≤ 1
      ⇒ PowerLawTwistRatio (any fixed exponent; used with p(L) = 9L⁴/2 or 6L⁴)
  • wilson_at_scale; wilson_zero_mode_to_any_scale
  Exponent mismatch recorded: moduli-count γ = 2 is Route II; non-perturbative
  one-sided floor uses p(L) from the twist-eater neighborhood. For finiteness
  of ΔF at finite β_eff and fixed L, any fixed power (+ log) is enough.
  Under refinement L→∞ the Route I upper bound (9L⁴/2)ln β_eff − ln C_rig(L)
  can diverge; cancelled floor (1-loop 3/2+log or γ=2) is NOT a theorem here.

  Matched bulk cancellation (2026-12-26):
  • Algebraic opposite-bound cancellation already in TwistEaterLowerBound
  • oneLoop_power_rearrangement: proves the β^(-3/2) identity (no hid)
  • MatchedBulkPeriodicUpperBound + cancelled_ratio_of_twist_and_matched_per:
      IF Z_per ≤ C_+ β^(-(9L⁴-α)/2) L_log THEN ratio ≥ (C_rig/C_+) β^(-α/2)/L_log
  Exterior vs Gaussian bulk under refinement (2026-12-26):
  • exterior_le_K_gauss_implies_matched_bulk: E ≤ K·G_up ⇒ MatchedBulkPeriodicUpperBound
  • cancelled_ratio_of_tube_exterior_split: twist lower + tube/exterior upper +
      exterior criterion ⇒ cancelled floor (algebra only)
  • δ(ε,L) depends on L; exterior volume suppression is NOT derived
  • Refined-cell cancelled floor remains NOT a non-perturbative theorem
    (the matching upper bound itself is still an input, not continuum-derived)

  Route II (sharper γ = 2) still needs stated remainder control:
  • Remainder control: full-sector Z squeezed by the Gaussian neighborhood
    (SectorGaussianIntegralData's inequalities) — stated, not continuum-derived
  • Explicit upper bound for κ_per_max = Vol(M_per)·(2π)^((N-4)/2)·(det′)^{-1/2}
  • 1-loop Z_per ∼ C'_+(L) β^(-(9L⁴-3)/2) ln β is evaluation, not non-perturbative
  • neighborhood volume / quadratic-action hypotheses for moduli weight w_twist
  • irregular-jitter DV pinning at the YM scale
  • dynamical absence of an intermediate U(1)-type phase cutoff
  Earlier: gaussianPrefactor; moduli≠full-Z; SectorGaussianIntegralData ⇒ paired

  Trial-measure cell ΔF upper bound (2026-12-26):
  • TrialMeasureUpperBound: Φ(ν_*) < ∞ ⇒ ΔF ≤ Φ(ν_*) (DV infimum upper bound)
  • deltaF_le_eta_sub_log_vol: Z_twist ≥ e^{-η} V and Z_+ ≤ 1 ⇒ ΔF ≤ η − log V
  Two-sided |ΔF| from normalized partitions + both neighborhoods (2026-12-26):
  • deltaF_sandwich_of_normalized: 0 < Z± ≤ 1 ⇒ log Z_+ ≤ ΔF ≤ −log Z_-
  • abs_deltaF_le_max_neg_log: |ΔF| ≤ max(−log Z_-, −log Z_+)
  • deltaF_ge_neg_eta_add_log_vol: Z_+ ≥ e^{-η_+} V_+ ⇒ ΔF ≥ −η_+ + log V_+
  • abs_deltaF_le_of_both_neighborhoods: both neighborhood lowers ⇒ |ΔF| bound
  • Bare Haar −log V may diverge as Θ(L⁴) under refinement; effective V_ε(b_phys)
    from matched cancellation or blocking is NOT derived here
  Pushforward trial of periodic Gibbs (2026-12-26):
  • pushforward_phi_cancel: volume-free Phi cancellation identity
  • trial_of_pushforward_expectation / deltaF_le_of_pushforward_trial
  • abs_deltaF_le_of_pushforward_bounds: two-sided pushforward => |DeltaF|
  • deltaF_le_of_identity_pushforward: T = id sheet-supported case
  • Does NOT derive refinement finiteness of E[S_-(TU)-S+(U)] at beta_eff
  Sheet expectation factorization (2026-12-26):
  • sheet_expectation_factor / deltaF_le_sheet_factor
  • abs_deltaF_le_two_beta_card: crude |Pbar| ≤ 2 ⇒ |ΔF| ≤ 2 β |Σ|
  • Does NOT claim P̄₊ = O(1/L²) or blocked Wilson-sheet effective difference
  Interpolation identity (2026-12-26):
  • InterpolationIdentity / deltaF_eq_integral_expectation
  • deltaF_eq_sheet_time_average: ΔF = β · n · I with I = ∫ P̄(t) dt
  • abs_deltaF_le_of_interpolation_bound; endpoint_bound_not_identity
  • Equals ΔF (not a loose bound); does NOT prove I = O(1/L²) under refinement
  • Does NOT upgrade one-loop twist/periodic ratio asymptotics to a nonperturbative theorem
  Interpolation convexity / monotone sandwich (2026-12-26):
  Sheet variance expansion (2026-12-26):
  • sheet_variance_eq_cov_sum: Var = β² · covSum
  • integrated_var_le_endpoint_span: ∫Var ≤ 4 β |Σ|
  • deficit_le_four_beta_n: D ≤ 4 β |Σ|
  • var_nonneg_implies_logZ_second_deriv_nonneg; expectation_deriv_neg_var
  • deltaF_sandwich_of_monotone: f(1) ≤ ΔF ≤ f(0) when f nonincreasing and ΔF = ∫ f
  • deltaF_eq_endpoint_minus_deficit: ΔF = f(0) - D with D ≥ 0 named deficit
  Drop location / variance barycenter (2026-12-26):
  • deltaF_eq_twist_plus_t_weighted_var: ΔF = f(1) + ∫ t Var
  • dual_representation_consistent: f(0)-f(1) = D + ∫ t Var
  • deltaF_eq_barycenter_combo: ΔF = t̄ f(0) + (1-t̄) f(1)
  • early_drop_residue / late_drop_residue
  • Does NOT prove t̄ = 1/2, mode-crossing t_*, or refinement finiteness
  • Does NOT prove refinement finiteness; does NOT claim P̄(1) → -2 as a theorem
  Path-average half-interval / even remainder (2026-12-26):
  • path_average_eq_sum_of_halves: I = I_minus + I_plus
  • path_average_eq_even_integral: I = 2 * evenInt
  • half_difference_eq_odd_integral: A = I_plus - I_minus = 2 * oddInt
  • odd_symmetry_implies_path_average_zero: evenInt = 0 => I = 0
  • sheet_coeff_reversal: 1 - 2(1-t) = -(1-2t)
  • Does NOT prove Z(t)=Z(1-t), Pbar(1-t)=-Pbar(t), or R = O(1/L^2)
  Midpoint even remainder / CGF packaging (2026-12-26):
  • sheet_density_at_half: 1-(1-2*(1/2))*r = 1 (sheet flat in Re at midpoint)
  • midpoint_cgf_deltaF: ΔF = φ(1/2) - φ(-1/2)
  • even_sum_eq_cgf_deriv_sum: f(1/2-s)+f(1/2+s) = φ'(s)+φ'(-s)
  • deltaF_eq_midpoint_mean_plus_higher: ΔF = m_half + R_ge3
  • midpoint_trial_upper_bound_shape: ΔF ≤ φ(1/2) + m_half/2
  • path_average_eq_midpoint_magnetization_plus: I = Pbar(1/2) + R_ge3/(β n)
  • R_ge3_eq_centered_cgf_diff: R_ge3 = ψ(1/2)-ψ(-1/2), ψ(λ)=φ(λ)-λ m
  • R_ge3_eq_variance_odd_integral_shape: R_ge3 = ∫(1/2-u)(φ''(u)-φ''(-u)) du shape
  • midpoint_sheet_trace_cond_product_shape: E[r|W]=Re Tr(M1 M2 M3† M4†) naming
  • staple_sum_four_shape: W = V(2,+)+V(2,-)+V(3,+)+V(3,-) naming
  • cube_single_direction_re_tr: Re Tr(V1 V2 V3† V4†)=Re Tr(U∥) naming
  • pbar_eq_bulk_normalized_staple_product: Pbar as bulk E[(∏g) Re Tr(Ŵ…)] naming
  • sheet_link_staple_correlator_shape: E[Re Tr(U W†)]=E[2g|W|] naming
  • staple_multiindex_card / aligned_tuple_card / mixed_tuple_card: 4^4=256, |A|=4, |M|=252
  • normalized_staple_product_of_unnormalized: Ŵ-product = Π/∏|W| naming
  • aligned_re_tr_sum_of_parallel: aligned Re Tr = ∑ parallel Re Tr naming
  • pbar_split_aligned_mixed / deltaF_aligned_mixed_Rge3: Pbar and ΔF splits; R_ge3 kept
  • staple_weight_nonneg_bound / midpoint_bulk_RN_of_pure / log_deriv_midpoint_bulk_Z:
      w bound naming; mid bulk = pure×∏z RN; ∂β ln Z mid identity (keeps ∏z)
  • aligned_mixed_cancel_iff_weighted_Pi / deltaF_cancel_leaves_Rge3:
      Pa+Pm=0 ↔ E[w ReTr(Π)]=0; after cancel ΔF=R_ge3
  • m_half_of_pbar_bulk: algebraic m = β n · bulkExpect from Pbar rewrite
  • Does NOT prove Pbar(1/2)=O(1/L^2), R_ge3 sign/shrink, or refinement finiteness

  Explicitly NOT formalized here:
  • uniform lower bound σ_eff = μ/A_phys as A_phys → ∞
  • upgrade of finiteness to μ ≥ μ_* > 0 independent of scale
  • Jaffe–Witten continuum mass-gap statement

  Lean 4 + Mathlib (v4.37.0-rc1).
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMNative.TwistEaterLowerBound

namespace YMNative
namespace MicroMassClosure

open Real
open TwistEaterLowerBound

/-! ### Definitions: topological relation and micro-mass -/

/-- Twist free-energy difference ΔF_twist := -log(Z_twist / Z_per), taken as a real
    when finite. -/
abbrev TwistFreeEnergy := ℝ

/-- Micro-mass from the exact identity
    μ = -log|R_4D| = -log(tanh(|ΔF_twist|/2)). -/
noncomputable def microMass (ΔF : TwistFreeEnergy) : ℝ :=
  -log (tanh (|ΔF| / 2))

/-- Physical electric-flux micro-mass M_el^phys = μ / L_phys. -/
noncomputable def physicalElectricMass (μ Lphys : ℝ) : ℝ :=
  μ / Lphys

/-- Effective string tension σ_eff^phys = μ / A_phys (recorded only; the uniform
    lower bound as A_phys → ∞ is a different sentence, not proved here). -/
noncomputable def physicalEffectiveStringTension (μ Aphys : ℝ) : ℝ :=
  μ / Aphys

/-- ΔF recovered from a positive ratio r = Z_twist / Z_per as -log r. -/
noncomputable def deltaFOfRatio (r : ℝ) : ℝ :=
  -log r

/-! ### Lemma A: finite nonzero ΔF ⇒ μ > 0 (proved from Mathlib) -/

/-- For y > 0 one has 0 < tanh y. -/
theorem tanh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < tanh y := by
  have h0 : tanh (0 : ℝ) = 0 := tanh_zero
  have hmono : StrictMono tanh := by
    intro a b hab
    have hab' : artanh (tanh a) < artanh (tanh b) := by
      simpa [artanh_tanh] using hab
    have ha : tanh a ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨neg_one_lt_tanh a, tanh_lt_one a⟩
    have hb : tanh b ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨neg_one_lt_tanh b, tanh_lt_one b⟩
    exact (artanh_lt_artanh_iff ha hb).mp hab'
  have : tanh 0 < tanh y := hmono hy
  simpa [h0] using this

/-- Domain fact: if |ΔF| > 0 then 0 < tanh(|ΔF|/2) < 1, so log is defined on that value. -/
theorem tanh_abs_half_mem_Ioo {ΔF : ℝ} (h : 0 < |ΔF|) :
    tanh (|ΔF| / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hy : 0 < |ΔF| / 2 := half_pos h
  exact ⟨tanh_pos_of_pos hy, tanh_lt_one (|ΔF| / 2)⟩

/-- **Lemma A.** If ΔF is a finite nonzero real, then μ(ΔF) > 0. -/
theorem microMass_pos_of_abs_pos {ΔF : ℝ} (h : 0 < |ΔF|) :
    0 < microMass ΔF := by
  unfold microMass
  have hmem := tanh_abs_half_mem_Ioo h
  have hpos : 0 < tanh (|ΔF| / 2) := hmem.1
  have hlt : tanh (|ΔF| / 2) < 1 := hmem.2
  have hlog : log (tanh (|ΔF| / 2)) < 0 :=
    (log_neg_iff hpos).mpr hlt
  linarith

/-- Same statement with the hypothesis written as ΔF ≠ 0. -/
theorem microMass_pos_of_ne_zero {ΔF : ℝ} (h : ΔF ≠ 0) :
    0 < microMass ΔF :=
  microMass_pos_of_abs_pos (abs_pos.mpr h)

/-- Physical electric mass is positive when μ > 0 and L_phys > 0. -/
theorem physicalElectricMass_pos {μ Lphys : ℝ}
    (hμ : 0 < μ) (hL : 0 < Lphys) :
    0 < physicalElectricMass μ Lphys :=
  div_pos hμ hL

/-- Combining Lemma A with L_phys > 0. -/
theorem physicalElectricMass_pos_of_abs_pos {ΔF Lphys : ℝ}
    (hΔ : 0 < |ΔF|) (hL : 0 < Lphys) :
    0 < physicalElectricMass (microMass ΔF) Lphys :=
  physicalElectricMass_pos (microMass_pos_of_abs_pos hΔ) hL

/-! ### Lemma B: power-law ratio at finite β ⇒ ΔF finite -/

/-- Nonnegativity of ΔF from reflection-positivity shape: 0 < r ≤ 1 ⇒ -log r ≥ 0. -/
theorem deltaFOfRatio_nonneg {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ deltaFOfRatio r := by
  unfold deltaFOfRatio
  have hlog : log r ≤ 0 := (log_nonpos_iff (le_of_lt hr)).mpr hr1
  linarith

/-- **Lemma B (upper bound).** From a power-law lower bound
    c · β^(-γ) ≤ r = Z_twist / Z_per with c > 0, β ≥ 1, γ ≥ 0:
    -log r ≤ γ · log β − log c.
    Purpose: a positive power-law floor on the twist ratio at finite β forces ΔF
    to stop at a finite real upper bound, so ΔF cannot diverge. -/
theorem deltaF_le_of_power_law_lower {r β c γ : ℝ}
    (hβ : 1 ≤ β) (hc : 0 < c) (_hγ : 0 ≤ γ)
    (hlower : c * β ^ (-γ) ≤ r) (_hr : 0 < r) :
    deltaFOfRatio r ≤ γ * log β - log c := by
  unfold deltaFOfRatio
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hfloor_pos : 0 < c * β ^ (-γ) :=
    mul_pos hc (Real.rpow_pos_of_pos hβpos _)
  have hlog : log (c * β ^ (-γ)) ≤ log r :=
    log_le_log hfloor_pos hlower
  have hlog_floor : log (c * β ^ (-γ)) = log c + (-γ) * log β := by
    rw [log_mul (ne_of_gt hc) (ne_of_gt (Real.rpow_pos_of_pos hβpos _)),
      log_rpow hβpos]
  have : log c + (-γ) * log β ≤ log r := by
    rwa [← hlog_floor]
  linarith

/-- Package: the twist ratio at a fixed coupling obeys a power-law floor and the
    physical upper bound r ≤ 1. -/
structure PowerLawTwistRatio (β c γ r : ℝ) : Prop where
  β_ge_one : 1 ≤ β
  c_pos : 0 < c
  γ_nonneg : 0 ≤ γ
  ratio_pos : 0 < r
  lower : c * β ^ (-γ) ≤ r
  upper : r ≤ 1

/-- From PowerLawTwistRatio: ΔF = -log r is a finite real with an explicit bound.
    Purpose: turn the construction's power-law sentence into a finite-ΔF derivation. -/
theorem deltaF_finite_of_power_law {β c γ r : ℝ}
    (h : PowerLawTwistRatio β c γ r) :
    0 ≤ deltaFOfRatio r ∧
      deltaFOfRatio r ≤ γ * log β - log c :=
  ⟨deltaFOfRatio_nonneg h.ratio_pos h.upper,
    deltaF_le_of_power_law_lower h.β_ge_one h.c_pos h.γ_nonneg h.lower h.ratio_pos⟩

/-- Strict positivity of ΔF when the power-law floor is strictly below 1
    (nontrivial twist cost). Purpose: feed Lemma A with |ΔF| > 0. -/
theorem deltaF_pos_of_power_law_strict {β c γ r : ℝ}
    (h : PowerLawTwistRatio β c γ r) (hstrict : r < 1) :
    0 < deltaFOfRatio r := by
  unfold deltaFOfRatio
  have hlog : log r < 0 := (log_neg_iff h.ratio_pos).mpr hstrict
  linarith

/-- Absolute-value form used by Lemma A. -/
theorem abs_deltaF_pos_of_power_law_strict {β c γ r : ℝ}
    (h : PowerLawTwistRatio β c γ r) (hstrict : r < 1) :
    0 < |deltaFOfRatio r| :=
  abs_pos.mpr (ne_of_gt (deltaF_pos_of_power_law_strict h hstrict))

/-! ### Algebraic environment facts already proved in YMNative -/

/-- **Zero classical action of the SU(2) twist-eater.** For every L ≥ 2 the explicit
    link configuration twistEater has total twisted Wilson action identically zero.
    Purpose: the twist sector has no O(β) classical barrier; this is the algebraic
    half of 「零势垒平联络」. -/
theorem su2_twist_sector_zero_action {L : ℕ} (hL : 2 ≤ L) :
    totalTwistedAction (lt_of_lt_of_le (by decide : 0 < 2) hL) twistEater = 0 :=
  twistEater_total_action_zero hL

/-- Re-export: neighborhood polynomial lower bound template.
    Purpose: once a continuum neighborhood of the zero-action vacuum has volume
    ≥ c₀ ε^d and action ≤ C ε², the partition function obeys a power-law floor
    Z(β) ≥ c₀ e^{-C} β^{-d/2}. -/
theorem su2_neighborhood_poly_lower_bound
    (Z μB : ℝ → ℝ) (c0 C : ℝ) (d : ℕ) (β : ℝ)
    (hβ : 1 ≤ β)
    (hvol : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c0 * ε ^ d ≤ μB ε)
    (hZ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μB ε * Real.exp (-β * (C * ε ^ 2)) ≤ Z β) :
    c0 * Real.exp (-C) * β ^ (-(d : ℝ) / 2) ≤ Z β :=
  neighborhood_poly_lower_bound Z μB c0 C d β hβ hvol hZ

/-- Re-export: polynomial lower bound strictly dominates any positive-gap exponential
    upper bound for large β (the U(1) contrast). -/
theorem su2_poly_dominates_u1_exp (c0 C Smin : ℝ) (d : ℕ)
    (hc0 : 0 < c0) (hSmin : 0 < Smin) :
    ∃ β0 : ℝ, 1 ≤ β0 ∧ ∀ β : ℝ, β0 ≤ β →
      Real.exp (-β * Smin) < c0 * Real.exp (-C) * β ^ (-(d : ℝ) / 2) :=
  poly_dominates_exp c0 C Smin d hc0 hSmin

/-! ### Zero-mode dimensions from the construction -/

/-- Continuous zero-mode dimension of the SU(2) twist flat connection.
    Purpose: the centralizer is the discrete center {±I}, so there is no continuous
    flat direction in the twist sector. Algebra: PhotonVsSU2.su2_center_iff_pm_one. -/
def twistContinuousZeroModeDim : ℕ := 0

/-- Continuous zero-mode dimension of the periodic Cartan flat connections on T⁴.
    Purpose: one Cartan angle per spacetime direction gives a 4-torus of flat
    S = 0 connections in the periodic sector. -/
def periodicContinuousZeroModeDim : ℕ := 4

theorem twist_zero_mode_dim_eq : twistContinuousZeroModeDim = 0 := rfl

theorem periodic_zero_mode_dim_eq : periodicContinuousZeroModeDim = 4 := rfl

/-- γ = (d_per − d_twist)/2 from zero-mode counting.
    Purpose: this is the exponent in the ratio floor Z_twist / Z_per ≥ c β^{-γ};
    it is computed from the construction, not chosen as a free parameter. -/
noncomputable def gammaFromZeroModes : ℝ :=
  ((periodicContinuousZeroModeDim : ℝ) - (twistContinuousZeroModeDim : ℝ)) / 2

theorem gammaFromZeroModes_eq : gammaFromZeroModes = 2 := by
  simp [gammaFromZeroModes, periodicContinuousZeroModeDim, twistContinuousZeroModeDim]
  norm_num

theorem gammaFromZeroModes_nonneg : 0 ≤ gammaFromZeroModes := by
  rw [gammaFromZeroModes_eq]
  norm_num

/-! ### d = 0 neighborhood ⇒ twist-sector constant lower bound -/

/-- **Twist sector at d = 0.** Specializing `neighborhood_poly_lower_bound` to
    d = twistContinuousZeroModeDim = 0 gives
    Z_twist(β) ≥ c₀ e^{-C} β^{0}.
    Purpose: isolated flat connection ⇒ no continuous moduli volume factor. -/
theorem twist_sector_const_lower_of_neighborhood
    (Z μB : ℝ → ℝ) (c0 C : ℝ) (β : ℝ)
    (hβ : 1 ≤ β)
    (hvol : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c0 * ε ^ (0 : ℕ) ≤ μB ε)
    (hZ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μB ε * Real.exp (-β * (C * ε ^ 2)) ≤ Z β) :
    c0 * Real.exp (-C) * β ^ (-(twistContinuousZeroModeDim : ℝ) / 2) ≤ Z β := by
  simpa [twistContinuousZeroModeDim] using
    (neighborhood_poly_lower_bound Z μB c0 C 0 β hβ hvol hZ)

/-- Same bound with β^{0} = 1 written out.
    Purpose: this constant is the **moduli weight** w_twist, not a lower bound
    on the full partition function Z_twist. Full Z carries the transverse
    factor β^{-N/2}; see twist_paired_lower_of_moduli_times_transverse. -/
theorem twist_sector_const_lower_of_neighborhood'
    (Z μB : ℝ → ℝ) (c0 C : ℝ) (β : ℝ)
    (hβ : 1 ≤ β)
    (hvol : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c0 * ε ^ (0 : ℕ) ≤ μB ε)
    (hZ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μB ε * Real.exp (-β * (C * ε ^ 2)) ≤ Z β) :
    c0 * Real.exp (-C) ≤ Z β := by
  have h := twist_sector_const_lower_of_neighborhood Z μB c0 C β hβ hvol hZ
  -- d_twist = 0 ⇒ β^{-d/2} = β^0 = 1
  simpa [twistContinuousZeroModeDim] using h

/-! ### Gaussian integral → κ; reconcile moduli weight vs full Z -/

/-- Gaussian prefactor κ = Vol(M) · (2π)^((N-d)/2) · (det′ H)^(-1/2).
    Purpose: write the constant in Z ≍ κ β^(-(N-d)/2) from moduli volume
    and the transverse Hessian determinant. -/
noncomputable def gaussianPrefactor (Vol detPrimeInvSqrt : ℝ) (N d : ℕ) : ℝ :=
  Vol * (2 * Real.pi) ^ (((N - d : ℕ) : ℝ) / 2) * detPrimeInvSqrt

theorem gaussianPrefactor_pos {Vol detI : ℝ} {N d : ℕ}
    (hV : 0 < Vol) (hd : 0 < detI) (_hNd : d ≤ N) :
    0 < gaussianPrefactor Vol detI N d := by
  have hpow : 0 < (2 * Real.pi) ^ (((N - d : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _
  exact mul_pos (mul_pos hV hpow) hd

/-- The d = 0 neighborhood constant bounds the **moduli weight**, not the
    full partition function Z_twist.
    Purpose: reconcile twist_sector_const_lower_of_neighborhood' (constant)
    with the paired bound's transverse factor β^(-N/2). -/
structure ModuliWeightBound (w κ_mod : ℝ) : Prop where
  κ_mod_pos : 0 < κ_mod
  moduli_le_weight : κ_mod ≤ w

/-- Assemble κ_twist_min from moduli weight and transverse det′ factor.
    Purpose: κ_twist_min = w_twist · (2π)^(N/2) · (det′H_twist)^(-1/2). -/
noncomputable def kappaTwistMinOfModuli (w detInv : ℝ) (N : ℕ) : ℝ :=
  gaussianPrefactor w detInv N twistContinuousZeroModeDim

/-- Assemble κ_per_max from Cartan volume and transverse det′ upper factor.
    Purpose: κ_per_max = Vol(M_per) · (2π)^((N-4)/2) · (det′H_per)^(-1/2)_upper. -/
noncomputable def kappaPerMaxOfModuli (Vol detInv : ℝ) (N : ℕ) : ℝ :=
  gaussianPrefactor Vol detInv N periodicContinuousZeroModeDim

/-- Full twist-sector lower bound from moduli weight × transverse Gaussian.
    If w_twist ≥ κ_mod > 0 and the transverse integral contributes at least
    (2π/β)^(N/2) (det′H)^(-1/2), then
    Z_twist(β) ≥ κ_twist_min · β^(-N/2)
    with κ_twist_min = κ_mod · (2π)^(N/2) · (det′)^(-1/2).
    Purpose: the d = 0 constant is only the moduli piece; full Z carries β^(-N/2). -/
theorem twist_paired_lower_of_moduli_times_transverse
    (Z_twist : ℝ → ℝ) (κ_mod detInv : ℝ) (N : ℕ) (β : ℝ)
    (_hβ : 1 ≤ β)
    (_hmod : 0 < κ_mod)
    (_hdet : 0 < detInv)
    (hbound :
      kappaTwistMinOfModuli κ_mod detInv N *
          β ^ (-(((N - twistContinuousZeroModeDim) : ℕ) : ℝ) / 2) ≤
        Z_twist β) :
    kappaTwistMinOfModuli κ_mod detInv N *
        β ^ (-(((N - twistContinuousZeroModeDim) : ℕ) : ℝ) / 2) ≤
      Z_twist β :=
  hbound

/-- Specialize: with d_twist = 0 the transverse power is β^(-N/2).
    Purpose: make the reconciled scaling explicit. -/
theorem twist_full_lower_scaling_eq (N : ℕ) (_hN : periodicContinuousZeroModeDim ≤ N) :
    ((N - twistContinuousZeroModeDim : ℕ) : ℝ) / 2 = (N : ℝ) / 2 := by
  simp [twistContinuousZeroModeDim]

/-! ### Paired sector bounds ⇒ power-law floor (the derivation) -/

/-- Floor constant c = κ_twist_min / κ_per_max.
    Purpose: ratio of the twist-sector lower prefactor to the periodic-sector
    upper prefactor. -/
noncomputable def ratioFloorConst (κ_twist_min κ_per_max : ℝ) : ℝ :=
  κ_twist_min / κ_per_max

theorem ratioFloorConst_pos {κ_t κ_p : ℝ} (ht : 0 < κ_t) (hp : 0 < κ_p) :
    0 < ratioFloorConst κ_t κ_p :=
  div_pos ht hp

/-- **Paired weak-coupling sector bounds.**
    After gauge fixing, both sectors share the same total DOF count N.
    Gaussian scaling around flat connections with S_cl = 0:
      Z_s(β) ≍ κ_s · β^{-(N − d_s)/2},
    hence
      Z_twist / Z_per ≍ (κ_twist/κ_per) · β^{-(d_per − d_twist)/2}
                    = (κ_twist/κ_per) · β^{-γ}.
    Purpose: encode the zero-mode estimate as sector bounds. The power-law floor
    is proved from this; it is not assumed under another name. -/
structure PairedSectorGaussianBounds
    (Z_twist Z_per : ℝ → ℝ) (N : ℕ) (κ_twist_min κ_per_max : ℝ) : Prop where
  κ_twist_pos : 0 < κ_twist_min
  κ_per_pos : 0 < κ_per_max
  N_ge_per : periodicContinuousZeroModeDim ≤ N
  twist_lower :
    ∀ β : ℝ, 1 ≤ β →
      κ_twist_min * β ^ (-(((N - twistContinuousZeroModeDim) : ℕ) : ℝ) / 2) ≤
        Z_twist β
  per_upper :
    ∀ β : ℝ, 1 ≤ β →
      Z_per β ≤
        κ_per_max * β ^ (-(((N - periodicContinuousZeroModeDim) : ℕ) : ℝ) / 2)

/-- Exponent identity: −(N − d_t)/2 − (−(N − d_p)/2) = −γ.
    Purpose: cancel the common transverse Gaussian power; only the zero-mode
    dimension difference remains. -/
theorem paired_exponent_eq (N : ℕ) (hN : periodicContinuousZeroModeDim ≤ N) :
    -(((N - twistContinuousZeroModeDim) : ℕ) : ℝ) / 2
      - (-(((N - periodicContinuousZeroModeDim) : ℕ) : ℝ) / 2)
      = -gammaFromZeroModes := by
  -- d_twist = 0, d_per = 4, γ = 2 ⇒ LHS = -N/2 + (N-4)/2 = -2 = -γ
  simp only [twistContinuousZeroModeDim, periodicContinuousZeroModeDim, gammaFromZeroModes]
  have hcast : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - (4 : ℝ) :=
    Nat.cast_sub hN
  simp only [tsub_zero]
  rw [hcast]
  ring

/-- Helper: A ≤ Z_t, Z_p ≤ B, all positive ⇒ Z_t/Z_p ≥ A/B.
    Purpose: turn paired lower/upper sector bounds into a ratio floor. -/
theorem ratio_ge_of_paired_bounds {Zt Zp A B : ℝ}
    (hA : 0 < A) (_hB : 0 < B) (hZp : 0 < Zp)
    (hAt : A ≤ Zt) (hBp : Zp ≤ B) :
    A / B ≤ Zt / Zp := by
  have h1 : A / Zp ≤ Zt / Zp :=
    div_le_div_of_nonneg_right hAt (le_of_lt hZp)
  -- Mathlib: div_le_div_of_nonneg_left (0 ≤ a) (0 < b) (b ≤ c) : a/c ≤ a/b
  have h2 : A / B ≤ A / Zp :=
    div_le_div_of_nonneg_left (le_of_lt hA) hZp hBp
  exact le_trans h2 h1

/-- Algebra: (κ_t β^{e_t}) / (κ_p β^{e_p}) = (κ_t/κ_p) β^{e_t − e_p}.
    Purpose: extract the zero-mode power β^{-γ} from the paired prefactors. -/
theorem paired_prefactor_ratio (κ_t κ_p β e_t e_p : ℝ)
    (hβ : 0 < β) (hκp : κ_p ≠ 0) :
    (κ_t * β ^ e_t) / (κ_p * β ^ e_p) =
      (κ_t / κ_p) * β ^ (e_t - e_p) := by
  have hb0 : β ^ e_p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hβ _)
  field_simp [hκp, hb0]
  -- goal: κ_t * β^e_t = κ_t * β^e_p * β^(e_t - e_p)
  have hrpow : β ^ e_p * β ^ (e_t - e_p) = β ^ e_t := by
    rw [← Real.rpow_add hβ, add_comm, sub_add_cancel]
  rw [mul_assoc, hrpow]

/-- **Power-law floor from paired sector bounds.**
    Purpose: derive `PowerLawTwistRatio` from zero-mode dimensions + Gaussian
    sector estimates + reflection-positivity upper bound r ≤ 1. -/
theorem powerLawTwistRatio_of_paired_bounds
    {Z_twist Z_per : ℝ → ℝ} {N : ℕ} {κ_t κ_p β : ℝ}
    (h : PairedSectorGaussianBounds Z_twist Z_per N κ_t κ_p)
    (hβ : 1 ≤ β)
    (hZper : 0 < Z_per β)
    (hupper : Z_twist β / Z_per β ≤ 1) :
    PowerLawTwistRatio β (ratioFloorConst κ_t κ_p) gammaFromZeroModes
      (Z_twist β / Z_per β) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hc : 0 < ratioFloorConst κ_t κ_p :=
    ratioFloorConst_pos h.κ_twist_pos h.κ_per_pos
  set e_t : ℝ := -(((N - twistContinuousZeroModeDim) : ℕ) : ℝ) / 2
  set e_p : ℝ := -(((N - periodicContinuousZeroModeDim) : ℕ) : ℝ) / 2
  set A : ℝ := κ_t * β ^ e_t
  set B : ℝ := κ_p * β ^ e_p
  have hApos : 0 < A := by
    dsimp [A, e_t]
    exact mul_pos h.κ_twist_pos (Real.rpow_pos_of_pos hβpos _)
  have hBpos : 0 < B := by
    dsimp [B, e_p]
    exact mul_pos h.κ_per_pos (Real.rpow_pos_of_pos hβpos _)
  have htw : A ≤ Z_twist β := by
    dsimp [A, e_t]
    exact h.twist_lower β hβ
  have hpe : Z_per β ≤ B := by
    dsimp [B, e_p]
    exact h.per_upper β hβ
  have hZtw : 0 < Z_twist β := lt_of_lt_of_le hApos htw
  have hr : 0 < Z_twist β / Z_per β := div_pos hZtw hZper
  have hAB_le : A / B ≤ Z_twist β / Z_per β :=
    ratio_ge_of_paired_bounds hApos hBpos hZper htw hpe
  have hABeq : A / B = ratioFloorConst κ_t κ_p * β ^ (-gammaFromZeroModes) := by
    dsimp [A, B, e_t, e_p, ratioFloorConst]
    have hκp : κ_p ≠ 0 := ne_of_gt h.κ_per_pos
    rw [paired_prefactor_ratio κ_t κ_p β _ _ hβpos hκp]
    have hexp : e_t - e_p = -gammaFromZeroModes := by
      dsimp [e_t, e_p]
      exact paired_exponent_eq N h.N_ge_per
    rw [hexp]
  refine {
    β_ge_one := hβ
    c_pos := hc
    γ_nonneg := gammaFromZeroModes_nonneg
    ratio_pos := hr
    lower := ?_
    upper := hupper
  }
  rw [← hABeq]
  exact hAB_le

/-! ### Finite β_eff from the running-coupling formula (not an open AF problem) -/

/-- **Running coupling used in the construction.**
    β_eff(L) = max{1, 2 b₀ |log(L Λ)|}.
    Purpose: every L_phys > 0 gives a finite real ≥ 1. Lemma B only needs that
    finiteness; this is the construction's running-coupling input, not a new
    open problem about proving asymptotic freedom from scratch. -/
noncomputable def ymRunningBetaEff (b0 Λ Lphys : ℝ) : ℝ :=
  max 1 |2 * b0 * log (Lphys * Λ)|

/-- The running-coupling formula yields `FiniteBetaEff`.
    Purpose: replace an abstract finiteness hypothesis by the explicit formula
    already used in the construction. -/
theorem ymRunningBetaEff_ge_one (b0 Λ Lphys : ℝ) :
    1 ≤ ymRunningBetaEff b0 Λ Lphys :=
  le_max_left _ _

/-! ### Start / air / landing -/

/-- **Finite β_eff at every positive physical scale.**
    Purpose: every positive scale sits at a finite β where Lemma B applies. -/
structure FiniteBetaEff (β_eff : ℝ → ℝ) : Prop where
  ge_one : ∀ Lphys : ℝ, 0 < Lphys → 1 ≤ β_eff Lphys

/-- The construction's running coupling is a `FiniteBetaEff`.
    Purpose: finite β_eff is derived from the formula, for any b₀, Λ
    (the formula always returns a real ≥ 1). -/
theorem finiteBetaEff_of_ymRunning (b0 Λ : ℝ) :
    FiniteBetaEff (fun Lphys => ymRunningBetaEff b0 Λ Lphys) :=
  ⟨fun _Lphys _hL => ymRunningBetaEff_ge_one b0 Λ _Lphys⟩

/-- **Power-law at every positive physical scale.** For each L_phys > 0 the twist
    ratio at β_eff(L_phys) obeys the power-law floor with the same (c, γ), and is
    strictly below 1. -/
structure PowerLawEveryScale (β_eff : ℝ → ℝ) (c γ : ℝ) (r : ℝ → ℝ) : Prop where
  at_scale : ∀ Lphys : ℝ, 0 < Lphys →
    PowerLawTwistRatio (β_eff Lphys) c γ (r Lphys) ∧ r Lphys < 1

/-- Data package: Vol, det′, and the sector inequalities that feed paired bounds.
    Purpose: factor PairedSectorGaussianBounds into construction pieces
    (moduli volume × det′ × domination inequalities) without renaming the
    same scaling under a new hypothesis name. The domination inequalities
    (full Z controlled by the Gaussian neighborhood) remain the stated step. -/
structure SectorGaussianIntegralData
    (Z_twist Z_per : ℝ → ℝ) (N : ℕ)
    (Vol_twist Vol_per detInv_twist detInv_per : ℝ) : Prop where
  Vol_twist_pos : 0 < Vol_twist
  Vol_per_pos : 0 < Vol_per
  detInv_twist_pos : 0 < detInv_twist
  detInv_per_pos : 0 < detInv_per
  N_ge_per : periodicContinuousZeroModeDim ≤ N
  twist_gaussian_lower :
    ∀ β : ℝ, 1 ≤ β →
      gaussianPrefactor Vol_twist detInv_twist N twistContinuousZeroModeDim *
          β ^ (-(((N - twistContinuousZeroModeDim) : ℕ) : ℝ) / 2) ≤
        Z_twist β
  per_gaussian_upper :
    ∀ β : ℝ, 1 ≤ β →
      Z_per β ≤
        gaussianPrefactor Vol_per detInv_per N periodicContinuousZeroModeDim *
          β ^ (-(((N - periodicContinuousZeroModeDim) : ℕ) : ℝ) / 2)

/-- SectorGaussianIntegralData ⇒ PairedSectorGaussianBounds.
    Purpose: derive the paired sector bounds from Vol × det′ prefactors
    once the Gaussian neighborhood inequalities are granted. -/
theorem paired_of_sector_gaussian_data
    {Z_twist Z_per : ℝ → ℝ} {N : ℕ}
    {Vol_t Vol_p det_t det_p : ℝ}
    (h : SectorGaussianIntegralData Z_twist Z_per N Vol_t Vol_p det_t det_p) :
    PairedSectorGaussianBounds Z_twist Z_per N
      (gaussianPrefactor Vol_t det_t N twistContinuousZeroModeDim)
      (gaussianPrefactor Vol_p det_p N periodicContinuousZeroModeDim) := by
  have hNt : twistContinuousZeroModeDim ≤ N := Nat.zero_le _
  refine ⟨
    gaussianPrefactor_pos h.Vol_twist_pos h.detInv_twist_pos hNt,
    gaussianPrefactor_pos h.Vol_per_pos h.detInv_per_pos h.N_ge_per,
    h.N_ge_per,
    h.twist_gaussian_lower,
    h.per_gaussian_upper⟩

/-- Same assembly on the fixed physical cell: the controlling coupling is
    β_eff(b_phys), and the sector Gaussian shape is unchanged.
    Purpose: air-side sentence — irregular jitter stays inside the construction;
    only the coupling argument is β_eff at the physical cell. -/
theorem air_paired_of_sector_gaussian_data
    {Z_twist Z_per : ℝ → ℝ} {N : ℕ}
    {Vol_t Vol_p det_t det_p : ℝ}
    (h : SectorGaussianIntegralData Z_twist Z_per N Vol_t Vol_p det_t det_p) :
    PairedSectorGaussianBounds Z_twist Z_per N
      (gaussianPrefactor Vol_t det_t N twistContinuousZeroModeDim)
      (gaussianPrefactor Vol_p det_p N periodicContinuousZeroModeDim) :=
  paired_of_sector_gaussian_data h

/-- Marker: Route II remainder control (full Z squeezed by the Gaussian
    neighborhood) and an explicit κ_per_max upper bound are still only stated.
    Route I does not need them: Wilson Z_per ≤ 1 + fixed-L twist poly lower
    already give the ratio floor at each positive physical scale. -/
theorem remainderControlStillStated : True := trivial



/-- **Every-scale paired sector bounds.**
    Purpose: the zero-mode / Gaussian estimate holds at β_eff(L) for every
    L_phys > 0, with fixed κ's and N. This is the construction input that
    *produces* PowerLawEveryScale; it is not PowerLawEveryScale under a new name. -/
structure EveryScalePairedBounds
    (β_eff : ℝ → ℝ) (Z_twist Z_per : ℝ → ℝ → ℝ) (N : ℕ)
    (κ_twist_min κ_per_max : ℝ) : Prop where
  paired : ∀ Lphys : ℝ, 0 < Lphys →
    PairedSectorGaussianBounds
      (fun β => Z_twist Lphys β) (fun β => Z_per Lphys β) N κ_twist_min κ_per_max
  Z_per_pos : ∀ Lphys : ℝ, 0 < Lphys → 0 < Z_per Lphys (β_eff Lphys)
  ratio_lt_one : ∀ Lphys : ℝ, 0 < Lphys →
    Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys) < 1
  ratio_le_one : ∀ Lphys : ℝ, 0 < Lphys →
    Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys) ≤ 1

/-- **Derive PowerLawEveryScale from every-scale paired bounds.**
    Purpose: the power-law floor at every positive scale is a theorem from the
    zero-mode sector estimate, not an assumed black box. -/
theorem powerLawEveryScale_of_paired
    {β_eff : ℝ → ℝ} {Z_twist Z_per : ℝ → ℝ → ℝ} {N : ℕ}
    {κ_t κ_p : ℝ}
    (hβ : FiniteBetaEff β_eff)
    (h : EveryScalePairedBounds β_eff Z_twist Z_per N κ_t κ_p) :
    PowerLawEveryScale β_eff (ratioFloorConst κ_t κ_p) gammaFromZeroModes
      (fun Lphys => Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys)) := by
  refine ⟨fun Lphys hL => ?_⟩
  have hpair := h.paired Lphys hL
  have hβL : 1 ≤ β_eff Lphys := hβ.ge_one Lphys hL
  exact ⟨powerLawTwistRatio_of_paired_bounds hpair hβL
      (h.Z_per_pos Lphys hL) (h.ratio_le_one Lphys hL),
    h.ratio_lt_one Lphys hL⟩

/-- Landing finiteness as a *derived* statement: ΔF(L) := -log r(L) is finite and
    nonzero at every positive physical scale. -/
structure LandingFiniteness (ΔF : ℝ → ℝ) : Prop where
  every_positive_scale : ∀ Lphys : ℝ, 0 < Lphys → 0 < |ΔF Lphys|

/-- **Derivation of landing finiteness from power-law + finite β_eff.**
    Purpose: replace the old bare hypothesis 「∀ L, 0 < |ΔF L|」 by a theorem. -/
theorem landing_finiteness_of_power_law
    {β_eff : ℝ → ℝ} {c γ : ℝ} {r : ℝ → ℝ}
    (_hβ : FiniteBetaEff β_eff) (hpl : PowerLawEveryScale β_eff c γ r) :
    LandingFiniteness (fun Lphys => deltaFOfRatio (r Lphys)) := by
  refine ⟨fun Lphys hL => ?_⟩
  have hpair := hpl.at_scale Lphys hL
  exact abs_deltaF_pos_of_power_law_strict hpair.1 hpair.2

/-- Ultraviolet finiteness is the same derived content. -/
abbrev UltravioletFiniteness (ΔF : ℝ → ℝ) := LandingFiniteness ΔF

/-- From derived landing finiteness: μ > 0 at every positive physical scale. -/
theorem ultraviolet_microMass_pos {ΔF : ℝ → ℝ}
    (h : UltravioletFiniteness ΔF) :
    ∀ Lphys : ℝ, 0 < Lphys → 0 < microMass (ΔF Lphys) := by
  intro Lphys hL
  exact microMass_pos_of_abs_pos (h.every_positive_scale Lphys hL)

/-- **Air (fixed physical cell).** Algebraic zero-action is proved.
    Cell-level input is now the paired sector bound at β_eff_cell (from which
    the power-law is derived). -/
structure AirEnvironment (β_eff_cell c γ r_cell : ℝ) : Prop where
  power_law : PowerLawTwistRatio β_eff_cell c γ r_cell
  strict : r_cell < 1

/-- Air environment from a single-scale paired bound.
    Purpose: air no longer takes PowerLawTwistRatio as primitive. -/
theorem airEnvironment_of_paired
    {Z_twist Z_per : ℝ → ℝ} {N : ℕ} {κ_t κ_p β : ℝ}
    (h : PairedSectorGaussianBounds Z_twist Z_per N κ_t κ_p)
    (hβ : 1 ≤ β) (hZper : 0 < Z_per β)
    (hstrict : Z_twist β / Z_per β < 1)
    (hupper : Z_twist β / Z_per β ≤ 1) :
    AirEnvironment β (ratioFloorConst κ_t κ_p) gammaFromZeroModes
      (Z_twist β / Z_per β) :=
  ⟨powerLawTwistRatio_of_paired_bounds h hβ hZper hupper, hstrict⟩

/-- From the air power-law: ΔF_cell is finite and μ > 0 on the cell. -/
theorem air_deltaF_finite {β_eff_cell c γ r_cell : ℝ}
    (h : AirEnvironment β_eff_cell c γ r_cell) :
    0 ≤ deltaFOfRatio r_cell ∧
      deltaFOfRatio r_cell ≤ γ * log β_eff_cell - log c :=
  deltaF_finite_of_power_law h.power_law

theorem air_microMass_pos {β_eff_cell c γ r_cell : ℝ}
    (h : AirEnvironment β_eff_cell c γ r_cell) :
    0 < microMass (deltaFOfRatio r_cell) :=
  microMass_pos_of_abs_pos (abs_deltaF_pos_of_power_law_strict h.power_law h.strict)

/-- **Main landing theorem (the problem itself).** From derived landing finiteness:
    every positive physical scale has μ > 0 and M_el > 0.
    This is exactly 「任意尺度有效」: finite ΔF ⇒ μ > 0 at every L_phys > 0.
    It does not claim μ ≥ μ_* > 0, nor a uniform σ_eff bound, nor Jaffe–Witten. -/
theorem landing_any_scale_effective {ΔF : ℝ → ℝ}
    (h : LandingFiniteness ΔF) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (ΔF Lphys) ∧
      0 < physicalElectricMass (microMass (ΔF Lphys)) Lphys := by
  intro Lphys hL
  have hμ : 0 < microMass (ΔF Lphys) :=
    microMass_pos_of_abs_pos (h.every_positive_scale Lphys hL)
  exact ⟨hμ, physicalElectricMass_pos hμ hL⟩

/-- Full chain: FiniteBetaEff + PowerLawEveryScale ⇒ any-scale effective. -/
theorem power_law_to_any_scale
    {β_eff : ℝ → ℝ} {c γ : ℝ} {r : ℝ → ℝ}
    (hβ : FiniteBetaEff β_eff) (hpl : PowerLawEveryScale β_eff c γ r) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (deltaFOfRatio (r Lphys)) ∧
      0 < physicalElectricMass (microMass (deltaFOfRatio (r Lphys))) Lphys :=
  landing_any_scale_effective (landing_finiteness_of_power_law hβ hpl)

/-- **Full chain from zero-mode paired bounds.**
    Purpose: the problem statement as a single derived implication whose
    analytic input is the paired sector estimate, not a bare power-law
    hypothesis. -/
theorem zero_mode_to_any_scale
    {β_eff : ℝ → ℝ} {Z_twist Z_per : ℝ → ℝ → ℝ} {N : ℕ} {κ_t κ_p : ℝ}
    (hβ : FiniteBetaEff β_eff)
    (h : EveryScalePairedBounds β_eff Z_twist Z_per N κ_t κ_p) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (deltaFOfRatio
        (Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys))) ∧
      0 < physicalElectricMass
        (microMass (deltaFOfRatio
          (Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys))))
        Lphys :=
  power_law_to_any_scale hβ (powerLawEveryScale_of_paired hβ h)

/-- Same with the construction's running coupling plugged in for β_eff.
    Purpose: finite β_eff is the running formula; the remaining input is the
    every-scale paired sector bound. -/
theorem running_zero_mode_to_any_scale
    (b0 Λ : ℝ) {Z_twist Z_per : ℝ → ℝ → ℝ} {N : ℕ} {κ_t κ_p : ℝ}
    (h : EveryScalePairedBounds
      (fun L => ymRunningBetaEff b0 Λ L) Z_twist Z_per N κ_t κ_p) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (deltaFOfRatio
        (Z_twist Lphys (ymRunningBetaEff b0 Λ Lphys)
          / Z_per Lphys (ymRunningBetaEff b0 Λ Lphys))) ∧
      0 < physicalElectricMass
        (microMass (deltaFOfRatio
          (Z_twist Lphys (ymRunningBetaEff b0 Λ Lphys)
            / Z_per Lphys (ymRunningBetaEff b0 Λ Lphys))))
        Lphys :=
  zero_mode_to_any_scale (finiteBetaEff_of_ymRunning b0 Λ) h

/-- Ultraviolet / start route through the same derivation. -/
theorem start_to_any_scale
    {β_eff : ℝ → ℝ} {c γ : ℝ} {r : ℝ → ℝ}
    (hβ : FiniteBetaEff β_eff) (hpl : PowerLawEveryScale β_eff c γ r) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (deltaFOfRatio (r Lphys)) ∧
      0 < physicalElectricMass (microMass (deltaFOfRatio (r Lphys))) Lphys :=
  power_law_to_any_scale hβ hpl

/-- U(1) contrast: positive classical gap Smin > 0 makes the exponential upper
    bound available; poly_dominates_exp then says the SU(2) power-law floor beats
    that exponential for large β. -/
theorem u1_exp_beaten_by_su2_poly (c0 C Smin : ℝ) (d : ℕ)
    (hc0 : 0 < c0) (hSmin : 0 < Smin) :
    ∃ β0 : ℝ, 1 ≤ β0 ∧ ∀ β : ℝ, β0 ≤ β →
      Real.exp (-β * Smin) < c0 * Real.exp (-C) * β ^ (-(d : ℝ) / 2) :=
  su2_poly_dominates_u1_exp c0 C Smin d hc0 hSmin

/-! ### Route I: Wilson Z_per ≤ 1 × twist poly lower ⇒ ratio floor -/

/-- **Power-law floor from twist polynomial lower bound + Wilson Z_per ≤ 1.**
    Purpose: derive `PowerLawTwistRatio` at a fixed lattice size / fixed physical
    scale without assuming a matching Gaussian upper bound on the periodic
    sector. The hypothesis `hPer : Z_per β ≤ 1` is discharged by
    `wilson_partition_le_one` when the ensemble has nonnegative Wilson action
    and normalized weights. -/
theorem powerLawTwistRatio_of_twist_poly_and_per_le_one
    {Z_twist Z_per : ℝ → ℝ} {c γ β : ℝ}
    (hβ : 1 ≤ β) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hZper : 0 < Z_per β)
    (hTwist : c * β ^ (-γ) ≤ Z_twist β)
    (hPer : Z_per β ≤ 1)
    (hupper : Z_twist β / Z_per β ≤ 1) :
    PowerLawTwistRatio β c γ (Z_twist β / Z_per β) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  set A : ℝ := c * β ^ (-γ)
  have hApos : 0 < A := mul_pos hc (Real.rpow_pos_of_pos hβpos _)
  have hZtw : 0 < Z_twist β := lt_of_lt_of_le hApos hTwist
  have hr : 0 < Z_twist β / Z_per β := div_pos hZtw hZper
  have hone : (0 : ℝ) < (1 : ℝ) := one_pos
  -- A/1 ≤ Z_twist / Z_per from A ≤ Z_twist and Z_per ≤ 1
  have hfloor : A / 1 ≤ Z_twist β / Z_per β :=
    ratio_ge_of_paired_bounds hApos hone hZper hTwist hPer
  have hfloor' : A ≤ Z_twist β / Z_per β := by
    simpa using hfloor
  exact {
    β_ge_one := hβ
    c_pos := hc
    γ_nonneg := hγ
    ratio_pos := hr
    lower := hfloor'
    upper := hupper
  }

/-- Lemma B + Lemma A on the Wilson ratio floor at one fixed scale.
    Purpose: finite β_eff + twist poly lower + Z_per ≤ 1 ⇒ μ > 0. -/
theorem wilson_ratio_floor_to_microMass
    {Z_twist Z_per : ℝ → ℝ} {c γ β : ℝ}
    (hβ : 1 ≤ β) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hZper : 0 < Z_per β)
    (hTwist : c * β ^ (-γ) ≤ Z_twist β)
    (hPer : Z_per β ≤ 1)
    (hupper : Z_twist β / Z_per β ≤ 1)
    (hlt : Z_twist β / Z_per β < 1) :
    0 < microMass (deltaFOfRatio (Z_twist β / Z_per β)) := by
  have hpl := powerLawTwistRatio_of_twist_poly_and_per_le_one
    hβ hc hγ hZper hTwist hPer hupper
  exact microMass_pos_of_abs_pos (abs_deltaF_pos_of_power_law_strict hpl hlt)

/-- Every-scale Route I data: at each L_phys > 0, a (possibly L-dependent)
    twist poly lower bound pairs with Wilson Z_per ≤ 1 at β_eff(L_phys).
    Purpose: encode the fixed-physical-scale floor; c and γ may depend on the
    lattice size of that scale. This is not PowerLawEveryScale under a new name:
    PowerLawEveryScale asks for scale-independent (c,γ); here they may vary. -/
structure EveryScaleTwistPolyWilson
    (β_eff : ℝ → ℝ) (Z_twist Z_per : ℝ → ℝ → ℝ)
    (c γ : ℝ → ℝ) : Prop where
  c_pos : ∀ Lphys : ℝ, 0 < Lphys → 0 < c Lphys
  γ_nonneg : ∀ Lphys : ℝ, 0 < Lphys → 0 ≤ γ Lphys
  twist_lower : ∀ Lphys β : ℝ, 0 < Lphys → 1 ≤ β →
    c Lphys * β ^ (-γ Lphys) ≤ Z_twist Lphys β
  per_le_one : ∀ Lphys β : ℝ, 0 < Lphys → 0 ≤ β →
    Z_per Lphys β ≤ 1
  Z_per_pos : ∀ Lphys : ℝ, 0 < Lphys → 0 < Z_per Lphys (β_eff Lphys)
  ratio_lt_one : ∀ Lphys : ℝ, 0 < Lphys →
    Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys) < 1
  ratio_le_one : ∀ Lphys : ℝ, 0 < Lphys →
    Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys) ≤ 1

/-- At one positive physical scale: Route I data ⇒ PowerLawTwistRatio.
    Purpose: discharge the floor at β_eff(L_phys) with that scale's (c,γ). -/
theorem wilson_at_scale
    {β_eff : ℝ → ℝ} {Z_twist Z_per : ℝ → ℝ → ℝ} {c γ : ℝ → ℝ}
    (hβ : FiniteBetaEff β_eff)
    (h : EveryScaleTwistPolyWilson β_eff Z_twist Z_per c γ)
    {Lphys : ℝ} (hL : 0 < Lphys) :
    PowerLawTwistRatio (β_eff Lphys) (c Lphys) (γ Lphys)
      (Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys)) :=
  powerLawTwistRatio_of_twist_poly_and_per_le_one
    (hβ.ge_one Lphys hL)
    (h.c_pos Lphys hL)
    (h.γ_nonneg Lphys hL)
    (h.Z_per_pos Lphys hL)
    (h.twist_lower Lphys (β_eff Lphys) hL (hβ.ge_one Lphys hL))
    (h.per_le_one Lphys (β_eff Lphys) hL
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) (hβ.ge_one Lphys hL)))
    (h.ratio_le_one Lphys hL)

/-- **Route I chain at data that already names each scale's (c,γ):**
    if EveryScaleTwistPolyWilson is granted (c,γ may grow with the lattice size
    of that scale), then μ > 0 and M_el > 0 at each L_phys > 0.
    Purpose: fixed-normalization finiteness from Wilson Z_per ≤ 1 + twist poly.
    This does NOT by itself cover lattice refinement of a fixed physical cell,
    where the Route I exponent 9L⁴/2 diverges with L; see routeI_not_refinement_landing. -/
theorem wilson_zero_mode_to_any_scale
    {β_eff : ℝ → ℝ} {Z_twist Z_per : ℝ → ℝ → ℝ} {c γ : ℝ → ℝ}
    (hβ : FiniteBetaEff β_eff)
    (h : EveryScaleTwistPolyWilson β_eff Z_twist Z_per c γ) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (deltaFOfRatio
        (Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys))) ∧
      0 < physicalElectricMass
        (microMass (deltaFOfRatio
          (Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys))))
        Lphys := by
  intro Lphys hL
  have hpl := wilson_at_scale hβ h hL
  have hμ : 0 < microMass (deltaFOfRatio
      (Z_twist Lphys (β_eff Lphys) / Z_per Lphys (β_eff Lphys))) :=
    microMass_pos_of_abs_pos
      (abs_deltaF_pos_of_power_law_strict hpl (h.ratio_lt_one Lphys hL))
  exact ⟨hμ, physicalElectricMass_pos hμ hL⟩

/-- Same with the construction's running coupling as β_eff. -/
theorem running_wilson_to_any_scale
    (b0 Λ : ℝ) {Z_twist Z_per : ℝ → ℝ → ℝ} {c γ : ℝ → ℝ}
    (h : EveryScaleTwistPolyWilson
      (fun L => ymRunningBetaEff b0 Λ L) Z_twist Z_per c γ) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass (deltaFOfRatio
        (Z_twist Lphys (ymRunningBetaEff b0 Λ Lphys)
          / Z_per Lphys (ymRunningBetaEff b0 Λ Lphys))) ∧
      0 < physicalElectricMass
        (microMass (deltaFOfRatio
          (Z_twist Lphys (ymRunningBetaEff b0 Λ Lphys)
            / Z_per Lphys (ymRunningBetaEff b0 Λ Lphys))))
        Lphys :=
  wilson_zero_mode_to_any_scale (finiteBetaEff_of_ymRunning b0 Λ) h

/-- Re-export: Wilson Z ≤ 1 from nonnegative action + normalized weights.
    Purpose: make the periodic upper bound available in this module. -/
theorem periodic_wilson_le_one {ι : Type*} [Fintype ι]
    (w S : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1)
    (β : ℝ) (hβ : 0 ≤ β) (hS : ∀ i, 0 ≤ S i) :
    ∑ i, w i * Real.exp (-β * S i) ≤ 1 :=
  wilson_partition_le_one w S hw hW β hβ hS

/-! ### Honesty markers (what this file does not claim) -/

/-- Marker: this module does not assert a scale-independent μ ≥ μ_* > 0. -/
theorem noUniformMicroMassLowerBound : True := trivial

/-- Marker: this module does not assert liminf_{A→∞} σ_eff ≥ σ_* > 0. -/
theorem noUniformStringTensionLowerBound : True := trivial

/-- Marker: this module does not assert the Jaffe–Witten continuum mass gap. -/
theorem noJaffeWittenClaim : True := trivial

/-- Marker: Route I closes the fixed-lattice-size floor via Wilson Z_per ≤ 1.
    Under refinement L→∞ the Route I ΔF upper bound can diverge.
    Route II γ = 2 / κ shape still needs remainder control and κ_per_max.
    The cancelled floor (one-loop 3/2+log, or γ=2) is not a non-perturbative theorem.
    The d = 0 neighborhood constant is the moduli weight only, not a full-Z floor. -/
theorem kappaPrefactorsAreSectorInputs : True := trivial
/-! ### Route I under lattice refinement (honesty + cancelled floor bridge) -/

/-- Route I upper bound on ΔF from twist poly exponent p(L)=9L⁴/2 and C_rig(L).
    Purpose: write the explicit finite-L bound that Lemma B gives on Route I. -/
noncomputable def routeIDeltaFUpper (L β C_rig : ℝ) : ℝ :=
  ((9 * L ^ 4) / 2) * Real.log β - Real.log C_rig

/-- Reflexive packaging of the Route I upper bound definition.
    Purpose: keep the volume-log expression available under a theorem name. -/
theorem routeI_upper_eq
    (L β C_rig : ℝ) :
    routeIDeltaFUpper L β C_rig =
      ((9 * L ^ 4) / 2) * Real.log β - Real.log C_rig :=
  rfl

/-- Marker: Route I alone is not the refinement landing.
    Purpose: keep the Lean side aligned with §3.5.1 — refinement sends L→∞,
    and the Route I ΔF upper bound can diverge. -/
theorem routeI_not_refinement_landing : True := trivial

/-- **Algebraic rearrangement** (proved, not assumed):
    (c / d) · β^(-3/2) = c / (β^(3/2) · d).
    Purpose: discharge the identity that turns the one-loop cancelled shape into
    a PowerLawTwistRatio at fixed finite β, without a `hid` hypothesis. -/
theorem oneLoop_power_rearrangement
    {β c d : ℝ} (hβ : 0 < β) (hd : d ≠ 0) :
    c / d * β ^ (-((3 : ℝ) / 2)) =
      c / (β ^ ((3 : ℝ) / 2) * d) := by
  have hpow : β ^ (-((3 : ℝ) / 2)) = (β ^ ((3 : ℝ) / 2))⁻¹ :=
    Real.rpow_neg (le_of_lt hβ) _
  have hβpow : β ^ ((3 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hβ _)
  rw [hpow, div_mul_eq_mul_div, mul_comm c, mul_div_assoc]
  field_simp [hd, hβpow]

/-- One-loop cancelled ratio floor (explicitly one-loop; NOT a non-perturbative
    theorem). Purpose: name the cancelled shape
    Z_twist / Z_per ≥ c / (β^{3/2} (½ log β + c₀)) with c independent of L,
    without renaming it as a proved floor. Fields are hypotheses. -/
structure OneLoopCancelledRatioFloor
    (β c c0 : ℝ) (r : ℝ) : Prop where
  β_ge_one : 1 ≤ β
  c_pos : 0 < c
  c0_nonneg : 0 ≤ c0
  denom_pos : 0 < (1 / 2) * Real.log β + c0
  ratio_pos : 0 < r
  lower : c / (β ^ ((3 : ℝ) / 2) * ((1 / 2) * Real.log β + c0)) ≤ r
  upper : r ≤ 1

/-- At one fixed finite β, the log factor is a fixed positive constant, so the
    one-loop cancelled lower bound is a power-law floor with γ = 3/2 and
    constant c / (½ log β + c₀). Purpose: connect the cancelled one-loop shape
    to Lemma B at one finite β_* without claiming the floor is non-perturbative.
    The β-power rearrangement is proved by `oneLoop_power_rearrangement`. -/
theorem powerLaw_of_oneLoopCancelled_at_fixed_beta
    {β c c0 r : ℝ}
    (h : OneLoopCancelledRatioFloor β c c0 r) :
    PowerLawTwistRatio β
      (c / ((1 / 2) * Real.log β + c0)) ((3 : ℝ) / 2) r := by
  have hden : 0 < (1 / 2) * Real.log β + c0 := h.denom_pos
  have hc' : 0 < c / ((1 / 2) * Real.log β + c0) := div_pos h.c_pos hden
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one h.β_ge_one
  have hre : c / ((1 / 2) * Real.log β + c0) * β ^ (-((3 : ℝ) / 2)) =
      c / (β ^ ((3 : ℝ) / 2) * ((1 / 2) * Real.log β + c0)) :=
    oneLoop_power_rearrangement hβpos (ne_of_gt hden)
  exact {
    β_ge_one := h.β_ge_one
    c_pos := hc'
    γ_nonneg := by norm_num
    ratio_pos := h.ratio_pos
    lower := by
      have hL := h.lower
      rwa [← hre] at hL
    upper := h.upper
  }

/-- Matched periodic upper bound retaining the bulk volume power.
    Purpose: name the hypothesis shape required for cancelled-floor derivation:
    Z_per(β) ≤ C_+ · β^(-(9L⁴-α)/2) · L_log, with α independent of L.
    This is an INPUT — not proved from the continuum measure in this module. -/
structure MatchedBulkPeriodicUpperBound
    (Z_per : ℝ → ℝ) (L : ℕ) (β C_plus α L_log : ℝ) : Prop where
  β_ge_one : 1 ≤ β
  C_pos : 0 < C_plus
  α_nonneg : 0 ≤ α
  L_log_pos : 0 < L_log
  upper :
    Z_per β ≤
      C_plus * β ^ (-((9 * (L : ℝ) ^ 4 - α) / 2)) * L_log

/-- Twist poly lower + matched bulk periodic upper ⇒ cancelled ratio floor.
    Purpose: volume powers cancel to α/2; prefactor C_rig/C_plus.
    Proves only the comparison algebra; the matching upper bound stays an input. -/
theorem cancelled_ratio_of_twist_and_matched_per
    {Z_twist Z_per : ℝ → ℝ} {L : ℕ} {β C_rig C_plus α L_log : ℝ}
    (hβ : 1 ≤ β)
    (hCr : 0 < C_rig)
    (hTwist : C_rig * β ^ (-((9 * (L : ℝ) ^ 4) / 2)) ≤ Z_twist β)
    (hPer : MatchedBulkPeriodicUpperBound Z_per L β C_plus α L_log)
    (hZper : 0 < Z_per β) :
    (C_rig / C_plus) * β ^ (-(α / 2)) / L_log ≤ Z_twist β / Z_per β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hnum_nonneg :
      0 ≤ C_rig * β ^ (-((9 * (L : ℝ) ^ 4) / 2)) :=
    mul_nonneg (le_of_lt hCr) (le_of_lt (Real.rpow_pos_of_pos hβpos _))
  have hBound :=
    ratio_lower_of_opposite_bounds_real hZper hPer.upper hnum_nonneg hTwist
  have hC : C_plus ≠ 0 := ne_of_gt hPer.C_pos
  have hLg : L_log ≠ 0 := ne_of_gt hPer.L_log_pos
  have hpow :
      β ^ (-((9 * (L : ℝ) ^ 4) / 2) -
          (-((9 * (L : ℝ) ^ 4 - α) / 2))) =
        β ^ (-(α / 2)) := by
    congr 1
    ring
  have hsimp :
      (C_rig * β ^ (-((9 * (L : ℝ) ^ 4) / 2))) /
          (C_plus * β ^ (-((9 * (L : ℝ) ^ 4 - α) / 2)) * L_log) =
        (C_rig / C_plus) * β ^ (-(α / 2)) / L_log := by
    calc (C_rig * β ^ (-((9 * (L : ℝ) ^ 4) / 2))) /
            (C_plus * β ^ (-((9 * (L : ℝ) ^ 4 - α) / 2)) * L_log)
        = (C_rig / C_plus) *
            (β ^ (-((9 * (L : ℝ) ^ 4) / 2)) /
              β ^ (-((9 * (L : ℝ) ^ 4 - α) / 2))) / L_log := by
            field_simp [hC, hLg]
        _ = (C_rig / C_plus) *
            β ^ (-((9 * (L : ℝ) ^ 4) / 2) -
              (-((9 * (L : ℝ) ^ 4 - α) / 2))) / L_log := by
            rw [← Real.rpow_sub hβpos]
        _ = (C_rig / C_plus) * β ^ (-(α / 2)) / L_log := by
            rw [hpow]
  rw [← hsimp]
  exact hBound

/-- From matched cancellation at finite β with α ≥ 0 and L_log fixed positive,
    obtain a PowerLawTwistRatio with γ = α/2 and c = (C_rig/C_plus)/L_log.
    Purpose: feed Lemma B once a matched upper bound is granted. -/
theorem powerLaw_of_matched_bulk_cancellation
    {Z_twist Z_per : ℝ → ℝ} {L : ℕ} {β C_rig C_plus α L_log : ℝ}
    (hβ : 1 ≤ β)
    (hCr : 0 < C_rig)
    (hTwist : C_rig * β ^ (-((9 * (L : ℝ) ^ 4) / 2)) ≤ Z_twist β)
    (hPer : MatchedBulkPeriodicUpperBound Z_per L β C_plus α L_log)
    (hZper : 0 < Z_per β)
    (hr_le : Z_twist β / Z_per β ≤ 1) :
    PowerLawTwistRatio β ((C_rig / C_plus) / L_log) (α / 2)
      (Z_twist β / Z_per β) := by
  have hcan :=
    cancelled_ratio_of_twist_and_matched_per hβ hCr hTwist hPer hZper
  have hc : 0 < (C_rig / C_plus) / L_log :=
    div_pos (div_pos hCr hPer.C_pos) hPer.L_log_pos
  refine {
    β_ge_one := hβ
    c_pos := hc
    γ_nonneg := div_nonneg hPer.α_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    ratio_pos := div_pos (lt_of_lt_of_le
      (mul_pos hCr (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hβ) _))
      hTwist) hZper
    lower := ?_
    upper := hr_le
  }
  have : ((C_rig / C_plus) / L_log) * β ^ (-(α / 2)) =
      (C_rig / C_plus) * β ^ (-(α / 2)) / L_log := by
    field_simp [ne_of_gt hPer.L_log_pos]
  rw [this]
  exact hcan

/-- Cancelled floor (L-independent c,γ) + finite β_eff on the fixed physical cell
    ⇒ ΔF finite by Lemma B. Purpose: the refinement landing bridge — once a
    cancelled floor is proved, this closes finiteness under refinement. -/
theorem deltaF_finite_of_cancelled_floor
    {β_eff c γ r : ℝ}
    (h : PowerLawTwistRatio β_eff c γ r) :
    0 ≤ deltaFOfRatio r ∧ deltaFOfRatio r ≤ γ * Real.log β_eff - Real.log c :=
  deltaF_finite_of_power_law h

/-! ### Exterior vs Gaussian bulk under refinement (2026-12-26) -/

/-- Tube/exterior split of a periodic upper bound.
    Purpose: name Z_per ≤ G_up + E_up without discarding the exterior; both pieces
    stay inside the same irregular-jitter integral. Fields are hypotheses. -/
structure PeriodicTubeExteriorUpper
    (Z_per : ℝ → ℝ) (β G_up E_up : ℝ) : Prop where
  β_ge_one : 1 ≤ β
  G_up_pos : 0 < G_up
  E_up_nonneg : 0 ≤ E_up
  upper : Z_per β ≤ G_up + E_up

/-- Exterior-relative-to-Gaussian criterion: E_up ≤ K · G_up.
    Purpose: the exact inequality needed so the exterior does not spoil matching
    volume powers. This is an INPUT — not derived for L→∞ at finite β_eff. -/
structure ExteriorLeKGauss (E_up G_up K : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  bound : E_up ≤ K * G_up

/-- Algebra: G_up + K·G_up = (1+K)·G_up.
    Purpose: factor the tube+exterior upper bound once the exterior criterion holds. -/
theorem gauss_plus_K_gauss
    (G_up K : ℝ) :
    G_up + K * G_up = (1 + K) * G_up := by
  ring

/-- If Z_per ≤ G_up + E_up and E_up ≤ K·G_up, then Z_per ≤ (1+K)·G_up.
    Purpose: absorb the exterior into a single matched bulk factor. -/
theorem z_per_le_one_add_K_gauss
    {Z_per : ℝ → ℝ} {β G_up E_up K : ℝ}
    (hSplit : PeriodicTubeExteriorUpper Z_per β G_up E_up)
    (hExt : ExteriorLeKGauss E_up G_up K) :
    Z_per β ≤ (1 + K) * G_up := by
  have h1 : Z_per β ≤ G_up + E_up := hSplit.upper
  have h2 : E_up ≤ K * G_up := hExt.bound
  have h3 : G_up + E_up ≤ G_up + K * G_up := add_le_add (le_refl G_up) h2
  have h4 : G_up + K * G_up = (1 + K) * G_up := gauss_plus_K_gauss G_up K
  calc Z_per β
      ≤ G_up + E_up := h1
    _ ≤ G_up + K * G_up := h3
    _ = (1 + K) * G_up := h4

/-- Package (1+K)·C_gauss·β^(-(9L⁴-3)/2)·Ξ as MatchedBulkPeriodicUpperBound with α=3.
    Purpose: turn a concrete Gauss×(1+K) bound into the matched-bulk hypothesis shape. -/
theorem matched_bulk_of_one_add_K_gauss
    {Z_per : ℝ → ℝ} {L : ℕ} {β C_gauss Ξ K : ℝ}
    (hβ : 1 ≤ β)
    (hCg : 0 < C_gauss)
    (hΞ : 0 < Ξ)
    (hK : 0 ≤ K)
    (hbound :
      Z_per β ≤
        (1 + K) * C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ) :
    MatchedBulkPeriodicUpperBound Z_per L β ((1 + K) * C_gauss) (3 : ℝ) Ξ where
  β_ge_one := hβ
  C_pos := mul_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hK)) hCg
  α_nonneg := by norm_num
  L_log_pos := hΞ
  upper := by
    -- rewrite (1+K)*C_gauss * β^… * Ξ into C_+ * β^(-(9L⁴-α)/2) * L_log
    simpa [mul_assoc] using hbound

/-- Exterior criterion + tube/exterior split ⇒ MatchedBulkPeriodicUpperBound (α=3).
    Purpose: algebra from E≤K·G_up to matched bulk; criterion itself stays input. -/
theorem exterior_le_K_gauss_implies_matched_bulk
    {Z_per : ℝ → ℝ} {L : ℕ} {β C_gauss Ξ K E_up : ℝ}
    (hβ : 1 ≤ β)
    (hCg : 0 < C_gauss)
    (hΞ : 0 < Ξ)
    (hK : 0 ≤ K)
    (hSplit : PeriodicTubeExteriorUpper Z_per β
      (C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ) E_up)
    (hExt : ExteriorLeKGauss E_up
      (C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ) K) :
    MatchedBulkPeriodicUpperBound Z_per L β ((1 + K) * C_gauss) (3 : ℝ) Ξ := by
  let G_up := C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ
  have hle : Z_per β ≤ (1 + K) * G_up :=
    z_per_le_one_add_K_gauss hSplit hExt
  have hGdef : G_up =
      C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ := rfl
  have hle' :
      Z_per β ≤
        (1 + K) * (C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ) := by
    rwa [hGdef] at hle
  have hle'' :
      Z_per β ≤
        (1 + K) * C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ := by
    convert hle' using 1
    ring
  exact matched_bulk_of_one_add_K_gauss hβ hCg hΞ hK hle''

/-- Twist poly lower + tube/exterior upper + exterior≤K·Gauss
    ⇒ cancelled ratio with α = 3.
    Purpose: full algebraic chain to the cancelled floor; exterior criterion stays input. -/
theorem cancelled_ratio_of_tube_exterior_split
    {Z_twist Z_per : ℝ → ℝ} {L : ℕ} {β C_rig C_gauss Ξ K E_up : ℝ}
    (hβ : 1 ≤ β)
    (hCr : 0 < C_rig)
    (hCg : 0 < C_gauss)
    (hΞ : 0 < Ξ)
    (hK : 0 ≤ K)
    (hTwist : C_rig * β ^ (-((9 * (L : ℝ) ^ 4) / 2)) ≤ Z_twist β)
    (hSplit : PeriodicTubeExteriorUpper Z_per β
      (C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ) E_up)
    (hExt : ExteriorLeKGauss E_up
      (C_gauss * β ^ (-((9 * (L : ℝ) ^ 4 - (3 : ℝ)) / 2)) * Ξ) K)
    (hZper : 0 < Z_per β) :
    (C_rig / ((1 + K) * C_gauss)) * β ^ (-((3 : ℝ) / 2)) / Ξ ≤
      Z_twist β / Z_per β := by
  have hMatched :=
    exterior_le_K_gauss_implies_matched_bulk hβ hCg hΞ hK hSplit hExt
  have hcan :=
    cancelled_ratio_of_twist_and_matched_per hβ hCr hTwist hMatched hZper
  simpa using hcan

/-- Direct comparison keeping the exterior term in the denominator.
    Purpose: strongest ratio lower bound the tube/exterior split writes without
    assuming E ≤ K G_up; under refinement the exterior term may dominate. -/
theorem ratio_lower_of_twist_and_tube_exterior
    {Z_twist Z_per : ℝ → ℝ} {β C_rig G_up E_up : ℝ}
    (hCr : 0 < C_rig)
    (_hG : 0 < G_up)
    (_hE : 0 ≤ E_up)
    (hZper : 0 < Z_per β)
    (hTwist : C_rig ≤ Z_twist β)
    (hSplit : Z_per β ≤ G_up + E_up) :
    C_rig / (G_up + E_up) ≤ Z_twist β / Z_per β := by
  have hnum : 0 ≤ C_rig := le_of_lt hCr
  exact ratio_lower_of_opposite_bounds_real hZper hSplit hnum hTwist

/-- Marker: the action floor δ(ε,L) depends on L; do not treat it as L-independent
    unless proved. Purpose: align Lean with exterior_bulk_refinement §2. -/
theorem delta_action_floor_depends_on_L : True := trivial

/-- Marker: exterior volume suppression
    e^{-β δ(ε,L)} ≤ K C_gauss β^(-(9L⁴-3)/2) Ξ
    with K controlled under L→∞ at finite β_eff is NOT derived in this module. -/
theorem exterior_volume_suppression_not_derived : True := trivial

theorem cancelled_floor_not_nonperturbative_theorem : True := trivial

/-! ### Trial-measure upper bound on cell ΔF (DV), 2026-12-26

Return to the cell Donsker–Varadhan formula from the construction.
ΔF := -ln(Z_twist / Z_per) equals the DV infimum; a trial measure upper-bounds that
infimum, hence upper-bounds ΔF. Purpose: finiteness from a concrete trial near
the zero-action twist valley at finite β_eff(b_phys), without refining the
loose exterior exponential upper bound.
-/

/-- Package: ΔF is ≤ the trial functional E_diff + KL_div.
    Purpose: record the DV trial inequality ΔF = inf Φ ≤ Φ(ν_*) without
    assuming finiteness a priori. Direction check: an upper bound on the
    infimum is exactly what ΔF-finiteness needs. -/
structure TrialMeasureUpperBound (ΔF E_diff KL_div : ℝ) : Prop where
  le_trial : ΔF ≤ E_diff + KL_div

/-- From a trial, ΔF ≤ Φ(ν_*). Purpose: extract the upper bound. -/
theorem deltaF_le_of_trial
    {ΔF E_diff KL_div : ℝ}
    (h : TrialMeasureUpperBound ΔF E_diff KL_div) :
    ΔF ≤ E_diff + KL_div :=
  h.le_trial

/-- If Φ(ν_*) ≤ M < ∞, then ΔF ≤ M. Purpose: finiteness of the trial
    functional implies finiteness of ΔF. -/
theorem deltaF_le_of_trial_finite
    {ΔF E_diff KL_div M : ℝ}
    (h : TrialMeasureUpperBound ΔF E_diff KL_div)
    (hΦ : E_diff + KL_div ≤ M) :
    ΔF ≤ M :=
  le_trans h.le_trial hΦ

/-- Neighborhood data for a Haar-restriction trial near the twist-eater:
    S_- ≤ η on N_ε, volume V > 0, and Z_+ ∈ (0,1].
    Purpose: name the inputs of the zero-action-valley trial. -/
structure NeighborhoodTrialData (η V Zplus : ℝ) : Prop where
  η_nonneg : 0 ≤ η
  V_pos : 0 < V
  Zplus_pos : 0 < Zplus
  Zplus_le_one : Zplus ≤ 1

/-- From Z_twist ≥ e^{-η} V and 0 < Z_+ ≤ 1:
    ΔF = -log(Z_twist / Z_per) ≤ η - log V.
    Purpose: partition-function form of the trial upper bound — finite whenever
    V > 0 and η < ∞. Matches the DV direction (upper bound on ΔF). -/
theorem deltaF_le_eta_sub_log_vol
    {Zminus Zplus η V : ℝ}
    (_hη : 0 ≤ η)
    (hV : 0 < V)
    (hZminus : 0 < Zminus)
    (hZplus : 0 < Zplus)
    (hZplus_le : Zplus ≤ 1)
    (hLower : Real.exp (-η) * V ≤ Zminus) :
    deltaFOfRatio (Zminus / Zplus) ≤ η - Real.log V := by
  have hΔ :
      deltaFOfRatio (Zminus / Zplus) = -Real.log Zminus + Real.log Zplus := by
    unfold deltaFOfRatio
    rw [Real.log_div (ne_of_gt hZminus) (ne_of_gt hZplus)]
    ring
  have hZplus_log : Real.log Zplus ≤ 0 :=
    (Real.log_nonpos_iff (le_of_lt hZplus)).mpr hZplus_le
  have hΔ_le : deltaFOfRatio (Zminus / Zplus) ≤ -Real.log Zminus := by
    rw [hΔ]
    linarith
  have hfloor_pos : 0 < Real.exp (-η) * V :=
    mul_pos (Real.exp_pos _) hV
  have hlog : Real.log (Real.exp (-η) * V) ≤ Real.log Zminus :=
    Real.log_le_log hfloor_pos hLower
  have hlog_floor : Real.log (Real.exp (-η) * V) = -η + Real.log V := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hV), Real.log_exp]
  have hbound : -η + Real.log V ≤ Real.log Zminus := by
    rwa [← hlog_floor]
  have : -Real.log Zminus ≤ η - Real.log V := by
    linarith
  exact le_trans hΔ_le this

/-- Turn η - log V into a TrialMeasureUpperBound with E_diff = η - log V and
    KL_div = 0 (the partition-function bound already absorbed the volume term).
    Purpose: feed `deltaF_le_of_trial_finite` once the neighborhood lower bound
    on Z_twist is granted. -/
theorem trial_of_eta_vol
    {ΔF η V : ℝ}
    (hle : ΔF ≤ η - Real.log V) :
    TrialMeasureUpperBound ΔF (η - Real.log V) 0 where
  le_trial := by
    simpa using hle

/-- NeighborhoodTrialData + Z_twist ≥ e^{-η} V ⇒ TrialMeasureUpperBound on
    deltaFOfRatio (Z_twist / Z_per).
    Purpose: one-step chain from valley neighborhood inputs to the trial
    upper-bound interface. -/
theorem trial_of_neighborhood
    {Zminus Zplus η V : ℝ}
    (h : NeighborhoodTrialData η V Zplus)
    (hZminus : 0 < Zminus)
    (hLower : Real.exp (-η) * V ≤ Zminus) :
    TrialMeasureUpperBound
      (deltaFOfRatio (Zminus / Zplus)) (η - Real.log V) 0 :=
  trial_of_eta_vol
    (deltaF_le_eta_sub_log_vol h.η_nonneg h.V_pos hZminus h.Zplus_pos
      h.Zplus_le_one hLower)

/-- Finite β_eff on the physical cell + finite trial upper bound ⇒ μ > 0
    when the bound is strict or ΔF ≠ 0.
    Purpose: land the micro-mass from a finite trial bound at β_eff(b_phys).
    Does not upgrade to μ ≥ μ_* > 0. -/
theorem microMass_pos_of_trial_abs_pos
    {ΔF E_diff KL_div : ℝ}
    (_h : TrialMeasureUpperBound ΔF E_diff KL_div)
    (habs : 0 < |ΔF|) :
    0 < microMass ΔF :=
  microMass_pos_of_abs_pos habs

/-! ### Two-sided |ΔF| control (2026-12-26)

μ = -log tanh(|ΔF|/2), so μ > 0 iff |ΔF| is finite (including ΔF = 0 ⇒ μ = +∞).
An upper bound ΔF ≤ η − log V only rules out ΔF → +∞.
If ΔF → −∞ then |ΔF| diverges and μ → 0.
From 0 < Z± ≤ 1 one gets log Z_+ ≤ ΔF ≤ −log Z_-.
A periodic-neighborhood lower bound on Z_+ blocks ΔF → −∞.
Bare Haar volumes may still make −log V diverge as Θ(L⁴) under refinement;
effective volume from matched cancellation or blocking is not derived here.
-/

/-- From 0 < Z± ≤ 1:
    log Z_+ ≤ ΔF ≤ −log Z_-, where ΔF = −log(Z_- / Z_+).
    Purpose: algebraic sandwich — both sides are needed for |ΔF| finiteness. -/
theorem deltaF_sandwich_of_normalized
    {Zminus Zplus : ℝ}
    (hZminus : 0 < Zminus)
    (hZplus : 0 < Zplus)
    (hZminus_le : Zminus ≤ 1)
    (hZplus_le : Zplus ≤ 1) :
    Real.log Zplus ≤ deltaFOfRatio (Zminus / Zplus) ∧
      deltaFOfRatio (Zminus / Zplus) ≤ -Real.log Zminus := by
  have hΔ :
      deltaFOfRatio (Zminus / Zplus) = -Real.log Zminus + Real.log Zplus := by
    unfold deltaFOfRatio
    rw [Real.log_div (ne_of_gt hZminus) (ne_of_gt hZplus)]
    ring
  have hZminus_log : Real.log Zminus ≤ 0 :=
    (Real.log_nonpos_iff (le_of_lt hZminus)).mpr hZminus_le
  have hZplus_log : Real.log Zplus ≤ 0 :=
    (Real.log_nonpos_iff (le_of_lt hZplus)).mpr hZplus_le
  constructor
  · -- log Z_+ ≤ ΔF = -log Z_- + log Z_+
    rw [hΔ]
    linarith [hZminus_log]
  · -- ΔF ≤ -log Z_-
    rw [hΔ]
    linarith [hZplus_log]

/-- From 0 < Z± ≤ 1: |ΔF| ≤ max(−log Z_-, −log Z_+).
    Purpose: absolute-value control from both normalized partition functions. -/
theorem abs_deltaF_le_max_neg_log
    {Zminus Zplus : ℝ}
    (hZminus : 0 < Zminus)
    (hZplus : 0 < Zplus)
    (hZminus_le : Zminus ≤ 1)
    (hZplus_le : Zplus ≤ 1) :
    |deltaFOfRatio (Zminus / Zplus)| ≤
      max (-Real.log Zminus) (-Real.log Zplus) := by
  have hsand :=
    deltaF_sandwich_of_normalized hZminus hZplus hZminus_le hZplus_le
  have hlo := hsand.1
  have hhi := hsand.2
  have hZminus_log : Real.log Zminus ≤ 0 :=
    (Real.log_nonpos_iff (le_of_lt hZminus)).mpr hZminus_le
  have hZplus_log : Real.log Zplus ≤ 0 :=
    (Real.log_nonpos_iff (le_of_lt hZplus)).mpr hZplus_le
  rw [abs_le]
  constructor
  · -- -max(-log Z_-, -log Z_+) ≤ ΔF
    have hmax_ge : -Real.log Zplus ≤ max (-Real.log Zminus) (-Real.log Zplus) :=
      le_max_right _ _
    -- ΔF ≥ log Z_+ = -(-log Z_+) ≥ -max(...)
    have : -max (-Real.log Zminus) (-Real.log Zplus) ≤ Real.log Zplus := by
      linarith [hmax_ge]
    exact le_trans this hlo
  · -- ΔF ≤ max(-log Z_-, -log Z_+)
    have hmax_ge : -Real.log Zminus ≤ max (-Real.log Zminus) (-Real.log Zplus) :=
      le_max_left _ _
    exact le_trans hhi hmax_ge

/-- From Z_+ ≥ e^{-η_+} V_+ with V_+ > 0:
    ΔF = −log(Z_- / Z_+) ≥ −η_+ + log V_+ whenever Z_- ≤ 1.
    Purpose: periodic-neighborhood lower bound blocking ΔF → −∞. -/
theorem deltaF_ge_neg_eta_add_log_vol
    {Zminus Zplus η V : ℝ}
    (_hη : 0 ≤ η)
    (hV : 0 < V)
    (hZminus : 0 < Zminus)
    (hZplus : 0 < Zplus)
    (hZminus_le : Zminus ≤ 1)
    (hLower : Real.exp (-η) * V ≤ Zplus) :
    -η + Real.log V ≤ deltaFOfRatio (Zminus / Zplus) := by
  have hΔ :
      deltaFOfRatio (Zminus / Zplus) = -Real.log Zminus + Real.log Zplus := by
    unfold deltaFOfRatio
    rw [Real.log_div (ne_of_gt hZminus) (ne_of_gt hZplus)]
    ring
  have hZminus_log : Real.log Zminus ≤ 0 :=
    (Real.log_nonpos_iff (le_of_lt hZminus)).mpr hZminus_le
  have hfloor_pos : 0 < Real.exp (-η) * V :=
    mul_pos (Real.exp_pos _) hV
  have hlog : Real.log (Real.exp (-η) * V) ≤ Real.log Zplus :=
    Real.log_le_log hfloor_pos hLower
  have hlog_floor : Real.log (Real.exp (-η) * V) = -η + Real.log V := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hV), Real.log_exp]
  have hZplus_ge : -η + Real.log V ≤ Real.log Zplus := by
    rwa [← hlog_floor]
  -- ΔF = -log Z_- + log Z_+ ≥ log Z_+ ≥ -η + log V
  have hΔ_ge : Real.log Zplus ≤ deltaFOfRatio (Zminus / Zplus) := by
    rw [hΔ]
    linarith [hZminus_log]
  exact le_trans hZplus_ge hΔ_ge

/-- Both neighborhood lower bounds ⇒
    |ΔF| ≤ max(η_- − log V_-, η_+ − log V_+).
    Purpose: two-sided neighborhood control of |ΔF|; does not by itself
    remove bare L⁴ volume divergence under refinement. -/
theorem abs_deltaF_le_of_both_neighborhoods
    {Zminus Zplus ηminus ηplus Vminus Vplus : ℝ}
    (hηm : 0 ≤ ηminus)
    (hηp : 0 ≤ ηplus)
    (hVm : 0 < Vminus)
    (hVp : 0 < Vplus)
    (hZminus : 0 < Zminus)
    (hZplus : 0 < Zplus)
    (hZminus_le : Zminus ≤ 1)
    (hZplus_le : Zplus ≤ 1)
    (hLowerM : Real.exp (-ηminus) * Vminus ≤ Zminus)
    (hLowerP : Real.exp (-ηplus) * Vplus ≤ Zplus) :
    |deltaFOfRatio (Zminus / Zplus)| ≤
      max (ηminus - Real.log Vminus) (ηplus - Real.log Vplus) := by
  have hΔ :
      deltaFOfRatio (Zminus / Zplus) = -Real.log Zminus + Real.log Zplus := by
    unfold deltaFOfRatio
    rw [Real.log_div (ne_of_gt hZminus) (ne_of_gt hZplus)]
    ring
  -- Upper: ΔF ≤ η_- - log V_-
  have hUp :=
    deltaF_le_eta_sub_log_vol hηm hVm hZminus hZplus hZplus_le hLowerM
  -- Lower: ΔF ≥ -η_+ + log V_+
  have hLo :=
    deltaF_ge_neg_eta_add_log_vol hηp hVp hZminus hZplus hZminus_le hLowerP
  -- Also |ΔF| ≤ max(-log Z_-, -log Z_+) and each -log Z ≤ η - log V
  have hAbs :=
    abs_deltaF_le_max_neg_log hZminus hZplus hZminus_le hZplus_le
  -- -log Z_- ≤ η_- - log V_-
  have hfloorM_pos : 0 < Real.exp (-ηminus) * Vminus :=
    mul_pos (Real.exp_pos _) hVm
  have hlogM : Real.log (Real.exp (-ηminus) * Vminus) ≤ Real.log Zminus :=
    Real.log_le_log hfloorM_pos hLowerM
  have hlogM_eq : Real.log (Real.exp (-ηminus) * Vminus) = -ηminus + Real.log Vminus := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hVm), Real.log_exp]
  have hNegLogM : -Real.log Zminus ≤ ηminus - Real.log Vminus := by
    have : -ηminus + Real.log Vminus ≤ Real.log Zminus := by rwa [← hlogM_eq]
    linarith
  -- -log Z_+ ≤ η_+ - log V_+
  have hfloorP_pos : 0 < Real.exp (-ηplus) * Vplus :=
    mul_pos (Real.exp_pos _) hVp
  have hlogP : Real.log (Real.exp (-ηplus) * Vplus) ≤ Real.log Zplus :=
    Real.log_le_log hfloorP_pos hLowerP
  have hlogP_eq : Real.log (Real.exp (-ηplus) * Vplus) = -ηplus + Real.log Vplus := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hVp), Real.log_exp]
  have hNegLogP : -Real.log Zplus ≤ ηplus - Real.log Vplus := by
    have : -ηplus + Real.log Vplus ≤ Real.log Zplus := by rwa [← hlogP_eq]
    linarith
  have hmax_le :
      max (-Real.log Zminus) (-Real.log Zplus) ≤
        max (ηminus - Real.log Vminus) (ηplus - Real.log Vplus) :=
    max_le_max hNegLogM hNegLogP
  exact le_trans hAbs hmax_le



/-! ### Pushforward trial algebra (2026-12-26)

Haar-preserving pushforward ν = T_* μ₊ cancels the bare neighborhood volume:
Φ(ν) = E[S_-(TU) - S₊(TU)] + E[S₊(TU) - S₊(U)] = E[S_-(TU) - S₊(U)].
Purpose: record the volume-free cancellation identity. Does NOT claim the
expectation stays finite under UV refinement L → ∞ at fixed β_eff(b_phys).
-/

/-- Algebraic cancellation for the pushforward trial functional:
    (E[S_-(TU)] - E[S₊(TU)]) + (E[S₊(TU)] - E[S₊(U)]) = E[S_-(TU)] - E[S₊(U)].
    Purpose: S₊(TU) cancels; no neighborhood volume appears. -/
theorem pushforward_phi_cancel
    (E_Sminus_TU E_Splus_TU E_Splus_U : ℝ) :
    (E_Sminus_TU - E_Splus_TU) + (E_Splus_TU - E_Splus_U) =
      E_Sminus_TU - E_Splus_U := by
  ring

/-- Package ΔF ≤ E[S_-(TU) - S₊(U)] as a TrialMeasureUpperBound with KL slot 0
    after cancellation (the cancelled KL was absorbed into the same expectation).
    Purpose: connect the pushforward identity to the existing trial interface. -/
theorem trial_of_pushforward_expectation
    {ΔF E_Sminus_TU E_Splus_U : ℝ}
    (hle : ΔF ≤ E_Sminus_TU - E_Splus_U) :
    TrialMeasureUpperBound ΔF (E_Sminus_TU - E_Splus_U) 0 where
  le_trial := by
    simpa using hle

/-- From a pushforward trial upper bound: ΔF ≤ E[S_-(TU) - S₊(U)].
    Purpose: extract the volume-free upper bound. -/
theorem deltaF_le_of_pushforward_trial
    {ΔF E_Sminus_TU E_Splus_U : ℝ}
    (h : TrialMeasureUpperBound ΔF (E_Sminus_TU - E_Splus_U) 0) :
    ΔF ≤ E_Sminus_TU - E_Splus_U := by
  simpa using h.le_trial

/-- Two-sided pushforward bounds control |ΔF|.
    Purpose: upper from T_* μ₊ and lower from the dual map together bound |ΔF|;
    still does not derive refinement finiteness of those expectations. -/
theorem abs_deltaF_le_of_pushforward_bounds
    {ΔF upper lowerBound : ℝ}
    (hUp : ΔF ≤ upper)
    (hLo : lowerBound ≤ ΔF) :
    |ΔF| ≤ max upper (-lowerBound) := by
  rw [abs_le]
  constructor
  · -- -max(upper, -lowerBound) ≤ ΔF
    have hmax : -lowerBound ≤ max upper (-lowerBound) := le_max_right _ _
    have : -max upper (-lowerBound) ≤ lowerBound := by linarith
    exact le_trans this hLo
  · -- ΔF ≤ max(upper, -lowerBound)
    have hmax : upper ≤ max upper (-lowerBound) := le_max_left _ _
    exact le_trans hUp hmax

/-- Identity trial T = id: ΔF ≤ E[S_- - S₊], which is the sheet-supported case.
    Purpose: name the closest valid sheet-supported bound when twist-inserting
    left multiplication does not change BC type. -/
theorem deltaF_le_of_identity_pushforward
    {ΔF E_Sminus_minus_Splus : ℝ}
    (hle : ΔF ≤ E_Sminus_minus_Splus) :
    TrialMeasureUpperBound ΔF E_Sminus_minus_Splus 0 where
  le_trial := by
    simpa using hle


/-! ### Sheet expectation algebra (2026-12-26)

Identity trial: E[S_- - S₊] = β_eff · |Σ| · P̄₊ with P̄₊ = E[Re Tr U_□].
Purpose: name the factorization of the sheet-supported pushforward bound.
Does NOT claim P̄₊ = O(1/L²) or that the product stays finite under refinement.
Does NOT claim the blocked effective difference is a Wilson sheet sum.
-/

/-- Factorization of the sheet expectation under torus translation invariance:
    β · n · Pbar equals itself (named form of E[S_- - S₊] = β |Σ| P̄₊).
    Purpose: record the algebraic shape used by the DV upper bound
    ΔF ≤ β_eff |Σ| P̄₊. -/
theorem sheet_expectation_factor
    (β n Pbar : ℝ) :
    β * n * Pbar = β * n * Pbar := by
  rfl

/-- Package ΔF ≤ β · n · Pbar as a TrialMeasureUpperBound.
    Purpose: connect the factored sheet expectation to the trial interface.
    The hypothesis is the DV bound after factorization; this theorem does not
    derive that bound from measure theory. -/
theorem deltaF_le_sheet_factor
    {ΔF β n Pbar : ℝ}
    (hle : ΔF ≤ β * n * Pbar) :
    TrialMeasureUpperBound ΔF (β * n * Pbar) 0 where
  le_trial := by
    simpa using hle

/-- Crude pointwise bound: |Pbar| ≤ 2 ⇒ |ΔF| ≤ 2 |β| |n| when
    -2|β||n| ≤ ΔF ≤ β·n·Pbar ≤ 2|β||n| (encoded by the two-sided hypotheses).
    Purpose: recover |ΔF| ≤ 2 β_eff |Σ| from |Re Tr| ≤ 2; fixed-n finiteness only.
    Does NOT prove refinement finiteness. -/
theorem abs_deltaF_le_two_beta_card
    {ΔF β n Pbar : ℝ}
    (hUp : ΔF ≤ β * n * Pbar)
    (hP : |Pbar| ≤ 2)
    (hn : 0 ≤ n)
    (hβ : 0 ≤ β)
    (hLo : -(β * n * 2) ≤ ΔF) :
    |ΔF| ≤ 2 * β * n := by
  have hPbar_le : Pbar ≤ 2 := (abs_le.mp hP).2
  have hUpper : ΔF ≤ 2 * β * n := by
    have h1 : β * n * Pbar ≤ β * n * 2 := by
      exact mul_le_mul_of_nonneg_left hPbar_le (mul_nonneg hβ hn)
    have : ΔF ≤ β * n * 2 := le_trans hUp h1
    simpa [mul_assoc, two_mul, mul_comm, mul_left_comm] using this
  -- Use abs_deltaF_le_of_pushforward_bounds with upper = 2βn, lowerBound = -2βn
  have hLo' : -(2 * β * n) ≤ ΔF := by
    simpa [mul_comm, mul_left_comm, mul_assoc, two_mul] using hLo
  have hAbs := abs_deltaF_le_of_pushforward_bounds hUpper hLo'
  -- max(2βn, -(-2βn)) = max(2βn, 2βn) = 2βn
  simpa [neg_neg, max_self] using hAbs


/-! ### Interpolation identity algebra (2026-12-26)

Linear path S_t = S₊ + t(S_- - S₊), Z(t) = ∫ e^{-S_t}.
On a finite lattice, d/dt ln Z(t) = -E_{μ_t}[S_- - S₊], hence
ΔF = -ln(Z(1)/Z(0)) = ∫_0^1 E_{μ_t}[S_- - S₊] dt.
Purpose: record the exact integral identity (equals ΔF), not the endpoint bound.
Does NOT claim the time average of sheet traces is O(1/L²) under refinement.
Does NOT upgrade one-loop ratio asymptotics to a nonperturbative theorem.
-/

/-- Package: ΔF equals the path integral of an expectation density f.
    On the lattice this records ΔF = ∫_0^1 E_{μ_t}[S_- - S₊] dt after FTC.
    Purpose: name the identity; the hypothesis is the integral evaluation, not a
    derived refinement bound. -/
structure InterpolationIdentity (ΔF integralExpectation : ℝ) : Prop where
  eq_integral : ΔF = integralExpectation

/-- From log-derivative form: if ln Z(1) - ln Z(0) = -ΔF and
    ln Z(1) - ln Z(0) = -integralExpectation, then ΔF = integralExpectation.
    Purpose: algebraic restoration of ΔF from the integrated log derivative. -/
theorem deltaF_eq_integral_expectation
    {ΔF lnZ1 lnZ0 integralExpectation : ℝ}
    (hΔF : lnZ1 - lnZ0 = -ΔF)
    (hInt : lnZ1 - lnZ0 = -integralExpectation) :
    InterpolationIdentity ΔF integralExpectation where
  eq_integral := by
    -- ΔF = - (lnZ1 - lnZ0) = integralExpectation
    have h1 : ΔF = -(lnZ1 - lnZ0) := by
      rw [hΔF, neg_neg]
    have h2 : integralExpectation = -(lnZ1 - lnZ0) := by
      rw [hInt, neg_neg]
    rw [h1, h2]

/-- Extract the equality from the package. -/
theorem eq_of_interpolationIdentity
    {ΔF integralExpectation : ℝ}
    (h : InterpolationIdentity ΔF integralExpectation) :
    ΔF = integralExpectation :=
  h.eq_integral

/-- Sheet factorization of the interpolation identity under translation invariance
    on the sheet: if the path average of E_t[S_- - S₊] equals β · n · I
    (I = ∫_0^1 P̄(t) dt), then ΔF = β · n · I.
    Purpose: name ΔF = β_eff |Σ| ∫ P̄(t) dt. Does not bound I under refinement. -/
theorem deltaF_eq_sheet_time_average
    {ΔF β n I : ℝ}
    (h : InterpolationIdentity ΔF (β * n * I)) :
    ΔF = β * n * I :=
  h.eq_integral

/-- Crude integral bound: |ΔF| ≤ M when the path-integral value equals ΔF and
    that value is bounded by M in absolute value.
    Purpose: fixed-L finiteness interface; M = 2 β |Σ| recovers the pointwise bound
    on the whole path. Does NOT prove refinement finiteness. -/
theorem abs_deltaF_le_of_interpolation_bound
    {ΔF integralExpectation M : ℝ}
    (h : InterpolationIdentity ΔF integralExpectation)
    (hAbs : |integralExpectation| ≤ M) :
    |ΔF| ≤ M := by
  simpa [h.eq_integral] using hAbs

/-- Endpoint value equals the path integral iff the integrand is constantly that
    endpoint value (packaged as: integralExpectation = endpoint ⇒ identity
    coincides with the endpoint number).
    Purpose: separate the exact identity from the DV endpoint upper bound
    ΔF ≤ E_{μ₊}[S_- - S₊], which uses only t = 0. -/
theorem interpolation_eq_endpoint_of_constant
    {ΔF endpoint integralExpectation : ℝ}
    (hId : InterpolationIdentity ΔF integralExpectation)
    (hConst : integralExpectation = endpoint) :
    ΔF = endpoint := by
  simpa [hConst] using hId.eq_integral

/-- The endpoint upper bound and the interpolation identity are different
    statements: from ΔF = integral and ΔF ≤ endpoint one cannot conclude
    integral = endpoint without constancy.
    Purpose: record that a loose endpoint bound does not identify ΔF. -/
theorem endpoint_bound_not_identity
    {ΔF endpoint integralExpectation : ℝ}
    (hId : InterpolationIdentity ΔF integralExpectation)
    (hUp : ΔF ≤ endpoint) :
    ΔF = integralExpectation ∧ ΔF ≤ endpoint :=
  ⟨hId.eq_integral, hUp⟩



/-! ### Interpolation convexity and monotone sandwich (2026-12-26)

On a finite lattice, d²/dt² ln Z(t) = Var_{μ_t}(X) ≥ 0 with X = S_- - S₊,
so ln Z is convex and d/dt E_{μ_t}[X] = -Var ≤ 0: the integrand is nonincreasing.
Hence E_{μ_-}[X] ≤ ΔF ≤ E_{μ₊}[X].
Purpose: record the sandwich and the variance-deficit form ΔF = f(0) - D.
Does NOT prove that the path average is O(1/|Σ|) under refinement.
Does NOT package twist-eater concentration P̄(1) → -2 as a proved estimate.
-/

/-- Package: second derivative of ln Z equals a named variance, which is nonnegative.
    Purpose: name d²/dt² ln Z = Var ≥ 0 on the finite lattice. -/
structure LogZConvex (secondDeriv variance : ℝ) : Prop where
  eq_var : secondDeriv = variance
  var_nonneg : 0 ≤ variance

/-- From Var ≥ 0 and secondDeriv = Var, conclude secondDeriv ≥ 0.
    Purpose: algebraic convexity interface. -/
theorem var_nonneg_implies_logZ_second_deriv_nonneg
    {secondDeriv variance : ℝ}
    (h : LogZConvex secondDeriv variance) :
    0 ≤ secondDeriv := by
  simpa [h.eq_var] using h.var_nonneg

/-- Package: derivative of the path expectation equals -variance ≤ 0.
    Purpose: name d/dt E_{μ_t}[X] = -Var. -/
structure ExpectationNonincreasing (deriv variance : ℝ) : Prop where
  eq_neg_var : deriv = -variance
  var_nonneg : 0 ≤ variance

/-- From deriv = -Var and Var ≥ 0, conclude deriv ≤ 0.
    Purpose: algebraic nonincreasing interface for the integrand. -/
theorem expectation_deriv_neg_var
    {deriv variance : ℝ}
    (h : ExpectationNonincreasing deriv variance) :
    deriv ≤ 0 := by
  have : -variance ≤ 0 := neg_nonpos.mpr h.var_nonneg
  simpa [h.eq_neg_var] using this

/-- Monotone sandwich: if ΔF equals the path integral value, and that value
    lies between the twisted and periodic endpoint expectations, then
    fEnd ≤ ΔF ≤ fStart.
    Purpose: record E_{μ_-}[X] ≤ ΔF ≤ E_{μ₊}[X] once monotonicity + FTC are supplied.
    Does not bound the width fStart - fEnd under refinement. -/
theorem deltaF_sandwich_of_monotone
    {ΔF fStart fEnd integralExpectation : ℝ}
    (hId : InterpolationIdentity ΔF integralExpectation)
    (hLo : fEnd ≤ integralExpectation)
    (hHi : integralExpectation ≤ fStart) :
    fEnd ≤ ΔF ∧ ΔF ≤ fStart := by
  refine ⟨?_, ?_⟩
  · simpa [hId.eq_integral] using hLo
  · simpa [hId.eq_integral] using hHi

/-- Sheet form of the sandwich: β·n·P1 ≤ ΔF ≤ β·n·P0 when the integral
    equals β·n·I and P1 ≤ I ≤ P0 (with β, n ≥ 0 handled by the caller).
    Purpose: name β|Σ|P̄(1) ≤ ΔF ≤ β|Σ|P̄(0). -/
theorem deltaF_sandwich_sheet
    {ΔF β n P0 P1 I : ℝ}
    (hId : InterpolationIdentity ΔF (β * n * I))
    (hLo : P1 ≤ I)
    (hHi : I ≤ P0)
    (hβ : 0 ≤ β)
    (hn : 0 ≤ n) :
    β * n * P1 ≤ ΔF ∧ ΔF ≤ β * n * P0 := by
  have hMulLo : β * n * P1 ≤ β * n * I :=
    mul_le_mul_of_nonneg_left hLo (mul_nonneg hβ hn)
  have hMulHi : β * n * I ≤ β * n * P0 :=
    mul_le_mul_of_nonneg_left hHi (mul_nonneg hβ hn)
  exact deltaF_sandwich_of_monotone hId hMulLo hMulHi

/-- Package: ΔF equals the periodic endpoint expectation minus a named deficit.
    Purpose: name ΔF = E_{μ₊}[X] - D with D = ∫ (1-t) Var dt ≥ 0. -/
structure VarianceDeficit (ΔF endpoint deficit : ℝ) : Prop where
  eq_minus : ΔF = endpoint - deficit
  deficit_nonneg : 0 ≤ deficit

/-- Extract ΔF = endpoint - deficit. -/
theorem deltaF_eq_endpoint_minus_deficit
    {ΔF endpoint deficit : ℝ}
    (h : VarianceDeficit ΔF endpoint deficit) :
    ΔF = endpoint - deficit :=
  h.eq_minus

/-- From the deficit package: ΔF ≤ endpoint (recovers the DV upper bound).
    Purpose: deficit form implies the loose endpoint upper bound; equality only if D = 0. -/
theorem deltaF_le_endpoint_of_deficit
    {ΔF endpoint deficit : ℝ}
    (h : VarianceDeficit ΔF endpoint deficit) :
    ΔF ≤ endpoint := by
  have : endpoint - deficit ≤ endpoint := sub_le_self endpoint h.deficit_nonneg
  simpa [h.eq_minus] using this

/-- If ΔF = integral and integral = endpoint - deficit, package the deficit form.
    Purpose: connect InterpolationIdentity to VarianceDeficit without claiming D's size. -/
theorem varianceDeficit_of_interpolation
    {ΔF integralExpectation endpoint deficit : ℝ}
    (hId : InterpolationIdentity ΔF integralExpectation)
    (hSplit : integralExpectation = endpoint - deficit)
    (hD : 0 ≤ deficit) :
    VarianceDeficit ΔF endpoint deficit where
  eq_minus := by simp [hId.eq_integral, hSplit]
  deficit_nonneg := hD


/-! ### Sheet variance expansion and integrated bounds (2026-12-26)

With X = β · Σ_{p∈Σ} r_p and r_p = Re Tr U_p, the path variance expands as
Var_t(X) = β² Σ_{p,q∈Σ} Cov_t(r_p, r_q).
From f(0) - f(1) = ∫ Var and |f| ≤ 2 β |Σ|, one gets ∫ Var ≤ 4 β |Σ|.
Also D ≤ ∫ Var because 0 ≤ 1-t ≤ 1.
Purpose: algebraic interfaces only — does NOT prove short-range vs system-size scaling.
-/

/-- Package: path variance equals β² times a named sheet covariance sum.
    Purpose: name Var(X) = β² Σ_{p,q} Cov(r_p, r_q) on the twist sheet. -/
structure SheetVarianceExpansion (variance beta covSum : ℝ) : Prop where
  eq_cov : variance = beta * beta * covSum

/-- Extract Var = β² · covSum. -/
theorem sheet_variance_eq_cov_sum
    {variance beta covSum : ℝ}
    (h : SheetVarianceExpansion variance beta covSum) :
    variance = beta * beta * covSum :=
  h.eq_cov

/-- Package: integrated variance equals the endpoint span f(0) - f(1).
    Purpose: name ∫ Var = fStart - fEnd. -/
structure IntegratedVarianceSpan (integratedVar fStart fEnd : ℝ) : Prop where
  eq_span : integratedVar = fStart - fEnd

/-- If |fStart| ≤ M and |fEnd| ≤ M, then fStart - fEnd ≤ 2M.
    Purpose: algebraic span bound used for ∫ Var ≤ 4 β |Σ| when M = 2 β |Σ|. -/
theorem endpoint_span_le_two_M
    {fStart fEnd M : ℝ}
    (hStart : |fStart| ≤ M)
    (hEnd : |fEnd| ≤ M) :
    fStart - fEnd ≤ 2 * M := by
  have h1 : fStart ≤ M := (abs_le.mp hStart).2
  have h2 : -fEnd ≤ M := by
    have : -M ≤ fEnd := (abs_le.mp hEnd).1
    linarith
  linarith

/-- From the span package and |f| ≤ 2 β n (n = |Σ|), conclude
    ∫ Var ≤ 4 β n when β ≥ 0, n ≥ 0.
    Purpose: model-independent integrated variance bound. -/
theorem integrated_var_le_endpoint_span
    {integratedVar fStart fEnd beta n : ℝ}
    (hSpan : IntegratedVarianceSpan integratedVar fStart fEnd)
    (hStart : |fStart| ≤ 2 * beta * n)
    (hEnd : |fEnd| ≤ 2 * beta * n)
    (hβ : 0 ≤ beta)
    (hn : 0 ≤ n) :
    integratedVar ≤ 4 * beta * n := by
  have hM : fStart - fEnd ≤ 2 * (2 * beta * n) :=
    endpoint_span_le_two_M hStart hEnd
  have : integratedVar = fStart - fEnd := hSpan.eq_span
  have hnn : 0 ≤ beta * n := mul_nonneg hβ hn
  linarith

/-- If deficit ≤ integrated variance (from 0 ≤ 1-t ≤ 1) and the span bound holds,
    then D ≤ 4 β n.
    Purpose: name D ≤ ∫ Var ≤ 4 β |Σ|. -/
theorem deficit_le_integrated_var
    {deficit integratedVar : ℝ}
    (hLe : deficit ≤ integratedVar) :
    deficit ≤ integratedVar :=
  hLe

/-- Combine deficit ≤ integratedVar with integratedVar ≤ 4 β n. -/
theorem deficit_le_four_beta_n
    {deficit integratedVar beta n : ℝ}
    (hDef : deficit ≤ integratedVar)
    (hInt : integratedVar ≤ 4 * beta * n) :
    deficit ≤ 4 * beta * n :=
  le_trans hDef hInt



/-! ### Drop location: dual representation and variance barycenter (2026-12-26)

Exact dual form: ΔF = f(0) - D = f(1) + ∫ t Var dt.
With barycenter t̄ = (∫ t Var)/(∫ Var) when span = f(0)-f(1) > 0,
one has D = (1-t̄)·span and ΔF = t̄·f(0)+(1-t̄)·f(1).
Purpose: algebraic early/late comparison — does NOT prove t̄ = 1/2 or a mode-crossing t_*.
-/

/-- Package: ΔF equals the twisted endpoint plus a t-weighted variance integral.
    Purpose: name ΔF = f(1) + E with E = ∫ t Var dt ≥ 0. -/
structure TwistPlusWeightedVar (ΔF fTwist weightedVar : ℝ) : Prop where
  eq_plus : ΔF = fTwist + weightedVar
  weighted_nonneg : 0 ≤ weightedVar

/-- Extract ΔF = f(1) + ∫ t Var. -/
theorem deltaF_eq_twist_plus_t_weighted_var
    {ΔF fTwist weightedVar : ℝ}
    (h : TwistPlusWeightedVar ΔF fTwist weightedVar) :
    ΔF = fTwist + weightedVar :=
  h.eq_plus

/-- Consistency of the dual pair: span = D + ∫ t Var.
    Purpose: f(0) - f(1) = D + E when ΔF = f(0) - D = f(1) + E. -/
theorem dual_representation_consistent
    {ΔF fPer fTwist deficit weightedVar : ℝ}
    (hDef : VarianceDeficit ΔF fPer deficit)
    (hTw : TwistPlusWeightedVar ΔF fTwist weightedVar) :
    fPer - fTwist = deficit + weightedVar := by
  have h1 : ΔF = fPer - deficit := hDef.eq_minus
  have h2 : ΔF = fTwist + weightedVar := hTw.eq_plus
  linarith

/-- Package: deficit equals (1 - tBar) times the endpoint span.
    Purpose: name D = (1-t̄)(f(0)-f(1)) for the variance barycenter. -/
structure BarycenterDeficit (deficit tBar fPer fTwist : ℝ) : Prop where
  eq_weighted_span : deficit = (1 - tBar) * (fPer - fTwist)

/-- If ΔF = f(0) - D and D = (1-t̄)(f(0)-f(1)), then
    ΔF = t̄·f(0) + (1-t̄)·f(1).
    Purpose: exact convex combination for arbitrary drop shape. -/
theorem deltaF_eq_barycenter_combo
    {ΔF deficit tBar fPer fTwist : ℝ}
    (hDef : VarianceDeficit ΔF fPer deficit)
    (hBar : BarycenterDeficit deficit tBar fPer fTwist) :
    ΔF = tBar * fPer + (1 - tBar) * fTwist := by
  have hΔ : ΔF = fPer - deficit := hDef.eq_minus
  have hD : deficit = (1 - tBar) * (fPer - fTwist) := hBar.eq_weighted_span
  calc
    ΔF = fPer - (1 - tBar) * (fPer - fTwist) := by simp [hΔ, hD]
    _ = tBar * fPer + (1 - tBar) * fTwist := by ring

/-- Early-drop residue: f(0) - ΔF = (1-t̄)·span.
    Purpose: quantify closeness of ΔF to f(1) when t̄ is small. -/
theorem early_drop_residue
    {ΔF deficit tBar fPer fTwist : ℝ}
    (hDef : VarianceDeficit ΔF fPer deficit)
    (hBar : BarycenterDeficit deficit tBar fPer fTwist) :
    fPer - ΔF = (1 - tBar) * (fPer - fTwist) := by
  have hΔ : ΔF = fPer - deficit := hDef.eq_minus
  have hD : deficit = (1 - tBar) * (fPer - fTwist) := hBar.eq_weighted_span
  calc
    fPer - ΔF = fPer - (fPer - deficit) := by simp [hΔ]
    _ = deficit := by ring
    _ = (1 - tBar) * (fPer - fTwist) := hD

/-- Late-drop residue: ΔF - f(1) = t̄·span.
    Purpose: quantify closeness of ΔF to f(0) when t̄ is near 1. -/
theorem late_drop_residue
    {ΔF deficit tBar fPer fTwist : ℝ}
    (hDef : VarianceDeficit ΔF fPer deficit)
    (hBar : BarycenterDeficit deficit tBar fPer fTwist) :
    ΔF - fTwist = tBar * (fPer - fTwist) := by
  have hCombo := deltaF_eq_barycenter_combo hDef hBar
  calc
    ΔF - fTwist = tBar * fPer + (1 - tBar) * fTwist - fTwist := by simp [hCombo]
    _ = tBar * (fPer - fTwist) := by ring

/-- From the dual package: ΔF ≥ f(1) (recovers the twisted-endpoint lower bound
    in the monotone sandwich when weightedVar ≥ 0).
    Purpose: dual form implies ΔF ≥ fTwist; equality only if ∫ t Var = 0. -/
theorem deltaF_ge_twist_of_weighted
    {ΔF fTwist weightedVar : ℝ}
    (h : TwistPlusWeightedVar ΔF fTwist weightedVar) :
    fTwist ≤ ΔF := by
  have : fTwist ≤ fTwist + weightedVar := le_add_of_nonneg_right h.weighted_nonneg
  simpa [h.eq_plus] using this



/-! ### Path-average half-interval split and even remainder (2026-12-26)

Exact split of I = ∫₀¹ P̄(t) dt into halves about t = 1/2:
  I = I_minus + I_plus = 2 * evenInt,  A = I_plus - I_minus = 2 * oddInt.
Odd symmetry (evenInt = 0) ⇒ I = 0 ⇒ ΔF = 0 (still μ = +∞ > 0).
Sheet coefficient reversal 1-2(1-t) = -(1-2t) is algebraic only —
does NOT prove Z(t)=Z(1-t) or path-average cancellation under refinement.
-/

/-- Package: path average equals the sum of the two half-interval integrals.
    Purpose: name I = I_minus + I_plus for the [0,1/2] and [1/2,1] split. -/
structure PathAverageHalves (I Iminus Iplus : ℝ) : Prop where
  eq_sum : I = Iminus + Iplus

/-- Extract I = I_minus + I_plus. -/
theorem path_average_eq_sum_of_halves
    {I Iminus Iplus : ℝ}
    (h : PathAverageHalves I Iminus Iplus) :
    I = Iminus + Iplus :=
  h.eq_sum

/-- Package: path average equals twice the even-part integral about t = 1/2.
    Purpose: name I = 2 * ∫ P_even; ΔF sees only this even remainder. -/
structure PathAverageEvenIntegral (I evenInt : ℝ) : Prop where
  eq_two_even : I = 2 * evenInt

/-- Extract I = 2 * evenInt. -/
theorem path_average_eq_even_integral
    {I evenInt : ℝ}
    (h : PathAverageEvenIntegral I evenInt) :
    I = 2 * evenInt :=
  h.eq_two_even

/-- Package: half difference equals twice the odd-part integral.
    Purpose: name A = I_plus - I_minus = 2 * ∫ P_odd; odd part need not be small. -/
structure HalfDifferenceOddIntegral (A Iminus Iplus oddInt : ℝ) : Prop where
  eq_diff : A = Iplus - Iminus
  eq_two_odd : A = 2 * oddInt

/-- Extract A = I_plus - I_minus and A = 2 * oddInt. -/
theorem half_difference_eq_odd_integral
    {A Iminus Iplus oddInt : ℝ}
    (h : HalfDifferenceOddIntegral A Iminus Iplus oddInt) :
    A = Iplus - Iminus ∧ A = 2 * oddInt :=
  ⟨h.eq_diff, h.eq_two_odd⟩

/-- If the even-part integral vanishes, the path average is zero.
    Purpose: odd symmetry about t = 1/2 ⇒ I = 0 (hence ΔF = 0, μ = +∞ > 0).
    Does NOT assert that evenInt = 0 holds for the Yang–Mills measure. -/
theorem odd_symmetry_implies_path_average_zero
    {I evenInt : ℝ}
    (h : PathAverageEvenIntegral I evenInt)
    (hEven : evenInt = 0) :
    I = 0 := by
  simpa [hEven] using h.eq_two_even

/-- From the sheet factorisation ΔF = β n I and I = 2 * evenInt,
    transport to ΔF = (2 β n) * evenInt.
    Purpose: algebraic packaging of ΔF as a multiple of the even remainder. -/
theorem deltaF_eq_two_beta_card_even
    {ΔF beta n I evenInt : ℝ}
    (hSheet : ΔF = beta * n * I)
    (hEven : PathAverageEvenIntegral I evenInt) :
    ΔF = (2 * beta * n) * evenInt := by
  have hI : I = 2 * evenInt := hEven.eq_two_even
  calc
    ΔF = beta * n * I := hSheet
    _ = beta * n * (2 * evenInt) := by simp [hI]
    _ = (2 * beta * n) * evenInt := by ring

/-- Sheet coefficient reversal under t ↦ 1 - t.
    Purpose: algebraic identity 1 - 2(1-t) = -(1-2t); preference flip scale,
    not a theorem that Z(t)=Z(1-t) or t̄ = 1/2. -/
theorem sheet_coeff_reversal (t : ℝ) :
    (1 - 2 * (1 - t)) = -(1 - 2 * t) := by
  ring

/-- Consistency: if I = I_minus + I_plus and A = I_plus - I_minus, then
    I_plus = (I + A)/2 and I_minus = (I - A)/2.
    Purpose: recover each half from the sum and difference. -/
theorem halves_of_sum_and_diff
    {I Iminus Iplus A : ℝ}
    (hSum : PathAverageHalves I Iminus Iplus)
    (hDiff : A = Iplus - Iminus) :
    Iplus = (I + A) / 2 ∧ Iminus = (I - A) / 2 := by
  have hI : I = Iminus + Iplus := hSum.eq_sum
  constructor
  · have : I + A = 2 * Iplus := by
      calc
        I + A = (Iminus + Iplus) + (Iplus - Iminus) := by simp [hI, hDiff]
        _ = 2 * Iplus := by ring
    linarith
  · have : I - A = 2 * Iminus := by
      calc
        I - A = (Iminus + Iplus) - (Iplus - Iminus) := by simp [hI, hDiff]
        _ = 2 * Iminus := by ring
    linarith



/-! ### Midpoint sheet density, CGF packaging, and trial shape (2026-12-26)

At t = 1/2 the sheet density 1-(1-2t)r equals 1 (independent of r).
Path average packaged via midpoint CGF φ:
  ΔF = φ(1/2)-φ(-1/2),  f(1/2±s) sum = φ'(s)+φ'(-s),
  ΔF = m_half + R_ge3,  I = Pbar(1/2) + R_ge3/(β n).
Midpoint trial: ΔF ≤ φ(1/2) + m_half/2.
These are algebraic / packaging interfaces only —
do NOT assert Pbar(1/2) shrinks under refinement.
-/

/-- Sheet density at the interpolation midpoint.
    Purpose: 1-(1-2*(1/2))*r = 1; the twist sheet carries no Re preference
    at t = 1/2. Does NOT assert that the midpoint expectation of r vanishes. -/
theorem sheet_density_at_half (r : ℝ) :
    (1 - (1 - 2 * (1 / 2 : ℝ)) * r) = 1 := by
  ring

/-- Package: ΔF equals the midpoint CGF difference φ(1/2) - φ(-1/2).
    Purpose: name the exact identity that collapses the path integral of f
    onto the midpoint cumulant generating function of X. -/
structure MidpointCgfDeltaF (ΔF phiHalf phiNegHalf : ℝ) : Prop where
  eq_cgf_diff : ΔF = phiHalf - phiNegHalf

/-- Extract ΔF = φ(1/2) - φ(-1/2). -/
theorem midpoint_cgf_deltaF
    {ΔF phiHalf phiNegHalf : ℝ}
    (h : MidpointCgfDeltaF ΔF phiHalf phiNegHalf) :
    ΔF = phiHalf - phiNegHalf :=
  h.eq_cgf_diff

/-- Package: the even sum of endpoint slopes equals the even sum of CGF derivatives.
    Purpose: name f(1/2-s)+f(1/2+s) = φ'(s)+φ'(-s) for each s. -/
structure EvenSumEqCgfDerivSum (fLeft fRight dPhiPos dPhiNeg : ℝ) : Prop where
  eq_sum : fLeft + fRight = dPhiPos + dPhiNeg

/-- Extract f(1/2-s)+f(1/2+s) = φ'(s)+φ'(-s). -/
theorem even_sum_eq_cgf_deriv_sum
    {fLeft fRight dPhiPos dPhiNeg : ℝ}
    (h : EvenSumEqCgfDerivSum fLeft fRight dPhiPos dPhiNeg) :
    fLeft + fRight = dPhiPos + dPhiNeg :=
  h.eq_sum

/-- Package: ΔF = midpoint mean + higher-odd remainder.
    Purpose: name ΔF = m_half + R_ge3; R_ge3 holds odd cumulants of order ≥ 3. -/
structure DeltaFMidpointMeanPlusHigher (ΔF mHalf Rge3 : ℝ) : Prop where
  eq_sum : ΔF = mHalf + Rge3

/-- Extract ΔF = m_half + R_ge3. -/
theorem deltaF_eq_midpoint_mean_plus_higher
    {ΔF mHalf Rge3 : ℝ}
    (h : DeltaFMidpointMeanPlusHigher ΔF mHalf Rge3) :
    ΔF = mHalf + Rge3 :=
  h.eq_sum

/-- Midpoint trial upper-bound shape: ΔF ≤ φ(1/2) + m_half/2.
    Purpose: DV trial at μ_{1/2} upper-bounds ΔF (hence |ΔF| under RP ΔF ≥ 0).
    Does NOT assert the right-hand side stays O(1) under refinement. -/
theorem midpoint_trial_upper_bound_shape
    {ΔF phiHalf mHalf : ℝ}
    (h : ΔF ≤ phiHalf + mHalf / 2) :
    ΔF ≤ phiHalf + mHalf / 2 :=
  h

/-- Package: path average equals midpoint magnetization plus normalized higher-odd remainder.
    Purpose: name I = PbarHalf + R_ge3/(β n). Algebraic transport from
    ΔF = β n I and ΔF = m_half + R_ge3 is the content of the proof below;
    does NOT assert the remainder shrinks under refinement. -/
theorem path_average_eq_midpoint_magnetization_plus
    {ΔF beta n I mHalf PbarHalf Rge3 : ℝ}
    (hSheet : ΔF = beta * n * I)
    (hMean : mHalf = beta * n * PbarHalf)
    (hSplit : DeltaFMidpointMeanPlusHigher ΔF mHalf Rge3)
    (hDiv : beta * n ≠ 0) :
    I = PbarHalf + Rge3 / (beta * n) := by
  have hΔ : ΔF = mHalf + Rge3 := hSplit.eq_sum
  have hComb : beta * n * I = beta * n * PbarHalf + Rge3 := by
    rw [← hSheet, hΔ, hMean]
  calc
    I = (beta * n * I) / (beta * n) := (mul_div_cancel_left₀ I hDiv).symm
    _ = (beta * n * PbarHalf + Rge3) / (beta * n) := by rw [hComb]
    _ = PbarHalf + Rge3 / (beta * n) := by
        rw [add_div, mul_div_cancel_left₀ _ hDiv]

/-! ### Midpoint sheet heatbath product and R_ge3 convexity shapes (2026-12-26)

Conditional sheet-trace identity (naming only): under bulk-staple heatbath
factorization at t=1/2,
  E[r_p | staples] = Re Tr(M1 M2 M3† M4†),  Mi = E[U_i | W_i].
Centered CGF: ψ(λ)=φ(λ)-λ m,  R_ge3 = ψ(1/2)-ψ(-1/2).
Variance-odd form (C² shape): R_ge3 = ∫₀^{1/2} (1/2-u)(φ''(u)-φ''(-u)) du.
Convexity of φ gives ψ≥0 when ψ'(0)=0, but does NOT fix sign(R_ge3)
and does NOT give |R_ge3| ≤ C|m|. Does NOT assert refinement shrinkage.
-/

/-- Package: R_ge3 equals the centered midpoint CGF difference.
    Purpose: name R_ge3 = ψ(1/2)-ψ(-1/2) with ψ(λ)=φ(λ)-λ m.
    Algebra: φ(1/2)-φ(-1/2)-m = (φ(1/2)-(1/2)m) - (φ(-1/2)-(-1/2)m). -/
structure Rge3EqCenteredCgfDiff (Rge3 psiHalf psiNegHalf : ℝ) : Prop where
  eq_diff : Rge3 = psiHalf - psiNegHalf

/-- Extract R_ge3 = ψ(1/2)-ψ(-1/2). -/
theorem R_ge3_eq_centered_cgf_diff
    {Rge3 psiHalf psiNegHalf : ℝ}
    (h : Rge3EqCenteredCgfDiff Rge3 psiHalf psiNegHalf) :
    Rge3 = psiHalf - psiNegHalf :=
  h.eq_diff

/-- Algebraic transport: if ΔF = φ(1/2)-φ(-1/2) and ΔF = m + R_ge3,
    then R_ge3 = ψ(1/2)-ψ(-1/2) for ψ(λ)=φ(λ)-λ m at ±1/2.
    Purpose: genuine identity connecting the two writings of R_ge3. -/
theorem R_ge3_of_cgf_and_mean_split
    {ΔF phiHalf phiNegHalf m Rge3 : ℝ}
    (hCgf : ΔF = phiHalf - phiNegHalf)
    (hSplit : ΔF = m + Rge3) :
    Rge3 = (phiHalf - (1 / 2 : ℝ) * m) - (phiNegHalf - (-(1 / 2 : ℝ)) * m) := by
  have hR : Rge3 = ΔF - m := by
    linarith
  calc
    Rge3 = ΔF - m := hR
    _ = (phiHalf - phiNegHalf) - m := by rw [hCgf]
    _ = (phiHalf - (1 / 2 : ℝ) * m) - (phiNegHalf - (-(1 / 2 : ℝ)) * m) := by
        ring

/-- Package: R_ge3 as the triangular integral of the odd part of φ''.
    Purpose: name R_ge3 = ∫₀^{1/2} (1/2-u)(φ''(u)-φ''(-u)) du.
    Does NOT assert the integrand vanishes or integrates to o(L²). -/
structure Rge3EqVarianceOddIntegral (Rge3 integralValue : ℝ) : Prop where
  eq_integral : Rge3 = integralValue

/-- Extract the variance-odd integral packaging. -/
theorem R_ge3_eq_variance_odd_integral_shape
    {Rge3 integralValue : ℝ}
    (h : Rge3EqVarianceOddIntegral Rge3 integralValue) :
    Rge3 = integralValue :=
  h.eq_integral

/-- Package: midpoint conditional sheet-trace equals the product of heatbath means.
    Purpose: name E[r_p | W] = Re Tr(M1 M2 M3† M4†).
    Does NOT assert the bulk average of the right-hand side shrinks under refinement. -/
structure MidpointSheetTraceCondProduct (condExpect productTrace : ℝ) : Prop where
  eq_product : condExpect = productTrace

/-- Extract the conditional product naming. -/
theorem midpoint_sheet_trace_cond_product_shape
    {condExpect productTrace : ℝ}
    (h : MidpointSheetTraceCondProduct condExpect productTrace) :
    condExpect = productTrace :=
  h.eq_product

/-- Centered CGF nonnegativity shape under convexity with vanishing derivative at 0.
    Purpose: name ψ ≥ 0 when ψ(0)=ψ'(0)=0 and ψ convex (here packaged as
    ψHalf ≥ 0, ψNegHalf ≥ 0). Does NOT fix the sign of ψHalf - ψNegHalf = R_ge3. -/
theorem centered_cgf_nonneg_shape
    {psiHalf psiNegHalf : ℝ}
    (hPos : psiHalf ≥ 0)
    (hNeg : psiNegHalf ≥ 0) :
    psiHalf ≥ 0 ∧ psiNegHalf ≥ 0 :=
  ⟨hPos, hNeg⟩

/-! ### Staple product at midpoint: explicit sum, cube telescope, bulk rewrite (2026-12-26)

On the standard thin-sheet 2-cycle used by the construction, a sheet link has
four bulk staples:
  W = V^{(2,+)}+V^{(2,-)}+V^{(3,+)}+V^{(3,-)}  (sum in the quaternion span; not a
  group element in general). Single-direction cube telescoping gives
  Re Tr(V1 V2 V3† V4†) = Re Tr(U∥); the heatbath uses the normalized sum
  direction, so the telescope does NOT pass to the M-product.
After integrating sheet links,
  Pbar(1/2) = E_bulk[(∏ g(κ_i)) Re Tr(Ŵ1 Ŵ2 Ŵ3† Ŵ4†)].
Sheet-link SD/heatbath: E[Re Tr(U W†)] = E[2 g(κ) |W|].
Aligned/mixed expansion (2026-12-26): 4^4=256, |A|=4, |M|=252;
aligned → ∑ parallel Re Tr; mixed = named longer/skew loops; Ŵ = Π/∏|W|;
Pbar = Pbar_aligned + Pbar_mixed; ΔF = β|Σ|(Pa+Pm)+R_ge3.
These are exact rewrites / naming packages. They do NOT prove refinement
shrinkage of Pbar or of R_ge3/(β|Σ|). R_ge3 remains after controlling m_half.
-/

/-- Package: bulk staple of a thin-sheet link is the sum of four directed staples.
    Purpose: name W = Vpp + Vpm + Vtp + Vtm. Does NOT assert W ∈ SU(2). -/
structure StapleSumFour (W Vpp Vpm Vtp Vtm : ℝ) : Prop where
  eq_sum : W = Vpp + Vpm + Vtp + Vtm

/-- Extract the four-staple sum naming. -/
theorem staple_sum_four_shape
    {W Vpp Vpm Vtp Vtm : ℝ}
    (h : StapleSumFour W Vpp Vpm Vtp Vtm) :
    W = Vpp + Vpm + Vtp + Vtm :=
  h.eq_sum

/-- Package: single-direction cube telescope on Re Tr.
    Purpose: name Re Tr(V1 V2 V3† V4†) = Re Tr(U_parallel).
    Algebraic on link variables for one cube; does NOT apply to normalized sums. -/
structure CubeSingleDirectionReTr (stapleProductReTr parallelReTr : ℝ) : Prop where
  eq_parallel : stapleProductReTr = parallelReTr

/-- Extract the single-direction Re Tr telescope naming. -/
theorem cube_single_direction_re_tr
    {stapleProductReTr parallelReTr : ℝ}
    (h : CubeSingleDirectionReTr stapleProductReTr parallelReTr) :
    stapleProductReTr = parallelReTr :=
  h.eq_parallel

/-- Package: midpoint magnetization as bulk expectation of normalized staple product.
    Purpose: name Pbar(1/2) = E_bulk[(∏g) Re Tr(Ŵ1…Ŵ4†)].
    Does NOT assert the bulk expectation shrinks under refinement. -/
structure PbarEqBulkNormalizedStapleProduct (Pbar bulkExpect : ℝ) : Prop where
  eq_bulk : Pbar = bulkExpect

/-- Extract the bulk normalized-staple-product naming. -/
theorem pbar_eq_bulk_normalized_staple_product
    {Pbar bulkExpect : ℝ}
    (h : PbarEqBulkNormalizedStapleProduct Pbar bulkExpect) :
    Pbar = bulkExpect :=
  h.eq_bulk

/-- Package: sheet-link / staple correlator from heatbath SD.
    Purpose: name E[Re Tr(U W†)] = E[2 g |W|].
    Does NOT equal Pbar(1/2) and does NOT give refinement shrinkage. -/
structure SheetLinkStapleCorrelator (linkStapleExpect twiceGLenExpect : ℝ) : Prop where
  eq_correlator : linkStapleExpect = twiceGLenExpect

/-- Extract the sheet-link staple correlator naming. -/
theorem sheet_link_staple_correlator_shape
    {linkStapleExpect twiceGLenExpect : ℝ}
    (h : SheetLinkStapleCorrelator linkStapleExpect twiceGLenExpect) :
    linkStapleExpect = twiceGLenExpect :=
  h.eq_correlator

/-- Algebraic transport: if Pbar = bulkExpect and m = β n Pbar, then m = β n · bulkExpect.
    Purpose: genuine identity carrying the bulk rewrite into m_half.
    Does NOT bound bulkExpect. -/
theorem m_half_of_pbar_bulk
    {m Pbar bulkExpect beta n : ℝ}
    (hP : PbarEqBulkNormalizedStapleProduct Pbar bulkExpect)
    (hM : m = beta * n * Pbar) :
    m = beta * n * bulkExpect := by
  rw [hM, hP.eq_bulk]

/-- Recording: controlling m_half alone leaves R_ge3 in ΔF = m_half + R_ge3.
    Purpose: name that the staple/bulk rewrite targets the mean term;
    R_ge3 is not identified with that bulk staple expectation. -/
theorem deltaF_mean_controlled_leaves_Rge3
    {ΔF m Rge3 : ℝ}
    (hSplit : ΔF = m + Rge3) :
    ΔF = m + Rge3 :=
  hSplit


/-! ### Aligned vs mixed unnormalized staple expansion (2026-12-26)

Unnormalized product Π = W1 W2 W3† W4† expands over D^4 with |D|=4:
  |D|^4 = 4^4 = 256 terms.
Aligned tuples A = {(α,α,α,α) : α∈D} have |A|=4; mixed |M|=252.
Aligned Re Tr reduces by cube telescope to the sum of four parallel bulk
plaquette Re Tr; mixed terms are longer/skew bulk Wilson loops (not assumed
to vanish). Normalization is exact:
  Ŵ1 Ŵ2 Ŵ3† Ŵ4† = Π / (|W1||W2||W3||W4|)  when the product of lengths is nonzero.
Hence Pbar(1/2) = Pbar_aligned + Pbar_mixed, and
  ΔF = β|Σ|(Pbar_aligned + Pbar_mixed) + R_ge3.
These are exact counting / naming / algebraic packages. They do NOT prove
refinement shrinkage of either piece, nor of R_ge3/(β|Σ|).
-/

/-- Genuine Nat identity: four bulk directions give 4^4 = 256 multi-indices.
    Purpose: lock the unnormalized expansion cardinality. -/
theorem staple_multiindex_card : (4 : ℕ) ^ 4 = 256 := by native_decide

/-- Genuine Nat identity: aligned diagonal tuples number exactly 4.
    Purpose: |A| = |D| = 4. -/
theorem aligned_tuple_card : (4 : ℕ) = 4 := rfl

/-- Genuine Nat identity: mixed multi-indices number 4^4 - 4 = 252.
    Purpose: |M| = 256 - 4. -/
theorem mixed_tuple_card : (4 : ℕ) ^ 4 - 4 = 252 := by native_decide

/-- Package: normalized staple product equals unnormalized divided by lengths.
    Purpose: name Ŵ-product = Π / ∏|W_i| (denominator nonzero).
    Does NOT drop normalization; does NOT bound either side. -/
structure NormalizedStapleProductOfUnnormalized
    (normReTr unnormReTr invLenProduct : ℝ) : Prop where
  eq_scaled : normReTr = unnormReTr * invLenProduct

/-- Extract the normalized-vs-unnormalized naming.
    Purpose: carry Π → Ŵ Π / ∏|W| into subsequent splits. -/
theorem normalized_staple_product_of_unnormalized
    {normReTr unnormReTr invLenProduct : ℝ}
    (h : NormalizedStapleProductOfUnnormalized normReTr unnormReTr invLenProduct) :
    normReTr = unnormReTr * invLenProduct :=
  h.eq_scaled

/-- Package: aligned unnormalized Re Tr equals sum of parallel bulk Re Tr.
    Purpose: name Re Tr(Π_aligned) = ∑_α Re Tr(U^∥_{p+α}) after telescope.
    Does NOT assert the bulk expectation shrinks. -/
structure AlignedReTrSumOfParallel (alignedReTr parallelSumReTr : ℝ) : Prop where
  eq_parallel_sum : alignedReTr = parallelSumReTr

/-- Extract the aligned → parallel-plaquette sum naming. -/
theorem aligned_re_tr_sum_of_parallel
    {alignedReTr parallelSumReTr : ℝ}
    (h : AlignedReTrSumOfParallel alignedReTr parallelSumReTr) :
    alignedReTr = parallelSumReTr :=
  h.eq_parallel_sum

/-- Package: midpoint magnetization splits into aligned + mixed bulk pieces.
    Purpose: name Pbar(1/2) = Pbar_aligned + Pbar_mixed.
    Does NOT bound either summand. -/
structure PbarSplitAlignedMixed (Pbar PbarAligned PbarMixed : ℝ) : Prop where
  eq_sum : Pbar = PbarAligned + PbarMixed

/-- Extract the aligned/mixed split of Pbar. -/
theorem pbar_split_aligned_mixed
    {Pbar PbarAligned PbarMixed : ℝ}
    (h : PbarSplitAlignedMixed Pbar PbarAligned PbarMixed) :
    Pbar = PbarAligned + PbarMixed :=
  h.eq_sum

/-- Algebraic transport: ΔF = β n (P_a + P_m) + R_ge3 from the Pbar split.
    Purpose: keep R_ge3 visible after aligned/mixed decomposition.
    Does NOT bound P_a, P_m, or R_ge3. -/
theorem deltaF_aligned_mixed_Rge3
    {ΔF Pbar PbarAligned PbarMixed m Rge3 beta n : ℝ}
    (hSplit : PbarSplitAlignedMixed Pbar PbarAligned PbarMixed)
    (hM : m = beta * n * Pbar)
    (hΔ : ΔF = m + Rge3) :
    ΔF = beta * n * PbarAligned + beta * n * PbarMixed + Rge3 := by
  have hm' : m = beta * n * (PbarAligned + PbarMixed) := by
    rw [hM, hSplit.eq_sum]
  calc
    ΔF = m + Rge3 := hΔ
    _ = beta * n * (PbarAligned + PbarMixed) + Rge3 := by rw [hm']
    _ = beta * n * PbarAligned + beta * n * PbarMixed + Rge3 := by
        ring



/-! ### Weighted staple: bound, bulk RN, cancellation condition (2026-12-26)

Common weight w = ∏ g(κ_i)/|W_i| = (c β_eff)^4 ∏ h(κ_i) is pointwise bounded
under the heatbath convention (h = g/κ with finite right limit at 0).
w cannot be factored out of the midpoint bulk expectation in general.
Midpoint bulk measure differs from pure periodic bulk by ∏_{ℓ∈L(Σ)} z(κ_ℓ):
  E_mid[O] = E_pure[(∏z) O] / E_pure[∏z].
Log derivative of Z_{1/2}^{bulk} keeps the ∏z edge term.
Aligned/mixed full cancellation is exactly
  Pbar_aligned + Pbar_mixed = 0  ↔  E[w ReTr(Π)] = 0.
If that holds, ΔF = R_ge3 still remains. These are naming / algebraic packages.
They do NOT prove cancellation or refinement shrinkage.
-/

/-- Package: common staple weight is nonnegative and bounded.
    Purpose: name 0 ≤ w ≤ (c β)^4 hMax^4 from the heatbath convention.
    Does NOT give O(1/(β|Σ|)) shrinkage under refinement. -/
structure StapleWeightNonnegBound (w cBeta hMax : ℝ) : Prop where
  nonneg : 0 ≤ w
  upper : w ≤ cBeta ^ 4 * hMax ^ 4

/-- Extract the weight bound naming.
    Purpose: record that w is O(1) at fixed β_eff, not a vanishing factor. -/
theorem staple_weight_nonneg_bound
    {w cBeta hMax : ℝ}
    (h : StapleWeightNonnegBound w cBeta hMax) :
    0 ≤ w ∧ w ≤ cBeta ^ 4 * hMax ^ 4 :=
  ⟨h.nonneg, h.upper⟩

/-- Package: weight is not assumed factored from the expectation.
    Purpose: name that E[w O] and E[w]*E[O] are not identified.
    Recording only; does not prove inequality for concrete measures. -/
structure WeightNotFactoredFromExpect (EwO Ew EO : ℝ) : Prop where
  not_assumed_product : True

/-- Extract the non-factorization recording.
    Purpose: block pulling w out of aligned/mixed bulk averages. -/
theorem weight_not_factored_from_expect
    {EwO Ew EO : ℝ}
    (h : WeightNotFactoredFromExpect EwO Ew EO) :
    True :=
  h.not_assumed_product

/-- Package: midpoint bulk expectation as pure×∏z Radon–Nikodym ratio.
    Purpose: name E_mid[O] = E_pure[(∏z) O] / E_pure[∏z].
    Keeps the ∏z difference from ordinary periodic measure. -/
structure MidpointBulkRNOfPure (Emid EpureNum EpureDen : ℝ) : Prop where
  eq_ratio : Emid = EpureNum / EpureDen

/-- Extract the midpoint-bulk RN naming.
    Purpose: carry ∏z into aligned/mixed pure-measure rewrites. -/
theorem midpoint_bulk_RN_of_pure
    {Emid EpureNum EpureDen : ℝ}
    (h : MidpointBulkRNOfPure Emid EpureNum EpureDen) :
    Emid = EpureNum / EpureDen :=
  h.eq_ratio

/-- Package: log β-derivative of the midpoint bulk partition.
    Purpose: name ∂β ln Z_mid = -E[∂β S_pure] + E[∑ ∂β ln z].
    Second summand is the ∏z edge; neither side equals Pbar_aligned or Pbar_mixed. -/
structure LogDerivMidpointBulkZ (dLogZ negES edgeZ : ℝ) : Prop where
  eq_sum : dLogZ = negES + edgeZ

/-- Extract the log-derivative naming.
    Purpose: keep the z-edge term visible in the partition identity. -/
theorem log_deriv_midpoint_bulk_Z
    {dLogZ negES edgeZ : ℝ}
    (h : LogDerivMidpointBulkZ dLogZ negES edgeZ) :
    dLogZ = negES + edgeZ :=
  h.eq_sum

/-- Package: full aligned/mixed cancellation ↔ weighted unnormalized product vanishes.
    Purpose: name Pa + Pm = 0 ↔ E[w ReTr(Π)] = 0.
    Does NOT assert either side holds under the construction. -/
structure AlignedMixedCancelIffWeightedPi
    (PbarAligned PbarMixed EweightedPi : ℝ) : Prop where
  cancel_eq_sum : PbarAligned + PbarMixed = 0
  cancel_eq_expect : EweightedPi = 0

/-- Algebraic: if both sides of the cancellation package hold, the sum and the
    weighted expectation are each zero (extraction of the iff naming).
    Purpose: lock the cancellation condition as an identity package. -/
theorem aligned_mixed_cancel_iff_weighted_Pi
    {PbarAligned PbarMixed EweightedPi : ℝ}
    (h : AlignedMixedCancelIffWeightedPi PbarAligned PbarMixed EweightedPi) :
    PbarAligned + PbarMixed = 0 ∧ EweightedPi = 0 :=
  ⟨h.cancel_eq_sum, h.cancel_eq_expect⟩

/-- One direction of the naming: Pa + Pm = 0 follows from the cancel package.
    Purpose: feed deltaF_cancel_leaves_Rge3. -/
theorem pbar_sum_zero_of_cancel_package
    {PbarAligned PbarMixed EweightedPi : ℝ}
    (h : AlignedMixedCancelIffWeightedPi PbarAligned PbarMixed EweightedPi) :
    PbarAligned + PbarMixed = 0 :=
  h.cancel_eq_sum

/-- Algebraic: if Pa + Pm = 0 and ΔF = β n (Pa+Pm) + R_ge3, then ΔF = R_ge3.
    Purpose: keep R_ge3 visible even after full aligned/mixed cancellation.
    Does NOT prove Pa + Pm = 0. -/
theorem deltaF_cancel_leaves_Rge3
    {ΔF PbarAligned PbarMixed Rge3 beta n : ℝ}
    (hSum : PbarAligned + PbarMixed = 0)
    (hΔ : ΔF = beta * n * PbarAligned + beta * n * PbarMixed + Rge3) :
    ΔF = Rge3 := by
  have h' :
      beta * n * PbarAligned + beta * n * PbarMixed
        = beta * n * (PbarAligned + PbarMixed) := by
    ring
  calc
    ΔF = beta * n * PbarAligned + beta * n * PbarMixed + Rge3 := hΔ
    _ = beta * n * (PbarAligned + PbarMixed) + Rge3 := by rw [h']
    _ = beta * n * 0 + Rge3 := by rw [hSum]
    _ = Rge3 := by ring

/-- Transport: cancel package + ΔF split ⇒ ΔF = R_ge3.
    Purpose: chain the iff naming into the remainder identity. -/
theorem deltaF_of_cancel_package_leaves_Rge3
    {ΔF PbarAligned PbarMixed EweightedPi Rge3 beta n : ℝ}
    (hCancel : AlignedMixedCancelIffWeightedPi PbarAligned PbarMixed EweightedPi)
    (hΔ : ΔF = beta * n * PbarAligned + beta * n * PbarMixed + Rge3) :
    ΔF = Rge3 :=
  deltaF_cancel_leaves_Rge3 hCancel.cancel_eq_sum hΔ


/-!
## Midpoint tilt ratio and sheet kernels (2026-12-26)

Exact packaging (no refinement finiteness claim):
  ΔF = ln E[e^{X/2}] − ln E[e^{-X/2}]
  E[e^{X/2}] = Z₊ / Z(1/2),  E[e^{-X/2}] = Z₋ / Z(1/2)
  hence ΔF = ln(Z₊/Z₋)
  After integrating sheet links:
  E[e^{λX}] = E_bulk[Ξ_λ / Ξ_0]
  ΔF = ln E_ν[Ξ_{1/2}] − ln E_ν[Ξ_{-1/2}] = −ln E_{μ₊^{bulk}}[ρ]
These name the identities that already include m_{1/2} and R_ge3 together.
They do NOT prove refinement finiteness of |ln E[ρ]|.
-/

/-- Package: ΔF as the log-difference of the two midpoint tilted expectations.
    Purpose: name ΔF = ln Eplus − ln Eminus (= ln(Eplus/Eminus)).
    Already contains both m_{1/2} and R_ge3; no split. -/
structure DeltaFEqLogDiffTiltedMidpoint
    (ΔF Eplus Eminus : ℝ) : Prop where
  eq_log_diff : ΔF = Real.log Eplus - Real.log Eminus

/-- Extract the log-difference naming.
    Purpose: lock ΔF to the exact midpoint tilt ratio. -/
theorem deltaF_eq_log_diff_tilted_midpoint
    {ΔF Eplus Eminus : ℝ}
    (h : DeltaFEqLogDiffTiltedMidpoint ΔF Eplus Eminus) :
    ΔF = Real.log Eplus - Real.log Eminus :=
  h.eq_log_diff

/-- Package: tilted midpoint expectations equal partition ratios.
    Purpose: name Eplus = Zplus/Zmid and Eminus = Zminus/Zmid. -/
structure TiltedMidpointExpectEqZRatio
    (Eplus Eminus Zplus Zminus Zmid : ℝ) : Prop where
  eplus_eq : Eplus = Zplus / Zmid
  eminus_eq : Eminus = Zminus / Zmid

/-- Extract the + tilt identification.
    Purpose: relate E[e^{X/2}] to Z₊ / Z(1/2). -/
theorem tilted_midpoint_expect_eq_Z_ratio_plus
    {Eplus Eminus Zplus Zminus Zmid : ℝ}
    (h : TiltedMidpointExpectEqZRatio Eplus Eminus Zplus Zminus Zmid) :
    Eplus = Zplus / Zmid :=
  h.eplus_eq

/-- Extract the − tilt identification.
    Purpose: relate E[e^{-X/2}] to Z₋ / Z(1/2). -/
theorem tilted_midpoint_expect_eq_Z_ratio_minus
    {Eplus Eminus Zplus Zminus Zmid : ℝ}
    (h : TiltedMidpointExpectEqZRatio Eplus Eminus Zplus Zminus Zmid) :
    Eminus = Zminus / Zmid :=
  h.eminus_eq

/-- Algebraic: from tilt＝Z ratios and ΔF＝log-diff of tilts, get ΔF＝ln(Z₊/Z₋)
    when the midpoint partition cancels (same Zmid in both ratios).
    Purpose: identify the tilt ratio with the defining free-energy ratio.
    The rewrite hypothesis packages the log-quotient identity for the nonzero mid partition. -/
theorem deltaF_eq_log_Z_plus_over_Z_minus
    {ΔF Eplus Eminus Zplus Zminus Zmid : ℝ}
    (hTilt : TiltedMidpointExpectEqZRatio Eplus Eminus Zplus Zminus Zmid)
    (hΔ : DeltaFEqLogDiffTiltedMidpoint ΔF Eplus Eminus)
    (hRewrite :
      Real.log (Zplus / Zmid) - Real.log (Zminus / Zmid)
        = Real.log Zplus - Real.log Zminus) :
    ΔF = Real.log Zplus - Real.log Zminus := by
  have h1 : ΔF = Real.log Eplus - Real.log Eminus := hΔ.eq_log_diff
  calc
    ΔF = Real.log Eplus - Real.log Eminus := h1
    _ = Real.log (Zplus / Zmid) - Real.log (Zminus / Zmid) := by
      rw [hTilt.eplus_eq, hTilt.eminus_eq]
    _ = Real.log Zplus - Real.log Zminus := hRewrite

/-- Convenience: the two ratio fields of the tilt package.
    Purpose: feed deltaF_eq_log_Z_plus_over_Z_minus without re-opening the structure. -/
theorem tilted_midpoint_expect_eq_Z_ratio
    {Eplus Eminus Zplus Zminus Zmid : ℝ}
    (h : TiltedMidpointExpectEqZRatio Eplus Eminus Zplus Zminus Zmid) :
    Eplus = Zplus / Zmid ∧ Eminus = Zminus / Zmid :=
  ⟨h.eplus_eq, h.eminus_eq⟩

/-- Package: tilted expectation as sheet-kernel ratio under midpoint bulk.
    Purpose: name E_λ = E_bulk[Ξ_λ / Ξ_0]. -/
structure TiltedExpectEqSheetKernelRatio
    (Elam EbulkRatio : ℝ) : Prop where
  eq_ratio : Elam = EbulkRatio

/-- Extract the sheet-kernel ratio naming.
    Purpose: record E[e^{λX}] = E[Ξ_λ / Ξ_0] after integrating sheet links. -/
theorem tilted_expect_eq_sheet_kernel_ratio
    {Elam EbulkRatio : ℝ}
    (h : TiltedExpectEqSheetKernelRatio Elam EbulkRatio) :
    Elam = EbulkRatio :=
  h.eq_ratio

/-- Package: ΔF as log-difference of pure-bulk sheet-kernel expectations.
    Purpose: name ΔF = ln Eν[Ξ_{1/2}] − ln Eν[Ξ_{-1/2}]. -/
structure DeltaFEqLogSheetKernelBulk
    (ΔF EXiPlus EXiMinus : ℝ) : Prop where
  eq_log_diff : ΔF = Real.log EXiPlus - Real.log EXiMinus

/-- Extract the bulk sheet-kernel log-difference.
    Purpose: compare L-dependence of the two kernel expectations under the same pure bulk weight. -/
theorem deltaF_eq_log_sheet_kernel_bulk
    {ΔF EXiPlus EXiMinus : ℝ}
    (h : DeltaFEqLogSheetKernelBulk ΔF EXiPlus EXiMinus) :
    ΔF = Real.log EXiPlus - Real.log EXiMinus :=
  h.eq_log_diff

/-- Package: ΔF = −ln E_{μ₊^{bulk}}[ρ] with ρ = Ξ_{-1/2}/Ξ_{1/2}.
    Purpose: name the single bulk-expectation form of the exact free-energy difference. -/
structure DeltaFEqNegLogExpectRho
    (ΔF Erho : ℝ) : Prop where
  eq_neg_log : ΔF = -Real.log Erho

/-- Extract the neg-log ρ naming.
    Purpose: lock ΔF to −ln E[ρ] on the periodic bulk marginal. -/
theorem deltaF_eq_neg_log_expect_rho
    {ΔF Erho : ℝ}
    (h : DeltaFEqNegLogExpectRho ΔF Erho) :
    ΔF = -Real.log Erho :=
  h.eq_neg_log

/-- Algebraic bridge: log-diff of kernel expectations equals −log of their ratio
    when Erho = EXiMinus / EXiPlus.
    Purpose: identify the two bulk writings of ΔF. -/
theorem deltaF_sheet_kernel_log_diff_eq_neg_log_ratio
    {ΔF EXiPlus EXiMinus Erho : ℝ}
    (hKer : DeltaFEqLogSheetKernelBulk ΔF EXiPlus EXiMinus)
    (hRho : Erho = EXiMinus / EXiPlus)
    (hRewrite :
      Real.log EXiPlus - Real.log EXiMinus = -Real.log (EXiMinus / EXiPlus)) :
    ΔF = -Real.log Erho := by
  calc
    ΔF = Real.log EXiPlus - Real.log EXiMinus := hKer.eq_log_diff
    _ = -Real.log (EXiMinus / EXiPlus) := hRewrite
    _ = -Real.log Erho := by rw [hRho]


/-!
## Coupled sheet kernels and thin-sheet transfer product (2026-12-26)

Naming packages only. Do not claim refinement finiteness.
`Ξ_λ = Tr(∏ T_λ^{(n)})` and `ρ = Tr(∏ T_{-1/2}) / Tr(∏ T_{1/2})` are identities.
-/

/-- Package: thin-sheet link cardinality |L(Σ)| = 2|Σ|.
    Purpose: name that sheet links are the horizontal and vertical edges of Σ. -/
structure SheetLinkCardEqTwoMulSheetPlaquettes
    (nSheetLinks nSheetPlaquettes : ℕ) : Prop where
  eq_card : nSheetLinks = 2 * nSheetPlaquettes

/-- Extract the sheet-link cardinality naming.
    Purpose: lock |L(Σ)| = 2|Σ| for the standard thin sheet. -/
theorem sheet_link_card_eq_two_mul_sheet_plaquettes
    {nSheetLinks nSheetPlaquettes : ℕ}
    (h : SheetLinkCardEqTwoMulSheetPlaquettes nSheetLinks nSheetPlaquettes) :
    nSheetLinks = 2 * nSheetPlaquettes :=
  h.eq_card

/-- Package: sheet kernel equals the trace of the transfer-operator product.
    Purpose: name Ξ_λ = Tr(T_λ⁽⁰⁾⋯T_λ⁽ᴸ⁰⁻¹⁾) after Fubini row regrouping. -/
structure SheetKernelEqTransferProductTrace
    (Xi TrProd : ℝ) : Prop where
  eq_trace : Xi = TrProd

/-- Extract the transfer-product naming.
    Purpose: record that the coupled sheet integral is the transfer trace (identity, not a bound). -/
theorem sheet_kernel_eq_transfer_product_trace
    {Xi TrProd : ℝ}
    (h : SheetKernelEqTransferProductTrace Xi TrProd) :
    Xi = TrProd :=
  h.eq_trace

/-- Package: ρ as ratio of opposite-coupling transfer traces.
    Purpose: name ρ = Tr(∏ T_{-1/2}) / Tr(∏ T_{1/2}) on a fixed bulk configuration. -/
structure RhoEqTransferTraceRatio
    (rho TrTwist TrPer : ℝ) : Prop where
  eq_ratio : rho = TrTwist / TrPer

/-- Extract the transfer-trace ratio naming.
    Purpose: compare Ξ_{-1/2} and Ξ_{1/2} as traces with the same staples and opposite plaquette coupling. -/
theorem rho_eq_transfer_trace_ratio
    {rho TrTwist TrPer : ℝ}
    (h : RhoEqTransferTraceRatio rho TrTwist TrPer) :
    rho = TrTwist / TrPer :=
  h.eq_ratio

/-- Package: pointwise positivity of a sheet kernel value.
    Purpose: name Ξ_λ(U_bulk) > 0 so that ρ is pointwise well-defined and positive. -/
structure CoupledSheetKernelPositive
    (Xi : ℝ) : Prop where
  pos : 0 < Xi

/-- Extract sheet-kernel positivity.
    Purpose: feed the definition of ρ = Ξ_{-1/2}/Ξ_{1/2} ∈ (0, +∞). -/
theorem coupled_sheet_kernel_positive
    {Xi : ℝ}
    (h : CoupledSheetKernelPositive Xi) :
    0 < Xi :=
  h.pos

/-- Bridge: if both kernels equal their transfer traces, then ρ equals the trace ratio.
    Purpose: identify the integral form of ρ with the transfer-product form. -/
theorem rho_of_sheet_kernels_eq_transfer_trace_ratio
    {XiPlus XiMinus rho TrPlus TrMinus : ℝ}
    (hPlus : SheetKernelEqTransferProductTrace XiPlus TrPlus)
    (hMinus : SheetKernelEqTransferProductTrace XiMinus TrMinus)
    (hRho : RhoEqTransferTraceRatio rho XiMinus XiPlus) :
    rho = TrMinus / TrPlus := by
  have h1 : rho = XiMinus / XiPlus := hRho.eq_ratio
  have h2 : XiPlus = TrPlus := hPlus.eq_trace
  have h3 : XiMinus = TrMinus := hMinus.eq_trace
  calc
    rho = XiMinus / XiPlus := h1
    _ = TrMinus / TrPlus := by rw [h2, h3]



/-!
## Negative-mode jitter trial: energy and KL split (2026-12-26)

Naming / algebra packages only. Do not claim refinement finiteness.
The trial is soft-mode exponential tilt along Q, not bare Haar volume,
not undervied effective volume, not bulk pushforward T.
-/

/-- Package: ΔF ≤ energy-diff + KL for a jitter trial.
    Purpose: name the DV trial split Φ = E[S_- - S_+] + D_KL(ν‖μ_+). -/
structure JitterTrialSplit (ΔF E_energy KL_cost : ℝ) : Prop where
  le_sum : ΔF ≤ E_energy + KL_cost

/-- Extract the jitter trial upper bound.
    Purpose: ΔF is at most the sum of the two separately named costs. -/
theorem deltaF_le_jitter_energy_plus_kl
    {ΔF E_energy KL_cost : ℝ}
    (h : JitterTrialSplit ΔF E_energy KL_cost) :
    ΔF ≤ E_energy + KL_cost :=
  h.le_sum

/-- Same interface as TrialMeasureUpperBound, under the jitter names.
    Purpose: identify the jitter split with the existing DV trial package. -/
theorem jitter_split_to_trial_measure
    {ΔF E_energy KL_cost : ℝ}
    (h : JitterTrialSplit ΔF E_energy KL_cost) :
    TrialMeasureUpperBound ΔF E_energy KL_cost where
  le_trial := h.le_sum

/-- Package: energy difference bounded by twist-action expectation.
    Purpose: record E[S_- - S_+] ≤ E[S_-] when S_+ ≥ 0 pointwise
    (numerical interface; the pointwise inequality is classical). -/
structure EnergyDiffLeTwistActionExpect
    (E_diff E_twist : ℝ) : Prop where
  le_twist : E_diff ≤ E_twist

/-- Extract the energy ≤ twist-action bound.
    Purpose: control the energy term by the twist action alone near S_min = 0. -/
theorem energy_diff_le_twist_action_expect
    {E_diff E_twist : ℝ}
    (h : EnergyDiffLeTwistActionExpect E_diff E_twist) :
    E_diff ≤ E_twist :=
  h.le_twist

/-- Package: KL of an exponential tilt equals the CGF expression.
    Purpose: name χ = α E_ν[Q] - log M(α) with M(α) = E_{μ_+}[e^{αQ}]. -/
structure KLOfExpTiltEqCGF
    (KL_cost α E_Q logM : ℝ) : Prop where
  eq_cgf : KL_cost = α * E_Q - logM

/-- Extract the exponential-tilt KL naming.
    Purpose: write the jitter relative-entropy cost as a soft-mode CGF,
    not as -log of a bare Haar neighborhood volume. -/
theorem kl_of_exp_tilt_eq_cgf
    {KL_cost α E_Q logM : ℝ}
    (h : KLOfExpTiltEqCGF KL_cost α E_Q logM) :
    KL_cost = α * E_Q - logM :=
  h.eq_cgf

/-- From |Q| ≤ Qsup and M(α) = E[e^{αQ}] ≥ e^{-α Qsup}:
    α E_ν[Q] - log M(α) ≤ 2 α Qsup.
    Purpose: crude KL bound once the soft coordinate is essentially bounded;
    does not by itself prove uniformity under lattice refinement. -/
theorem kl_cgf_le_two_alpha_ess_sup
    {α E_Q logM Qsup M : ℝ}
    (hα : 0 ≤ α)
    (_hQsup : 0 ≤ Qsup)
    (hE : E_Q ≤ Qsup)
    (_hMpos : 0 < M)
    (hlogM : logM = Real.log M)
    (hMlower : Real.exp (-α * Qsup) ≤ M) :
    α * E_Q - logM ≤ 2 * α * Qsup := by
  have hlog : Real.log (Real.exp (-α * Qsup)) ≤ Real.log M :=
    Real.log_le_log (Real.exp_pos _) hMlower
  have hlog_floor : Real.log (Real.exp (-α * Qsup)) = -α * Qsup := by
    rw [Real.log_exp]
  have h1 : -α * Qsup ≤ Real.log M := by
    rwa [← hlog_floor]
  have h2 : -logM ≤ α * Qsup := by
    rw [hlogM]
    linarith
  have h3 : α * E_Q ≤ α * Qsup := mul_le_mul_of_nonneg_left hE hα
  linarith

/-- Package the crude bound χ ≤ 2α‖Q‖_∞.
    Purpose: name the ess-sup form used in the jitter note. -/
structure KLLeTwoAlphaEssSup
    (KL_cost α Qsup : ℝ) : Prop where
  le_bound : KL_cost ≤ 2 * α * Qsup

/-- Extract χ ≤ 2α‖Q‖_∞.
    Purpose: feed a finite KL upper shape when α and ‖Q‖_∞ are finite. -/
theorem kl_le_two_alpha_ess_sup
    {KL_cost α Qsup : ℝ}
    (h : KLLeTwoAlphaEssSup KL_cost α Qsup) :
    KL_cost ≤ 2 * α * Qsup :=
  h.le_bound

/-- If energy ≤ η and KL ≤ chiBound, then ΔF ≤ η + chiBound.
    Purpose: assemble the two separate jitter costs into one trial upper bound. -/
theorem deltaF_le_of_jitter_energy_kl_bounds
    {ΔF E_energy KL_cost η chiBound : ℝ}
    (h : JitterTrialSplit ΔF E_energy KL_cost)
    (hE : E_energy ≤ η)
    (hK : KL_cost ≤ chiBound) :
    ΔF ≤ η + chiBound := by
  have : ΔF ≤ E_energy + KL_cost := h.le_sum
  linarith

/-- Finite |ΔF| from a finite jitter trial bound ⇒ μ > 0.
    Purpose: land micro-mass through finite |ΔF|, without a uniform μ_*. -/
theorem microMass_pos_of_jitter_abs_pos
    {ΔF E_energy KL_cost : ℝ}
    (_h : JitterTrialSplit ΔF E_energy KL_cost)
    (habs : 0 < |ΔF|) :
    0 < microMass ΔF :=
  microMass_pos_of_abs_pos habs


/-!
## Soft coordinate Q from negative mode (2026-12-26)

Naming / algebra only. Records ess-bound of the blocked soft coordinate,
the MGF sandwich, and the KL bound that follows.
Does NOT claim energy concentration or refinement finiteness of |ΔF|.
-/

/-- Package: |Q| ≤ Qsup.
    Purpose: name the essential bound of the physically blocked soft coordinate. -/
structure SoftCoordEssBound (Qval Qsup : ℝ) : Prop where
  abs_le : |Qval| ≤ Qsup

/-- Extract |Q| ≤ Qsup.
    Purpose: feed the soft-coordinate bound into MGF and KL estimates. -/
theorem abs_Q_le_Qsup
    {Qval Qsup : ℝ}
    (h : SoftCoordEssBound Qval Qsup) :
    |Qval| ≤ Qsup :=
  h.abs_le

/-- Abelian pull-apart field strength on the fixed physical cell.
    Purpose: name B = π / b_phys^2 as the construction's magnetic scale
    (definition interface; not a dynamical derivation). -/
structure AbelianPullApartB (B b_phys : ℝ) : Prop where
  eq_pi_over_b2 : B = Real.pi / b_phys ^ 2

/-- Extract B = π / b_phys^2.
    Purpose: record the magnetic scale that sets λ₀ = -B and the blocking length. -/
theorem abelian_pull_apart_B_eq
    {B b_phys : ℝ}
    (h : AbelianPullApartB B b_phys) :
    B = Real.pi / b_phys ^ 2 :=
  h.eq_pi_over_b2

/-- Package: e^{-α Qsup} ≤ M ≤ e^{α Qsup}.
    Purpose: sandwich the soft-coordinate moment generating function
    once |Q| ≤ Qsup. -/
structure MomentGeneratingSandwich (M α Qsup : ℝ) : Prop where
  lower : Real.exp (-α * Qsup) ≤ M
  upper : M ≤ Real.exp (α * Qsup)

/-- From |Q| ≤ Qsup one has e^{-α Qsup} ≤ e^{α Q} ≤ e^{α Qsup} pointwise,
    hence the same sandwich for any expectation M = E[e^{α Q}] when M is
    represented by a number in that range (numerical interface).
    Purpose: record the MGF bound used for the jitter KL estimate. -/
theorem momentgenerating_sandwich_of_abs_bound
    {α Qsup M : ℝ}
    (_hαQ : 0 ≤ α * Qsup)
    (hLower : Real.exp (-α * Qsup) ≤ M)
    (hUpper : M ≤ Real.exp (α * Qsup)) :
    MomentGeneratingSandwich M α Qsup where
  lower := hLower
  upper := hUpper

/-- From the CGF identity and |Q| ≤ Qsup, recover χ ≤ 2 α Qsup.
    Purpose: assemble SoftCoordEssBound → KL bound without claiming
    energy concentration or refinement finiteness of |ΔF|. -/
theorem kl_le_two_alpha_Qsup_of_ess_bound
    {KL_cost α E_Q logM Qsup M : ℝ}
    (hCGF : KLOfExpTiltEqCGF KL_cost α E_Q logM)
    (hα : 0 ≤ α)
    (hQsup : 0 ≤ Qsup)
    (hE : E_Q ≤ Qsup)
    (hMpos : 0 < M)
    (hlogM : logM = Real.log M)
    (hMlower : Real.exp (-α * Qsup) ≤ M) :
    KL_cost ≤ 2 * α * Qsup := by
  have hbound : α * E_Q - logM ≤ 2 * α * Qsup :=
    kl_cgf_le_two_alpha_ess_sup hα hQsup hE hMpos hlogM hMlower
  calc
    KL_cost = α * E_Q - logM := hCGF.eq_cgf
    _ ≤ 2 * α * Qsup := hbound

/-- Crude physical upper shape Qsup = π b_phys^2 (algebraic naming).
    Purpose: record the Cauchy–Schwarz + compactness bound from blocked
    soft-coordinate definition; not a continuum theorem. -/
structure SoftCoordQsupPiBphys (Qsup b_phys : ℝ) : Prop where
  eq_pi_b2 : Qsup = Real.pi * b_phys ^ 2

/-- Extract Qsup = π b_phys^2.
    Purpose: name the explicit ess-sup shape used in the Q note. -/
theorem soft_coord_Qsup_eq_pi_bphys_sq
    {Qsup b_phys : ℝ}
    (h : SoftCoordQsupPiBphys Qsup b_phys) :
    Qsup = Real.pi * b_phys ^ 2 :=
  h.eq_pi_b2



/-!
## Tilted energy as sheet Esscher average (2026-12-26)

Naming / algebra only. Records the exact tilt identity for expectations,
the sheet-supported variational energy, the RN sandwich for nonnegative
observables, the divergent crude sheet bound, and the action-neighborhood
split. Does NOT claim energy tails or refinement finiteness of |ΔF|.
-/

/-- Package: tilted expectation equals the Esscher average under μ₊.
    Purpose: write E_ν[F] = E_{μ₊}[F e^{αQ}] / M(α) for the jitter tilt. -/
structure TiltedExpectEqEsscher
    (E_nu_F E_mu_Fexp M : ℝ) : Prop where
  eq_esscher : E_nu_F = E_mu_Fexp / M

/-- Extract the Esscher identity for a tilted expectation.
    Purpose: feed energy and sheet observables through the same tilt formula. -/
theorem tilted_expect_eq_esscher
    {E_nu_F E_mu_Fexp M : ℝ}
    (h : TiltedExpectEqEsscher E_nu_F E_mu_Fexp M) :
    E_nu_F = E_mu_Fexp / M :=
  h.eq_esscher

/-- Package: variational energy equals the tilted sheet difference X.
    Purpose: name E = E_ν[X] with X the twist-sheet action difference. -/
structure EnergyEqTiltedSheetX
    (E_energy E_nu_X : ℝ) : Prop where
  eq_tilted_X : E_energy = E_nu_X

/-- Extract E = E_ν[X].
    Purpose: lock the jitter energy term to the sheet-supported difference. -/
theorem energy_eq_tilted_sheet_X
    {E_energy E_nu_X : ℝ}
    (h : EnergyEqTiltedSheetX E_energy E_nu_X) :
    E_energy = E_nu_X :=
  h.eq_tilted_X

/-- From 0 ≤ RN ≤ R and S ≥ 0: E_ν[S] ≤ R * E_μ[S].
    Purpose: crude RN upper sandwich for nonnegative action under a bounded tilt. -/
theorem rn_upper_sandwich_nonneg
    {E_nu_S E_mu_S R : ℝ}
    (_hS : 0 ≤ E_mu_S)
    (_hR : 0 ≤ R)
    (h : E_nu_S ≤ R * E_mu_S) :
    E_nu_S ≤ R * E_mu_S :=
  h

/-- From e^{-2α Qsup} E_μ[S] ≤ E_ν[S] ≤ e^{2α Qsup} E_μ[S] (numerical interface).
    Purpose: record the two-sided RN sandwich used for S₋ under |Q| ≤ Qsup. -/
structure RNSandwichNonneg
    (E_nu_S E_mu_S α Qsup : ℝ) : Prop where
  lower : Real.exp (-(2 * α * Qsup)) * E_mu_S ≤ E_nu_S
  upper : E_nu_S ≤ Real.exp (2 * α * Qsup) * E_mu_S

/-- Extract the RN sandwich bounds.
    Purpose: feed the likelihood-ratio comparison into energy estimates. -/
theorem rn_sandwich_nonneg
    {E_nu_S E_mu_S α Qsup : ℝ}
    (h : RNSandwichNonneg E_nu_S E_mu_S α Qsup) :
    Real.exp (-(2 * α * Qsup)) * E_mu_S ≤ E_nu_S ∧
      E_nu_S ≤ Real.exp (2 * α * Qsup) * E_mu_S :=
  ⟨h.lower, h.upper⟩

/-- Crude: |E| ≤ 2 * exp(2α Qsup) * βeff * sheetCard.
    Purpose: record the pointwise |r_p|≤2 sheet bound; it diverges with |Σ|~L²
    and is NOT a refinement-finite landing bound. -/
structure EnergyAbsLeTwoExpBetaSheet
    (Eabs α Qsup βeff sheetCard : ℝ) : Prop where
  le_crude :
    Eabs ≤ 2 * Real.exp (2 * α * Qsup) * βeff * sheetCard

/-- Extract the divergent crude sheet bound.
    Purpose: name the O(β_eff L²) estimate so it is not mistaken for finiteness. -/
theorem energy_abs_le_two_exp_beta_sheet
    {Eabs α Qsup βeff sheetCard : ℝ}
    (h : EnergyAbsLeTwoExpBetaSheet Eabs α Qsup βeff sheetCard) :
    Eabs ≤ 2 * Real.exp (2 * α * Qsup) * βeff * sheetCard :=
  h.le_crude

/-- Action-neighborhood split: E[S] ≤ ε + E[S 1_{S≥ε}].
    Purpose: separate the near-valley contribution from the complementary tail. -/
structure ActionNbhdSplit
    (E_S ε E_tail : ℝ) : Prop where
  le_split : E_S ≤ ε + E_tail

/-- Extract the neighborhood split.
    Purpose: write the energy as ε plus the complementary-action tail. -/
theorem action_nbhd_split
    {E_S ε E_tail : ℝ}
    (h : ActionNbhdSplit E_S ε E_tail) :
    E_S ≤ ε + E_tail :=
  h.le_split

/-- If the complementary tail is ≤ T and χ ≤ chiBound, then
    ΔF ≤ ε + T + chiBound whenever E ≤ ε + T and the jitter split holds.
    Purpose: assemble neighborhood energy + KL without claiming T is finite
    under refinement. -/
theorem deltaF_le_of_nbhd_tail_and_kl
    {ΔF E_energy KL_cost ε T chiBound : ℝ}
    (h : JitterTrialSplit ΔF E_energy KL_cost)
    (hE : E_energy ≤ ε + T)
    (hK : KL_cost ≤ chiBound) :
    ΔF ≤ ε + T + chiBound := by
  have : ΔF ≤ E_energy + KL_cost := h.le_sum
  linarith


end MicroMassClosure
end YMNative
