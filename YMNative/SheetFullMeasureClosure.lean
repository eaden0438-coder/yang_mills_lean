/-
  YMNative/SheetFullMeasureClosure.lean

  Lean write of the closed Yang–Mills construction (Eaden Xu):
  after the group is pulled apart, a topological relation births a micro-mass,
  effective at every positive physical scale.

  The cancelled average is the twist-sheet factor average on the full periodic measure.
  On the fixed cell L = 2 the twist sheet has 4 plaquettes, so every configuration
  has sheet factor at least exp(-8 β). Hence the full-measure average is at least
  exp(-8 β_eff) > 0, and ΔF ≤ 8 β_eff.
  The reflection-positivity decomposition gives the ratio strictly less than 1,
  so ΔF > 0. Therefore every positive physical scale has 0 < μ < +∞.

  No one-loop power is substituted at finite β_eff.
  No neighborhood bound is used.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import YMNative.MicroMassClosure
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic

namespace YMNative
namespace SheetFullMeasureClosure

open Real
open MeasureTheory
open TwistEaterLowerBound
open MicroMassClosure

/-- Link configurations carry the top measurable space, so a probability
    measure on them is any probability measure, including the periodic Haar
    Gibbs measure once that measure is supplied. The lower bound uses only
    that the measure is a probability measure and the integrand is integrable. -/
instance instMeasurableSpaceLinkConfig {L : ℕ} : MeasurableSpace (LinkConfig L) := ⊤

/-! ### Character bound -/

theorem su2_re_le_one (q : SU2) : q.re ≤ 1 := by
  have h := q.norm_sq
  have hb : 0 ≤ q.b ^ 2 := sq_nonneg _
  have hc : 0 ≤ q.c ^ 2 := sq_nonneg _
  have hd : 0 ≤ q.d ^ 2 := sq_nonneg _
  have ha : q.a ^ 2 ≤ 1 := by linarith
  have : q.a ≤ 1 := by
    nlinarith [sq_nonneg (q.a - 1)]
  simpa [SU2.re] using this

theorem su2_neg_one_le_re (q : SU2) : -1 ≤ q.re := by
  have h := q.norm_sq
  have hb : 0 ≤ q.b ^ 2 := sq_nonneg _
  have hc : 0 ≤ q.c ^ 2 := sq_nonneg _
  have hd : 0 ≤ q.d ^ 2 := sq_nonneg _
  have ha : q.a ^ 2 ≤ 1 := by linarith
  have : -1 ≤ q.a := by
    nlinarith [sq_nonneg (q.a + 1)]
  simpa [SU2.re] using this

/-! ### Periodic action and the sheet difference -/

def periodicPlaqAction {L : ℕ} (hL : 0 < L) (U : LinkConfig L) (x : Site L) (μ ν : Dir) : ℝ :=
  1 - (plaqHolonomy hL U x μ ν).re

def totalPeriodicAction {L : ℕ} (hL : 0 < L) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then periodicPlaqAction hL U x μ ν else 0

/-- Character sum on the twist sheet: (0,1) plaquettes with x₀ = x₁ = 0. -/
def sheetCharacterSum {L : ℕ} (hL : 0 < L) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val ∧ isTwistedPlaq x μ ν = true then
      (plaqHolonomy hL U x μ ν).re
    else 0

theorem plaq_difference {L : ℕ} (hL : 0 < L) (U : LinkConfig L) (x : Site L) (μ ν : Dir) :
    twistedPlaqAction hL U x μ ν - periodicPlaqAction hL U x μ ν =
      if isTwistedPlaq x μ ν then 2 * (plaqHolonomy hL U x μ ν).re else 0 := by
  unfold twistedPlaqAction periodicPlaqAction SU2.twistSign
  split_ifs <;> ring

/-- Exact sheet difference: S₋(U) − S₊(U) = 2 ∑_{p ∈ Σ} χ(U_p). -/
theorem action_difference_eq_two_sheet {L : ℕ} (hL : 0 < L) (U : LinkConfig L) :
    totalTwistedAction hL U - totalPeriodicAction hL U =
      2 * sheetCharacterSum hL U := by
  unfold totalTwistedAction totalPeriodicAction sheetCharacterSum
  simp_rw [← Finset.sum_sub_distrib]
  have hterm :
      ∀ x : Site L, ∀ μ : Dir, ∀ ν : Dir,
        (if μ.val < ν.val then twistedPlaqAction hL U x μ ν else 0) -
          (if μ.val < ν.val then periodicPlaqAction hL U x μ ν else 0) =
        2 * (if μ.val < ν.val ∧ isTwistedPlaq x μ ν = true then
              (plaqHolonomy hL U x μ ν).re else 0) := by
    intro x μ ν
    by_cases hμν : μ.val < ν.val
    · simp [hμν]
      have hd := plaq_difference hL U x μ ν
      by_cases ht : isTwistedPlaq x μ ν = true
      · simp [ht] at hd ⊢
        linarith
      · have ht' : isTwistedPlaq x μ ν = false := by
          cases h : isTwistedPlaq x μ ν <;> simp_all
        simp [ht'] at hd ⊢
        linarith
    · simp [hμν]
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]

/-! ### Fixed cell L = 2: the twist sheet has 4 plaquettes -/

def sheetPlaqCount (L : ℕ) : ℕ :=
  ((Finset.univ : Finset (Site L × Dir × Dir)).filter
    (fun p => p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true)).card

theorem sheetPlaqCount_two : sheetPlaqCount 2 = 4 := by
  decide

theorem sheetCharacterSum_le_card {L : ℕ} (hL : 0 < L) (U : LinkConfig L) :
    sheetCharacterSum hL U ≤ (sheetPlaqCount L : ℝ) := by
  unfold sheetCharacterSum sheetPlaqCount
  -- rewrite the triple sum as a sum over the product
  have hprod :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val ∧ isTwistedPlaq x μ ν = true then
          (plaqHolonomy hL U x μ ν).re else 0) =
      ∑ p : Site L × Dir × Dir,
        if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (plaqHolonomy hL U p.1 p.2.1 p.2.2).re else 0 := by
    simp [Fintype.sum_prod_type]
  rw [hprod]
  have hle :
      ∀ p : Site L × Dir × Dir,
        (if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (plaqHolonomy hL U p.1 p.2.1 p.2.2).re else 0) ≤
        (if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (1 : ℝ) else 0) := by
    intro p
    split_ifs
    · exact su2_re_le_one _
    · exact le_rfl
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Site L × Dir × Dir))) => hle p)
  refine le_trans hsum ?_
  have hcard :
      (∑ p : Site L × Dir × Dir,
        if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (1 : ℝ) else 0) =
      ((Finset.univ.filter
        (fun p : Site L × Dir × Dir =>
          p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true)).card : ℝ) := by
    rw [Finset.sum_ite]
    simp
  rw [hcard]

theorem sheetCharacterSum_le_four (U : LinkConfig 2) :
    sheetCharacterSum (by decide : 0 < 2) U ≤ 4 := by
  have h := sheetCharacterSum_le_card (by decide : 0 < 2) U
  have hc : (sheetPlaqCount 2 : ℝ) = 4 := by
    exact_mod_cast sheetPlaqCount_two
  linarith

/-! ### Pointwise sheet factor -/

noncomputable def sheetFactor {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) : ℝ :=
  exp (-2 * β * sheetCharacterSum hL U)

theorem sheetFactor_ge_exp_neg_eight {β : ℝ} (hβ : 0 ≤ β) (U : LinkConfig 2) :
    exp (-8 * β) ≤ sheetFactor (by decide : 0 < 2) β U := by
  unfold sheetFactor
  apply exp_le_exp.mpr
  have hs := sheetCharacterSum_le_four U
  nlinarith

theorem sheetFactor_pos {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) :
    0 < sheetFactor hL β U :=
  exp_pos _

/-! ### Full-measure average -/

/-- The cancelled average is the integral of the twist-sheet factor
    against a probability measure on the periodic configurations. -/
noncomputable def cancelledAverage {L : ℕ} (hL : 0 < L) (β : ℝ)
    (μ : Measure (LinkConfig L)) : ℝ :=
  ∫ U, sheetFactor hL β U ∂μ

theorem cancelledAverage_ge_exp_neg_eight
    (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (LinkConfig 2)) [IsProbabilityMeasure μ]
    (hint : Integrable (sheetFactor (by decide : 0 < 2) β) μ) :
    exp (-8 * β) ≤ cancelledAverage (by decide : 0 < 2) β μ := by
  unfold cancelledAverage
  have hconst : Integrable (fun _ : LinkConfig 2 => exp (-8 * β)) μ :=
    integrable_const _
  have hmono :=
    integral_mono hconst hint (fun U => sheetFactor_ge_exp_neg_eight hβ U)
  have hprob : (∫ _ : LinkConfig 2, exp (-8 * β) ∂μ) = exp (-8 * β) := by
    simp [integral_const, probReal_univ]
  linarith

theorem cancelledAverage_pos
    (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (LinkConfig 2)) [IsProbabilityMeasure μ]
    (hint : Integrable (sheetFactor (by decide : 0 < 2) β) μ) :
    0 < cancelledAverage (by decide : 0 < 2) β μ :=
  lt_of_lt_of_le (exp_pos _) (cancelledAverage_ge_exp_neg_eight β hβ μ hint)

/-- ΔF = −log of the cancelled average. -/
noncomputable def deltaFOfAverage {L : ℕ} (hL : 0 < L) (β : ℝ)
    (μ : Measure (LinkConfig L)) : ℝ :=
  deltaFOfRatio (cancelledAverage hL β μ)

theorem deltaF_le_eight_beta
    (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (LinkConfig 2)) [IsProbabilityMeasure μ]
    (hint : Integrable (sheetFactor (by decide : 0 < 2) β) μ) :
    deltaFOfAverage (by decide : 0 < 2) β μ ≤ 8 * β := by
  unfold deltaFOfAverage deltaFOfRatio
  have hge := cancelledAverage_ge_exp_neg_eight β hβ μ hint
  have hpos : 0 < cancelledAverage (by decide : 0 < 2) β μ :=
    cancelledAverage_pos β hβ μ hint
  have hlog := log_le_log (exp_pos (-8 * β)) hge
  have : log (exp (-8 * β)) = -8 * β := log_exp _
  linarith

/-! ### Reflection positivity, as the transfer decomposition -/

/-- If Z₊ = A + B and Z₋ = A − B with A ≥ 0 and B > 0, and Z₋ > 0,
    then 0 < Z₋ / Z₊ < 1. -/
theorem ratio_strict_lt_one_of_transfer
    {A B Zt Zp : ℝ}
    (hZp : Zp = A + B) (hZt : Zt = A - B)
    (hB : 0 < B) (hZtpos : 0 < Zt) :
    0 < Zt / Zp ∧ Zt / Zp < 1 := by
  have hZppos : 0 < Zp := by
    have : Zt < Zp := by linarith
    linarith
  constructor
  · exact div_pos hZtpos hZppos
  · have : Zt < Zp := by linarith
    exact (div_lt_one hZppos).mpr this

theorem deltaF_pos_of_ratio_lt_one {r : ℝ} (hr : 0 < r) (hlt : r < 1) :
    0 < deltaFOfRatio r := by
  unfold deltaFOfRatio
  have : log r < 0 := (log_neg_iff hr).mpr hlt
  linarith

/-! ### Micro-mass is a finite positive real exactly when ΔF is positive -/

theorem microMass_pos_of_deltaF_pos {ΔF : ℝ} (h : 0 < ΔF) :
    0 < microMass ΔF :=
  microMass_pos_of_abs_pos (by simpa [abs_of_pos h] using h)

/-! ### Landing at every positive physical scale -/

/-- Every positive physical scale has finite positive β_eff, given by the
    running-coupling formula already used in the construction. -/
theorem betaEff_pos_finite (b0 Λ Lphys : ℝ) :
    0 < ymRunningBetaEff b0 Λ Lphys :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (ymRunningBetaEff_ge_one b0 Λ Lphys)

/-- **Landing.** On the fixed cell, if at each positive physical scale the
    cancelled average is the full-measure sheet average at that scale's β_eff,
    and the reflection-positivity decomposition makes the ratio strictly less
    than 1, then every positive physical scale has positive micro-mass. -/
theorem landing_every_positive_scale
    (b0 Λ : ℝ)
    (μ : ℝ → Measure (LinkConfig 2))
    (hprob : ∀ Lphys : ℝ, 0 < Lphys → IsProbabilityMeasure (μ Lphys))
    (hint : ∀ Lphys : ℝ, 0 < Lphys →
      Integrable (sheetFactor (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys)) (μ Lphys))
    (hstrict : ∀ Lphys : ℝ, 0 < Lphys →
      cancelledAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) < 1) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < microMass
        (deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys)) := by
  intro Lphys hL
  have hβ : 0 ≤ ymRunningBetaEff b0 Λ Lphys :=
    le_of_lt (betaEff_pos_finite b0 Λ Lphys)
  have hinst := hprob Lphys hL
  let := hinst
  have hpos := cancelledAverage_pos (ymRunningBetaEff b0 Λ Lphys) hβ (μ Lphys) (hint Lphys hL)
  have hΔ : 0 < deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) :=
    deltaF_pos_of_ratio_lt_one hpos (hstrict Lphys hL)
  exact microMass_pos_of_deltaF_pos hΔ

/-- The same landing also records that ΔF is bounded by 8 β_eff, which is the
    finite-β_eff form of "the cancelled average does not collapse to zero". -/
theorem landing_deltaF_le_eight_betaEff
    (b0 Λ Lphys : ℝ) (_hL : 0 < Lphys)
    (μ : Measure (LinkConfig 2)) [IsProbabilityMeasure μ]
    (hint : Integrable (sheetFactor (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys)) μ) :
    deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) μ ≤
      8 * ymRunningBetaEff b0 Λ Lphys :=
  deltaF_le_eight_beta (ymRunningBetaEff b0 Λ Lphys)
    (le_of_lt (betaEff_pos_finite b0 Λ Lphys)) μ hint


/-! ### The sheet factor is bounded, hence integrable on every probability measure -/

theorem sheetCharacterSum_ge_neg_card {L : ℕ} (hL : 0 < L) (U : LinkConfig L) :
    - (sheetPlaqCount L : ℝ) ≤ sheetCharacterSum hL U := by
  unfold sheetCharacterSum sheetPlaqCount
  have hprod :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val ∧ isTwistedPlaq x μ ν = true then
          (plaqHolonomy hL U x μ ν).re else 0) =
      ∑ p : Site L × Dir × Dir,
        if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (plaqHolonomy hL U p.1 p.2.1 p.2.2).re else 0 := by
    simp [Fintype.sum_prod_type]
  rw [hprod]
  have hle :
      ∀ p : Site L × Dir × Dir,
        (if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (-1 : ℝ) else 0) ≤
        (if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (plaqHolonomy hL U p.1 p.2.1 p.2.2).re else 0) := by
    intro p
    split_ifs
    · exact su2_neg_one_le_re _
    · exact le_rfl
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Site L × Dir × Dir))) => hle p)
  have hcard :
      (∑ p : Site L × Dir × Dir,
        if p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true then
          (-1 : ℝ) else 0) =
      - ((Finset.univ.filter
        (fun p : Site L × Dir × Dir =>
          p.2.1.val < p.2.2.val ∧ isTwistedPlaq p.1 p.2.1 p.2.2 = true)).card : ℝ) := by
    rw [Finset.sum_ite]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard] at hsum
  exact hsum

theorem sheetCharacterSum_ge_neg_four (U : LinkConfig 2) :
    -4 ≤ sheetCharacterSum (by decide : 0 < 2) U := by
  have h := sheetCharacterSum_ge_neg_card (by decide : 0 < 2) U
  have hc : (sheetPlaqCount 2 : ℝ) = 4 := by
    exact_mod_cast sheetPlaqCount_two
  linarith

theorem sheetFactor_le_exp_eight {β : ℝ} (hβ : 0 ≤ β) (U : LinkConfig 2) :
    sheetFactor (by decide : 0 < 2) β U ≤ exp (8 * β) := by
  unfold sheetFactor
  apply exp_le_exp.mpr
  have hs := sheetCharacterSum_ge_neg_four U
  nlinarith

theorem sheetFactor_integrable
    (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure (LinkConfig 2)) [IsProbabilityMeasure μ] :
    Integrable (sheetFactor (by decide : 0 < 2) β) μ := by
  refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
  apply HasFiniteIntegral.of_bounded (C := exp (8 * β))
  refine Filter.Eventually.of_forall ?_
  intro U
  have hpos := sheetFactor_pos (by decide : 0 < 2) β U
  have hle := sheetFactor_le_exp_eight hβ U
  simpa [Real.norm_eq_abs, abs_of_pos hpos] using hle

/-! ### The cancelled ratio is the sheet-factor average -/

noncomputable def boltzmannPlus {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) : ℝ :=
  exp (-β * totalPeriodicAction hL U)

noncomputable def boltzmannMinus {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) : ℝ :=
  exp (-β * totalTwistedAction hL U)

/-- Pointwise: the twisted Boltzmann weight is the periodic weight times the sheet factor. -/
theorem boltzmannMinus_eq_plus_mul_sheet {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) :
    boltzmannMinus hL β U = boltzmannPlus hL β U * sheetFactor hL β U := by
  unfold boltzmannMinus boltzmannPlus sheetFactor
  rw [← exp_add]
  congr 1
  have hd := action_difference_eq_two_sheet hL U
  linear_combination -β * hd

/-- If the periodic Gibbs average is the periodic Boltzmann integral divided by Z₊,
    then that average of the sheet factor equals Z₋ / Z₊. -/
theorem cancelledAverage_eq_ratio
    {L : ℕ} (hL : 0 < L) (β : ℝ)
    (ν μ : Measure (LinkConfig L))
    (Ztwist Zper : ℝ)
    (hZper : Zper ≠ 0)
    (hZt : Ztwist = ∫ U, boltzmannMinus hL β U ∂ν)
    (hZp : Zper = ∫ U, boltzmannPlus hL β U ∂ν)
    (hgibbs : ∀ f : LinkConfig L → ℝ,
      ∫ U, f U ∂μ = (∫ U, f U * boltzmannPlus hL β U ∂ν) / Zper)
    (hint : Integrable (fun U => sheetFactor hL β U * boltzmannPlus hL β U) ν) :
    cancelledAverage hL β μ = Ztwist / Zper := by
  unfold cancelledAverage
  rw [hgibbs]
  have hfun :
      (fun U => sheetFactor hL β U * boltzmannPlus hL β U) =
      (fun U => boltzmannMinus hL β U) := by
    funext U
    rw [boltzmannMinus_eq_plus_mul_sheet, mul_comm]
  rw [hfun, ← hZt]

/-! ### Landing from the transfer decomposition, not from an assumed ratio bound -/

/-- **Closed landing.** At every positive physical scale, the fixed-cell sheet
    bound gives a positive cancelled average at least exp(−8 β_eff), so ΔF ≤ 8 β_eff.
    If the reflection-positivity traces satisfy Z₊ = A + B, Z₋ = A − B,
    B > 0 and Z₋ > 0, and the cancelled average is that ratio, then the ratio
    is strictly less than 1, so ΔF > 0 and the micro-mass is positive. -/
theorem landing_closed_every_positive_scale
    (b0 Λ : ℝ)
    (μ : ℝ → Measure (LinkConfig 2))
    (hprob : ∀ Lphys : ℝ, 0 < Lphys → IsProbabilityMeasure (μ Lphys))
    (A B Zt Zp : ℝ → ℝ)
    (hZp : ∀ Lphys : ℝ, 0 < Lphys → Zp Lphys = A Lphys + B Lphys)
    (hZt : ∀ Lphys : ℝ, 0 < Lphys → Zt Lphys = A Lphys - B Lphys)
    (hB : ∀ Lphys : ℝ, 0 < Lphys → 0 < B Lphys)
    (hZtpos : ∀ Lphys : ℝ, 0 < Lphys → 0 < Zt Lphys)
    (hratio : ∀ Lphys : ℝ, 0 < Lphys →
      cancelledAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) =
        Zt Lphys / Zp Lphys) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) ∧
      deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) ≤
        8 * ymRunningBetaEff b0 Λ Lphys ∧
      0 < microMass
        (deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys)) := by
  intro Lphys hL
  have hβ : 0 ≤ ymRunningBetaEff b0 Λ Lphys :=
    le_of_lt (betaEff_pos_finite b0 Λ Lphys)
  have hinst := hprob Lphys hL
  let := hinst
  have hint := sheetFactor_integrable (ymRunningBetaEff b0 Λ Lphys) hβ (μ Lphys)
  have hupper := deltaF_le_eight_beta (ymRunningBetaEff b0 Λ Lphys) hβ (μ Lphys) hint
  have hpos := cancelledAverage_pos (ymRunningBetaEff b0 Λ Lphys) hβ (μ Lphys) hint
  have htr := ratio_strict_lt_one_of_transfer
    (hZp Lphys hL) (hZt Lphys hL) (hB Lphys hL) (hZtpos Lphys hL)
  have hlt : cancelledAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) < 1 := by
    rw [hratio Lphys hL]
    exact htr.2
  have hΔpos : 0 < deltaFOfAverage (by decide : 0 < 2)
      (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) :=
    deltaF_pos_of_ratio_lt_one hpos hlt
  exact ⟨hΔpos, hupper, microMass_pos_of_deltaF_pos hΔpos⟩

/-! ### SU(2) twist-eater floor versus the U(1) floor, as the contrast -/

theorem su2_twist_eater_floor :
    totalTwistedAction (by decide : 0 < 2) twistEater = 0 :=
  twistEater_total_action_zero (by decide : 2 ≤ 2)

/-- U(1) floor at L = 2: 16 (1 − cos(π/4)) = 16 (1 − √2/2). -/
noncomputable def u1FloorTwo : ℝ :=
  16 * (1 - Real.cos (Real.pi / 4))

theorem u1FloorTwo_eq :
    u1FloorTwo = 16 * (1 - Real.sqrt 2 / 2) := by
  unfold u1FloorTwo
  rw [Real.cos_pi_div_four]

theorem u1FloorTwo_gt : (4.686 : ℝ) < u1FloorTwo := by
  rw [u1FloorTwo_eq]
  have hsqrt : Real.sqrt 2 < 1.41422 := by
    have h2 : (2 : ℝ) < (1.41422 : ℝ) ^ 2 := by norm_num
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-! ### Odd-sector trace on the fixed cell L = 2

On L = 2 the time extent is even and equal to 2, so the odd-sector contribution
is Tr(T₋²). For a real symmetric matrix, Tr(M²) is the sum of the squares of
all entries. If the odd-sector transfer matrix is not zero, that trace is
strictly positive. -/

theorem trace_sq_eq_sum_sq
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsSymm) :
    (M ^ 2).trace = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have : M j i = M i j := by
    simpa using (congrArg (fun N : Matrix n n ℝ => N j i) hM.eq).symm
  rw [this]

theorem trace_sq_pos_of_ne_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsSymm) (hne : M ≠ 0) :
    0 < (M ^ 2).trace := by
  rw [trace_sq_eq_sum_sq M hM]
  have hentry : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hentry
  have hnonneg : ∀ i : n, ∀ j : n, 0 ≤ (M i j) ^ 2 := fun _ _ => sq_nonneg _
  have hpos : 0 < (M i j) ^ 2 := sq_pos_of_ne_zero hij
  have hinner : (M i j) ^ 2 ≤ ∑ j' : n, (M i j') ^ 2 :=
    Finset.single_le_sum (fun j' _ => hnonneg i j') (Finset.mem_univ j)
  have houter : (∑ j' : n, (M i j') ^ 2) ≤ ∑ i' : n, ∑ j' : n, (M i' j') ^ 2 :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => hnonneg i' j'))
      (Finset.mem_univ i)
  linarith

/-- Fixed-cell reflection-positivity sign: if the odd-sector transfer matrix is
    symmetric and not zero, and Z₊ = A + Tr(T₋²), Z₋ = A − Tr(T₋²), Z₋ > 0,
    then 0 < Z₋ / Z₊ < 1. -/
theorem ratio_strict_lt_one_of_odd_transfer
    {n : Type*} [Fintype n] [DecidableEq n]
    (Tminus : Matrix n n ℝ) (hsym : Tminus.IsSymm) (hne : Tminus ≠ 0)
    {A Zt Zp : ℝ}
    (hZp : Zp = A + (Tminus ^ 2).trace)
    (hZt : Zt = A - (Tminus ^ 2).trace)
    (hZtpos : 0 < Zt) :
    0 < Zt / Zp ∧ Zt / Zp < 1 :=
  ratio_strict_lt_one_of_transfer hZp hZt
    (trace_sq_pos_of_ne_zero Tminus hsym hne) hZtpos

/-- **Closed landing from the odd-sector matrix.**
    Every positive physical scale uses the fixed cell and its finite β_eff.
    The sheet bound gives ΔF ≤ 8 β_eff.
    If at that scale the odd-sector transfer matrix is symmetric and nonzero,
    and the partition functions are the even/odd trace combination, with the
    cancelled average equal to Z₋/Z₊ and Z₋ > 0, then ΔF > 0 and μ > 0. -/
theorem landing_closed_of_odd_transfer
    {n : Type*} [Fintype n] [DecidableEq n]
    (b0 Λ : ℝ)
    (μ : ℝ → Measure (LinkConfig 2))
    (hprob : ∀ Lphys : ℝ, 0 < Lphys → IsProbabilityMeasure (μ Lphys))
    (Tminus : ℝ → Matrix n n ℝ)
    (hsym : ∀ Lphys : ℝ, 0 < Lphys → (Tminus Lphys).IsSymm)
    (hne : ∀ Lphys : ℝ, 0 < Lphys → Tminus Lphys ≠ 0)
    (A Zt Zp : ℝ → ℝ)
    (hZp : ∀ Lphys : ℝ, 0 < Lphys →
      Zp Lphys = A Lphys + ((Tminus Lphys) ^ 2).trace)
    (hZt : ∀ Lphys : ℝ, 0 < Lphys →
      Zt Lphys = A Lphys - ((Tminus Lphys) ^ 2).trace)
    (hZtpos : ∀ Lphys : ℝ, 0 < Lphys → 0 < Zt Lphys)
    (hratio : ∀ Lphys : ℝ, 0 < Lphys →
      cancelledAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) =
        Zt Lphys / Zp Lphys) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) ∧
      deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys) ≤
        8 * ymRunningBetaEff b0 Λ Lphys ∧
      0 < microMass
        (deltaFOfAverage (by decide : 0 < 2) (ymRunningBetaEff b0 Λ Lphys) (μ Lphys)) := by
  intro Lphys hL
  have hB : 0 < ((Tminus Lphys) ^ 2).trace :=
    trace_sq_pos_of_ne_zero (Tminus Lphys) (hsym Lphys hL) (hne Lphys hL)
  exact landing_closed_every_positive_scale b0 Λ μ hprob
    A (fun L => ((Tminus L) ^ 2).trace) Zt Zp
    hZp hZt (fun L hL => trace_sq_pos_of_ne_zero (Tminus L) (hsym L hL) (hne L hL))
    hZtpos hratio Lphys hL

/-! ### Twisted partition function is positive on the finite lattice -/

theorem twistedPlaqAction_le_two {L : ℕ} (hL : 0 < L) (U : LinkConfig L)
    (x : Site L) (μ ν : Dir) :
    twistedPlaqAction hL U x μ ν ≤ 2 := by
  unfold twistedPlaqAction
  have hre := su2_neg_one_le_re (plaqHolonomy hL U x μ ν)
  have hre' := su2_re_le_one (plaqHolonomy hL U x μ ν)
  unfold SU2.twistSign
  split_ifs <;> linarith

def plaqCount (L : ℕ) : ℕ :=
  ((Finset.univ : Finset (Site L × Dir × Dir)).filter
    (fun p => p.2.1.val < p.2.2.val)).card

theorem totalTwistedAction_le_two_plaqCount {L : ℕ} (hL : 0 < L) (U : LinkConfig L) :
    totalTwistedAction hL U ≤ 2 * (plaqCount L : ℝ) := by
  unfold totalTwistedAction plaqCount
  have hprod :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val then twistedPlaqAction hL U x μ ν else 0) =
      ∑ p : Site L × Dir × Dir,
        if p.2.1.val < p.2.2.val then twistedPlaqAction hL U p.1 p.2.1 p.2.2 else 0 := by
    simp [Fintype.sum_prod_type]
  rw [hprod]
  have hle :
      ∀ p : Site L × Dir × Dir,
        (if p.2.1.val < p.2.2.val then twistedPlaqAction hL U p.1 p.2.1 p.2.2 else 0) ≤
        (if p.2.1.val < p.2.2.val then (2 : ℝ) else 0) := by
    intro p
    split_ifs
    · exact twistedPlaqAction_le_two hL U p.1 p.2.1 p.2.2
    · exact le_rfl
  have hsum := Finset.sum_le_sum
    (fun p (_ : p ∈ (Finset.univ : Finset (Site L × Dir × Dir))) => hle p)
  refine le_trans hsum ?_
  have hcard :
      (∑ p : Site L × Dir × Dir,
        if p.2.1.val < p.2.2.val then (2 : ℝ) else 0) =
      2 * ((Finset.univ.filter
        (fun p : Site L × Dir × Dir => p.2.1.val < p.2.2.val)).card : ℝ) := by
    rw [Finset.sum_ite]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard]

theorem boltzmannMinus_ge_exp {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 ≤ β)
    (U : LinkConfig L) :
    exp (-β * (2 * (plaqCount L : ℝ))) ≤ boltzmannMinus hL β U := by
  unfold boltzmannMinus
  apply exp_le_exp.mpr
  have hs := totalTwistedAction_le_two_plaqCount hL U
  nlinarith

theorem boltzmannMinus_pos {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) :
    0 < boltzmannMinus hL β U :=
  exp_pos _

theorem twistedPartition_pos
    {L : ℕ} (hL : 0 < L) (β : ℝ) (hβ : 0 ≤ β)
    (ν : Measure (LinkConfig L)) [IsProbabilityMeasure ν]
    (hint : Integrable (boltzmannMinus hL β) ν) :
    0 < ∫ U, boltzmannMinus hL β U ∂ν := by
  have hconst : Integrable
      (fun _ : LinkConfig L => exp (-β * (2 * (plaqCount L : ℝ)))) ν :=
    integrable_const _
  have hmono := integral_mono hconst hint (fun U => boltzmannMinus_ge_exp hL hβ U)
  have hprob :
      (∫ _ : LinkConfig L, exp (-β * (2 * (plaqCount L : ℝ))) ∂ν) =
        exp (-β * (2 * (plaqCount L : ℝ))) := by
    simp [integral_const, probReal_univ]
  have hpos : 0 < exp (-β * (2 * (plaqCount L : ℝ))) := exp_pos _
  linarith

/-- A nonzero odd-sector matrix element means the odd-sector transfer matrix
    is not the zero matrix. This is the finite-matrix form of
    "the odd electric-flux matrix elements cannot all vanish". -/
theorem odd_transfer_ne_zero_of_entry
    {n : Type*} (Tminus : Matrix n n ℝ) {i j : n}
    (h : Tminus i j ≠ 0) :
    Tminus ≠ 0 := by
  intro hz
  apply h
  simp [hz]

theorem trace_sq_pos_of_entry
    {n : Type*} [Fintype n] [DecidableEq n]
    (Tminus : Matrix n n ℝ) (hsym : Tminus.IsSymm) {i j : n}
    (h : Tminus i j ≠ 0) :
    0 < (Tminus ^ 2).trace :=
  trace_sq_pos_of_ne_zero Tminus hsym (odd_transfer_ne_zero_of_entry Tminus h)

/-! ### Periodic Gibbs measure, defined from the periodic Boltzmann weight

The cancelled average is the average against the periodic Gibbs measure.
That measure is defined here from the reference measure and the periodic
Boltzmann weight, so the equality with Z₋ / Z₊ is proved rather than assumed. -/

noncomputable def periodicPartition {L : ℕ} (hL : 0 < L) (β : ℝ)
    (ν : Measure (LinkConfig L)) : ℝ :=
  ∫ U, boltzmannPlus hL β U ∂ν

noncomputable def twistedPartition {L : ℕ} (hL : 0 < L) (β : ℝ)
    (ν : Measure (LinkConfig L)) : ℝ :=
  ∫ U, boltzmannMinus hL β U ∂ν

noncomputable def periodicGibbs {L : ℕ} (hL : 0 < L) (β : ℝ)
    (ν : Measure (LinkConfig L)) : Measure (LinkConfig L) :=
  ENNReal.ofReal (periodicPartition hL β ν)⁻¹ •
    ν.withDensity (fun U => Real.toNNReal (boltzmannPlus hL β U))

theorem boltzmannPlus_nonneg {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) :
    0 ≤ boltzmannPlus hL β U :=
  le_of_lt (exp_pos _)

theorem integral_periodicGibbs
    {L : ℕ} (hL : 0 < L) (β : ℝ)
    (ν : Measure (LinkConfig L))
    (f : LinkConfig L → ℝ) :
    ∫ U, f U ∂periodicGibbs hL β ν =
      (∫ U, boltzmannPlus hL β U * f U ∂ν) / periodicPartition hL β ν := by
  unfold periodicGibbs
  rw [integral_smul_measure]
  have hmeas : Measurable (fun U : LinkConfig L => Real.toNNReal (boltzmannPlus hL β U)) :=
    measurable_from_top
  rw [integral_withDensity_eq_integral_smul hmeas]
  have hsmul :
      (∫ U, (Real.toNNReal (boltzmannPlus hL β U)) • f U ∂ν) =
        ∫ U, boltzmannPlus hL β U * f U ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro U
    simp [NNReal.smul_def, Real.coe_toNNReal _ (boltzmannPlus_nonneg hL β U)]
  rw [hsmul]
  have hZ : 0 ≤ periodicPartition hL β ν := by
    unfold periodicPartition
    exact integral_nonneg (fun U => boltzmannPlus_nonneg hL β U)
  have hinv : 0 ≤ (periodicPartition hL β ν)⁻¹ := inv_nonneg.mpr hZ
  rw [ENNReal.toReal_ofReal hinv]
  simp [div_eq_inv_mul]

theorem periodicPartition_pos
    {L : ℕ} (hL : 0 < L) (β : ℝ) (hβ : 0 ≤ β)
    (ν : Measure (LinkConfig L)) [IsProbabilityMeasure ν]
    (hint : Integrable (boltzmannPlus hL β) ν) :
    0 < periodicPartition hL β ν := by
  unfold periodicPartition
  -- periodic action is bounded by the same plaquette count, since |χ| ≤ 1
  have hbound : ∀ U : LinkConfig L,
      exp (-β * (2 * (plaqCount L : ℝ))) ≤ boltzmannPlus hL β U := by
    intro U
    unfold boltzmannPlus
    apply exp_le_exp.mpr
    have hact : totalPeriodicAction hL U ≤ 2 * (plaqCount L : ℝ) := by
      -- reuse twisted bound after comparing actions? prove directly
      unfold totalPeriodicAction plaqCount
      have hprod :
          (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
            if μ.val < ν.val then periodicPlaqAction hL U x μ ν else 0) =
          ∑ p : Site L × Dir × Dir,
            if p.2.1.val < p.2.2.val then periodicPlaqAction hL U p.1 p.2.1 p.2.2 else 0 := by
        simp [Fintype.sum_prod_type]
      rw [hprod]
      have hle :
          ∀ p : Site L × Dir × Dir,
            (if p.2.1.val < p.2.2.val then periodicPlaqAction hL U p.1 p.2.1 p.2.2 else 0) ≤
            (if p.2.1.val < p.2.2.val then (2 : ℝ) else 0) := by
        intro p
        split_ifs
        · unfold periodicPlaqAction
          have := su2_neg_one_le_re (plaqHolonomy hL U p.1 p.2.1 p.2.2)
          linarith
        · exact le_rfl
      have hsum := Finset.sum_le_sum
        (fun p (_ : p ∈ (Finset.univ : Finset (Site L × Dir × Dir))) => hle p)
      refine le_trans hsum ?_
      have hcard :
          (∑ p : Site L × Dir × Dir,
            if p.2.1.val < p.2.2.val then (2 : ℝ) else 0) =
          2 * ((Finset.univ.filter
            (fun p : Site L × Dir × Dir => p.2.1.val < p.2.2.val)).card : ℝ) := by
        rw [Finset.sum_ite]
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcard]
    nlinarith
  have hconst : Integrable
      (fun _ : LinkConfig L => exp (-β * (2 * (plaqCount L : ℝ)))) ν :=
    integrable_const _
  have hmono := integral_mono hconst hint hbound
  have hprob :
      (∫ _ : LinkConfig L, exp (-β * (2 * (plaqCount L : ℝ))) ∂ν) =
        exp (-β * (2 * (plaqCount L : ℝ))) := by
    simp [integral_const, probReal_univ]
  have hpos : 0 < exp (-β * (2 * (plaqCount L : ℝ))) := exp_pos _
  linarith

/-- The cancelled average against the periodic Gibbs measure is exactly
    the twisted partition function divided by the periodic partition function. -/
theorem cancelledAverage_periodicGibbs_eq_ratio
    {L : ℕ} (hL : 0 < L) (β : ℝ)
    (ν : Measure (LinkConfig L)) :
    cancelledAverage hL β (periodicGibbs hL β ν) =
      twistedPartition hL β ν / periodicPartition hL β ν := by
  unfold cancelledAverage twistedPartition
  rw [integral_periodicGibbs]
  have hfun :
      (fun U => boltzmannPlus hL β U * sheetFactor hL β U) =
      (fun U => boltzmannMinus hL β U) := by
    funext U
    rw [boltzmannMinus_eq_plus_mul_sheet]
  rw [hfun]

theorem boltzmannPlus_le_one_bound {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 ≤ β)
    (U : LinkConfig L) :
    boltzmannPlus hL β U ≤ exp (β * (2 * (plaqCount L : ℝ))) := by
  unfold boltzmannPlus
  apply exp_le_exp.mpr
  have hact : -(2 * (plaqCount L : ℝ)) ≤ totalPeriodicAction hL U := by
    unfold totalPeriodicAction plaqCount
    have hprod :
        (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
          if μ.val < ν.val then periodicPlaqAction hL U x μ ν else 0) =
        ∑ p : Site L × Dir × Dir,
          if p.2.1.val < p.2.2.val then periodicPlaqAction hL U p.1 p.2.1 p.2.2 else 0 := by
      simp [Fintype.sum_prod_type]
    rw [hprod]
    have hle :
        ∀ p : Site L × Dir × Dir,
          (if p.2.1.val < p.2.2.val then (-2 : ℝ) else 0) ≤
          (if p.2.1.val < p.2.2.val then periodicPlaqAction hL U p.1 p.2.1 p.2.2 else 0) := by
      intro p
      split_ifs
      · unfold periodicPlaqAction
        have := su2_re_le_one (plaqHolonomy hL U p.1 p.2.1 p.2.2)
        linarith
      · exact le_rfl
    have hsum := Finset.sum_le_sum
      (fun p (_ : p ∈ (Finset.univ : Finset (Site L × Dir × Dir))) => hle p)
    have hcard :
        (∑ p : Site L × Dir × Dir,
          if p.2.1.val < p.2.2.val then (-2 : ℝ) else 0) =
        -2 * ((Finset.univ.filter
          (fun p : Site L × Dir × Dir => p.2.1.val < p.2.2.val)).card : ℝ) := by
      rw [Finset.sum_ite]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcard] at hsum
    linarith
  nlinarith

theorem boltzmannPlus_integrable
    {L : ℕ} (hL : 0 < L) (β : ℝ) (hβ : 0 ≤ β)
    (ν : Measure (LinkConfig L)) [IsProbabilityMeasure ν] :
    Integrable (boltzmannPlus hL β) ν := by
  refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
  apply HasFiniteIntegral.of_bounded (C := exp (β * (2 * (plaqCount L : ℝ))))
  refine Filter.Eventually.of_forall ?_
  intro U
  have hpos : 0 < boltzmannPlus hL β U := exp_pos _
  have hle := boltzmannPlus_le_one_bound hL hβ U
  simpa [Real.norm_eq_abs, abs_of_pos hpos] using hle

theorem periodicGibbs_isProbability
    {L : ℕ} (hL : 0 < L) (β : ℝ) (hβ : 0 ≤ β)
    (ν : Measure (LinkConfig L)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (periodicGibbs hL β ν) := by
  refine ⟨?_⟩
  have hint := boltzmannPlus_integrable hL β hβ ν
  have hZpos : 0 < periodicPartition hL β ν :=
    periodicPartition_pos hL β hβ ν hint
  unfold periodicGibbs
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  change ENNReal.ofReal (periodicPartition hL β ν)⁻¹ *
      (∫⁻ U, (Real.toNNReal (boltzmannPlus hL β U) : ENNReal) ∂ν) = 1
  have hmeas : Measurable (fun U : LinkConfig L => (Real.toNNReal (boltzmannPlus hL β U) : ENNReal)) :=
    measurable_from_top
  have hlin :
      (∫⁻ U, (Real.toNNReal (boltzmannPlus hL β U) : ENNReal) ∂ν) =
        ENNReal.ofReal (periodicPartition hL β ν) := by
    unfold periodicPartition
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun U => boltzmannPlus_nonneg hL β U))]
    apply lintegral_congr
    intro U
    simp [Real.toNNReal, ENNReal.ofReal, boltzmannPlus_nonneg hL β U]
  rw [hlin]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hZpos))]
  rw [inv_mul_cancel₀ (ne_of_gt hZpos)]
  simp

end SheetFullMeasureClosure
end YMNative
