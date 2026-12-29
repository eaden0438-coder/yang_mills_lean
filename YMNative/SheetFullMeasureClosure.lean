import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import YMNative.MicroMassClosure
import YMNative.U1TwistLowerBound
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

noncomputable def sheetFactor {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) : ℝ :=
  exp (-2 * β * sheetCharacterSum hL U)

theorem sheetFactor_ge_exp_neg_eight {β : ℝ} (hβ : 0 ≤ β) (U : LinkConfig 2) :
    exp (-8 * β) ≤ sheetFactor (by decide : 0 < 2) β U := by
  unfold sheetFactor
  apply exp_le_exp.mpr
  have hs := sheetCharacterSum_le_four U
  nlinarith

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

theorem microMass_pos_of_deltaF_pos {ΔF : ℝ} (h : 0 < ΔF) :
    0 < microMass ΔF :=
  microMass_pos_of_abs_pos (by simpa [abs_of_pos h] using h)

/-- Every positive physical scale has finite positive β_eff, given by the
    running-coupling formula already used in the construction. -/
theorem betaEff_pos_finite {b0 Λ Lphys : ℝ}
    (hb0 : 0 < b0) (hΛ : 0 < Λ) (hL : 0 < Lphys) :
    0 < ymRunningBetaEff b0 Λ Lphys :=
  ymRunningBetaEff_pos hb0 hΛ hL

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

theorem su2_twist_eater_floor :
    totalTwistedAction (by decide : 0 < 2) twistEater = 0 :=
  twistEater_total_action_zero (by decide : 2 ≤ 2)

/-- Proved U(1) twisted action lower bound on L = 2 for EVERY U(1) gauge configuration. -/
theorem u1_twisted_action_floor_two (U : U1TwistLowerBound.U1LinkConfig 2) :
    16 * (1 - Real.cos (Real.pi / 4)) ≤
      U1TwistLowerBound.totalTwistedActionU1 (by decide : 0 < 2) U :=
  U1TwistLowerBound.u1_totalTwistedAction_two_ge U

/-- Proved U(1) strict lower bound > 4.686 on L = 2 for EVERY U(1) gauge configuration. -/
theorem u1_twisted_action_gt_two (U : U1TwistLowerBound.U1LinkConfig 2) :
    (4.686 : ℝ) < U1TwistLowerBound.totalTwistedActionU1 (by decide : 0 < 2) U :=
  U1TwistLowerBound.u1_totalTwistedAction_two_gt U

/-! ### Odd-sector trace on the fixed cell L = 2

On L = 2 the time extent is even and equal to 2, so the odd-sector contribution
is Tr(T₋²). For a real symmetric matrix, Tr(M²) is the sum of the squares of
all entries. If the odd-sector transfer matrix is not zero, that trace is
strictly positive. -/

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

theorem boltzmannPlus_nonneg {L : ℕ} (hL : 0 < L) (β : ℝ) (U : LinkConfig L) :
    0 ≤ boltzmannPlus hL β U :=
  le_of_lt (exp_pos _)

end SheetFullMeasureClosure
end YMNative
