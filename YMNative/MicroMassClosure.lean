import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMNative.TwistEaterLowerBound

namespace YMNative
namespace MicroMassClosure

open Real
open TwistEaterLowerBound

/-- Twist free-energy difference ΔF_twist := -log(Z_twist / Z_per), taken as a real
    when finite. -/
abbrev TwistFreeEnergy := ℝ

/-- Micro-mass from the exact identity
    μ = -log|R_4D| = -log(tanh(|ΔF_twist|/2)). -/
noncomputable def microMass (ΔF : TwistFreeEnergy) : ℝ :=
  -log (tanh (|ΔF| / 2))

/-- ΔF recovered from a positive ratio r = Z_twist / Z_per as -log r. -/
noncomputable def deltaFOfRatio (r : ℝ) : ℝ :=
  -log r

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

/-- **Finite β_eff at every positive physical scale.**
    Purpose: every positive scale sits at a finite β where Lemma B applies. -/
structure FiniteBetaEff (β_eff : ℝ → ℝ) : Prop where
  ge_one : ∀ Lphys : ℝ, 0 < Lphys → 1 ≤ β_eff Lphys

end MicroMassClosure
end YMNative
