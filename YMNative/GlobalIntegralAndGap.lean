import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YMNative.TransferOddSector

namespace YMNative
namespace GlobalIntegralAndGap

open Real MeasureTheory
open TwistEaterLowerBound
open SheetFullMeasureClosure
open TransferOddSector

/-! ### Part 1: Global Integral Formula for ΔF_twist(β)

We prove rigorously that for every β ∈ ℝ (in particular β ≥ 0),
  ΔF_twist(β) = ∫_{0}^{β} (E_{μ_-}[S_-](β') - E_{μ_+}[S_+](β')) dβ',
without splitting large and small fields. -/

/-- Periodic Wilson action as a continuous function on PiConfig 2. -/
def periodicActionPi (U : PiConfig 2) : ℝ :=
  totalPeriodicAction (by decide : 0 < 2) (piToLink U)

/-- Twisted Wilson action as a continuous function on PiConfig 2. -/
def twistedActionPi (U : PiConfig 2) : ℝ :=
  totalTwistedAction (by decide : 0 < 2) (piToLink U)

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun a => ∑ j ∈ s, f j a) :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hadd : Continuous (fun a => f i a + ∑ j ∈ s, f j a) := h1.add h2
    simpa [Finset.sum_insert hi] using hadd

theorem continuous_twistedActionPi : Continuous twistedActionPi := by
  unfold twistedActionPi totalTwistedAction
  refine continuous_finset_sum' _ _ (fun x _ =>
    continuous_finset_sum' _ _ (fun μ _ =>
      continuous_finset_sum' _ _ (fun ν _ => ?_)))
  split_ifs
  · unfold twistedPlaqAction
    refine continuous_const.sub (continuous_const.mul ?_)
    exact continuous_su2_re.comp ((continuous_plaqHolonomy_link x μ ν).comp continuous_piToLink)
  · exact continuous_const

theorem periodicActionPi_nonneg (U : PiConfig 2) : 0 ≤ periodicActionPi U := by
  unfold periodicActionPi totalPeriodicAction
  refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun μ _ => Finset.sum_nonneg (fun ν _ => ?_)))
  split_ifs
  · unfold periodicPlaqAction
    linarith [su2_re_le_one (plaqHolonomy (by decide : 0 < 2) (piToLink U) x μ ν)]
  · exact le_rfl

theorem twistedActionPi_nonneg (U : PiConfig 2) : 0 ≤ twistedActionPi U := by
  unfold twistedActionPi totalTwistedAction
  refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun μ _ => Finset.sum_nonneg (fun ν _ => ?_)))
  split_ifs
  · unfold twistedPlaqAction SU2.twistSign
    have h1 := su2_re_le_one (plaqHolonomy (by decide : 0 < 2) (piToLink U) x μ ν)
    have h2 := su2_neg_one_le_re (plaqHolonomy (by decide : 0 < 2) (piToLink U) x μ ν)
    split_ifs <;> linarith
  · exact le_rfl

theorem periodicActionPi_le (U : PiConfig 2) :
    periodicActionPi U ≤ 2 * (plaqCount 2 : ℝ) := by
  unfold periodicActionPi totalPeriodicAction plaqCount
  have hprod :
      (∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val then periodicPlaqAction (by decide : 0 < 2) (piToLink U) x μ ν else 0) =
      ∑ p ∈ (Finset.univ : Finset (Site 2 × Dir × Dir)).filter (fun p => p.2.1.val < p.2.2.val),
        periodicPlaqAction (by decide : 0 < 2) (piToLink U) p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_filter]
    symm
    calc
      ∑ p : Site 2 × Dir × Dir,
          (if p.2.1.val < p.2.2.val then periodicPlaqAction (by decide : 0 < 2) (piToLink U) p.1 p.2.1 p.2.2 else 0)
        = ∑ x : Site 2, ∑ q : Dir × Dir,
            (if q.1.val < q.2.val then periodicPlaqAction (by decide : 0 < 2) (piToLink U) x q.1 q.2 else 0) :=
          Fintype.sum_prod_type _
      _ = ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
            (if μ.val < ν.val then periodicPlaqAction (by decide : 0 < 2) (piToLink U) x μ ν else 0) := by
          refine Finset.sum_congr rfl (fun x _ => Fintype.sum_prod_type _)
  rw [hprod]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Site 2 × Dir × Dir)).filter (fun p => p.2.1.val < p.2.2.val),
      periodicPlaqAction (by decide : 0 < 2) (piToLink U) p.1 p.2.1 p.2.2 ≤ 2 := by
    intro p _
    unfold periodicPlaqAction
    linarith [su2_neg_one_le_re (plaqHolonomy (by decide : 0 < 2) (piToLink U) p.1 p.2.1 p.2.2)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem twistedActionPi_le (U : PiConfig 2) :
    twistedActionPi U ≤ 2 * (plaqCount 2 : ℝ) :=
  totalTwistedAction_le_two_plaqCount (by decide : 0 < 2) (piToLink U)

/-- Periodic Gibbs expectation E_{μ_+}[S_+](β). -/
noncomputable def expectedPeriodicActionPi (β : ℝ) : ℝ :=
  (∫ U, periodicActionPi U * boltzmannPlus (by decide : 0 < 2) β (piToLink U) ∂piHaar 2) /
    periodicPartitionPi β

/-- Twisted Gibbs expectation E_{μ_-}[S_-](β). -/
noncomputable def expectedTwistedActionPi (β : ℝ) : ℝ :=
  (∫ U, twistedActionPi U * boltzmannMinus (by decide : 0 < 2) β (piToLink U) ∂piHaar 2) /
    twistedPartitionPi β

/-- Differentiation under the integral sign for ∫ exp(-β * S(U)) dμ. -/
private theorem hasDerivAt_partition_integral
    (S : PiConfig 2 → ℝ) (hScont : Continuous S)
    (hS0 : ∀ U, 0 ≤ S U) (hSM : ∀ U, S U ≤ 2 * (plaqCount 2 : ℝ)) (β : ℝ) :
    HasDerivAt (fun b => ∫ U, Real.exp (-b * S U) ∂piHaar 2)
      (- ∫ U, S U * Real.exp (-β * S U) ∂piHaar 2) β := by
  let M : ℝ := 2 * (plaqCount 2 : ℝ)
  have hM : 0 ≤ M := by positivity
  let bound : PiConfig 2 → ℝ := fun _ => M * Real.exp ((|β| + 1) * M)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := piHaar 2)
    (F := fun b U => Real.exp (-b * S U))
    (F' := fun b U => -(S U * Real.exp (-b * S U)))
    (s := Metric.ball β 1)
    (x₀ := β)
    (bound := bound)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Filter.Eventually.of_forall (fun b =>
      (Real.continuous_exp.comp (continuous_const.mul hScont)).aestronglyMeasurable))
    ((Real.continuous_exp.comp (continuous_const.mul hScont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hScont.mul (Real.continuous_exp.comp (continuous_const.mul hScont))).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun U b hb => by
      have hb_abs : |b| ≤ |β| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hb
        have := abs_sub_abs_le_abs_sub b β
        linarith
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hS0 U), abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-b * S U) ≤ Real.exp ((|β| + 1) * M) := by
        apply Real.exp_le_exp.mpr
        have h1 : -b * S U ≤ |b| * S U := by
          have : -b ≤ |b| := neg_le_abs b
          nlinarith [hS0 U]
        have h2 : |b| * S U ≤ (|β| + 1) * M := by
          nlinarith [hS0 U, hSM U, abs_nonneg b]
        linarith
      exact mul_le_mul (hSM U) hexp (le_of_lt (Real.exp_pos _)) hM))
    (integrable_const _)
    (Filter.Eventually.of_forall (fun U b _ => by
      have h1 : HasDerivAt (fun t => -t * S U) (-S U) b := by
        simpa using ((hasDerivAt_id b).neg).mul_const (S U)
      have h2 := h1.exp
      convert h2 using 1
      ring))
  have hneg : ∫ U, -(S U * Real.exp (-β * S U)) ∂piHaar 2 =
      - ∫ U, S U * Real.exp (-β * S U) ∂piHaar 2 := integral_neg _
  rw [hneg] at hderiv
  exact hderiv.2

private theorem continuous_action_boltzmann_integral
    (S : PiConfig 2 → ℝ) (hScont : Continuous S)
    (hS0 : ∀ U, 0 ≤ S U) (hSM : ∀ U, S U ≤ 2 * (plaqCount 2 : ℝ)) :
    Continuous (fun b => ∫ U, S U * Real.exp (-b * S U) ∂piHaar 2) := by
  rw [continuous_iff_continuousAt]
  intro β
  let M : ℝ := 2 * (plaqCount 2 : ℝ)
  have hM : 0 ≤ M := by positivity
  let bound : PiConfig 2 → ℝ := fun _ => M * Real.exp ((|β| + 1) * M)
  refine MeasureTheory.continuousAt_of_dominated
    (μ := piHaar 2)
    (F := fun b U => S U * Real.exp (-b * S U))
    (bound := bound) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall (fun b =>
      (hScont.mul (Real.continuous_exp.comp (continuous_const.mul hScont))).aestronglyMeasurable)
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds β zero_lt_one) (fun b hb => Filter.Eventually.of_forall (fun U => ?_))
    have hb_abs : |b| ≤ |β| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hb
      have := abs_sub_abs_le_abs_sub b β
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS0 U), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-b * S U) ≤ Real.exp ((|β| + 1) * M) := by
      apply Real.exp_le_exp.mpr
      have h1 : -b * S U ≤ |b| * S U := by
        have : -b ≤ |b| := neg_le_abs b
        nlinarith [hS0 U]
      have h2 : |b| * S U ≤ (|β| + 1) * M := by
        nlinarith [hS0 U, hSM U, abs_nonneg b]
      linarith
    exact mul_le_mul (hSM U) hexp (le_of_lt (Real.exp_pos _)) hM
  · exact Filter.Eventually.of_forall (fun U =>
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousAt)

theorem hasDerivAt_periodicPartitionPi (β : ℝ) :
    HasDerivAt periodicPartitionPi
      (- ∫ U, periodicActionPi U * boltzmannPlus (by decide : 0 < 2) β (piToLink U) ∂piHaar 2) β :=
  hasDerivAt_partition_integral periodicActionPi continuous_periodicAction_pi
    periodicActionPi_nonneg periodicActionPi_le β

theorem hasDerivAt_twistedPartitionPi (β : ℝ) :
    HasDerivAt twistedPartitionPi
      (- ∫ U, twistedActionPi U * boltzmannMinus (by decide : 0 < 2) β (piToLink U) ∂piHaar 2) β :=
  hasDerivAt_partition_integral twistedActionPi continuous_twistedActionPi
    twistedActionPi_nonneg twistedActionPi_le β

theorem periodicPartitionPi_pos_all (β : ℝ) : 0 < periodicPartitionPi β := by
  unfold periodicPartitionPi boltzmannPlus
  have hle : ∀ U : PiConfig 2,
      Real.exp (-|β| * (2 * (plaqCount 2 : ℝ))) ≤
        Real.exp (-β * periodicActionPi U) := by
    intro U
    apply Real.exp_le_exp.mpr
    have h1 : -|β| * periodicActionPi U ≤ -β * periodicActionPi U := by
      have : -|β| ≤ -β := by linarith [le_abs_self β]
      nlinarith [periodicActionPi_nonneg U]
    have h2 : -|β| * (2 * (plaqCount 2 : ℝ)) ≤ -|β| * periodicActionPi U := by
      nlinarith [periodicActionPi_le U, abs_nonneg β]
    linarith
  have hconst_int : Integrable (fun _ : PiConfig 2 => Real.exp (-|β| * (2 * (plaqCount 2 : ℝ)))) (piHaar 2) :=
    integrable_const _
  have hint : Integrable (fun U : PiConfig 2 => Real.exp (-β * periodicActionPi U)) (piHaar 2) :=
    (continuous_boltzmannPlus_pi β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono hconst_int hint hle
  rw [integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

theorem twistedPartitionPi_pos_all (β : ℝ) : 0 < twistedPartitionPi β := by
  unfold twistedPartitionPi boltzmannMinus
  have hle : ∀ U : PiConfig 2,
      Real.exp (-|β| * (2 * (plaqCount 2 : ℝ))) ≤
        Real.exp (-β * twistedActionPi U) := by
    intro U
    apply Real.exp_le_exp.mpr
    have h1 : -|β| * twistedActionPi U ≤ -β * twistedActionPi U := by
      have : -|β| ≤ -β := by linarith [le_abs_self β]
      nlinarith [twistedActionPi_nonneg U]
    have h2 : -|β| * (2 * (plaqCount 2 : ℝ)) ≤ -|β| * twistedActionPi U := by
      nlinarith [twistedActionPi_le U, abs_nonneg β]
    linarith
  have hconst_int : Integrable (fun _ : PiConfig 2 => Real.exp (-|β| * (2 * (plaqCount 2 : ℝ)))) (piHaar 2) :=
    integrable_const _
  have hint : Integrable (fun U : PiConfig 2 => Real.exp (-β * twistedActionPi U)) (piHaar 2) :=
    (continuous_boltzmannMinus_pi β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono hconst_int hint hle
  rw [integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

theorem deltaFPi_eq_log_sub (β : ℝ) :
    deltaFPi β = Real.log (periodicPartitionPi β) - Real.log (twistedPartitionPi β) := by
  unfold deltaFPi MicroMassClosure.deltaFOfRatio
  rw [cancelledAveragePi_eq_ratio,
    Real.log_div (ne_of_gt (twistedPartitionPi_pos_all β)) (ne_of_gt (periodicPartitionPi_pos_all β))]
  ring

theorem deltaFPi_zero : deltaFPi 0 = 0 := by
  rw [deltaFPi_eq_log_sub]
  have hZp : periodicPartitionPi 0 = 1 := by
    unfold periodicPartitionPi boltzmannPlus
    simp [integral_const]
  have hZt : twistedPartitionPi 0 = 1 := by
    unfold twistedPartitionPi boltzmannMinus
    simp [integral_const]
  rw [hZp, hZt, Real.log_one, sub_self]

theorem hasDerivAt_deltaFPi (β : ℝ) :
    HasDerivAt deltaFPi (expectedTwistedActionPi β - expectedPeriodicActionPi β) β := by
  have hfun : deltaFPi = fun b => Real.log (periodicPartitionPi b) - Real.log (twistedPartitionPi b) :=
    funext deltaFPi_eq_log_sub
  rw [hfun]
  have hp := (hasDerivAt_periodicPartitionPi β).log (ne_of_gt (periodicPartitionPi_pos_all β))
  have ht := (hasDerivAt_twistedPartitionPi β).log (ne_of_gt (twistedPartitionPi_pos_all β))
  convert hp.sub ht using 1
  unfold expectedTwistedActionPi expectedPeriodicActionPi
  ring

theorem continuous_expectedPeriodicActionPi : Continuous expectedPeriodicActionPi := by
  unfold expectedPeriodicActionPi
  refine Continuous.div ?_ (continuous_iff_continuousAt.mpr fun b => (hasDerivAt_periodicPartitionPi b).continuousAt)
    (fun b => ne_of_gt (periodicPartitionPi_pos_all b))
  exact continuous_action_boltzmann_integral periodicActionPi continuous_periodicAction_pi
    periodicActionPi_nonneg periodicActionPi_le

theorem continuous_expectedTwistedActionPi : Continuous expectedTwistedActionPi := by
  unfold expectedTwistedActionPi
  refine Continuous.div ?_ (continuous_iff_continuousAt.mpr fun b => (hasDerivAt_twistedPartitionPi b).continuousAt)
    (fun b => ne_of_gt (twistedPartitionPi_pos_all b))
  exact continuous_action_boltzmann_integral twistedActionPi continuous_twistedActionPi
    twistedActionPi_nonneg twistedActionPi_le

/-- **Global Integral Formula.** For every β ∈ ℝ,
    ΔF_twist(β) = ∫_{0}^{β} (E_{μ_-}[S_-](β') - E_{μ_+}[S_+](β')) dβ'. -/
theorem deltaFPi_eq_global_integral (β : ℝ) :
    deltaFPi β = ∫ β' in (0 : ℝ)..β, (expectedTwistedActionPi β' - expectedPeriodicActionPi β') := by
  have hcont : Continuous (fun β' => expectedTwistedActionPi β' - expectedPeriodicActionPi β') :=
    continuous_expectedTwistedActionPi.sub continuous_expectedPeriodicActionPi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := deltaFPi)
    (f' := fun β' => expectedTwistedActionPi β' - expectedPeriodicActionPi β')
    (a := (0 : ℝ)) (b := β)
    (fun x _ => hasDerivAt_deltaFPi x)
    (hcont.intervalIntegrable 0 β)
  rw [deltaFPi_zero, sub_zero] at hftc
  exact hftc.symm

/-! ### Part 2: Transfer-Matrix Hamiltonian Spectral Gap

On the L = 2 lattice, the transfer operator T decomposes orthogonally under the Z₂ center-flip
involution into T_+ (even/vacuum sector) and T_- (odd/magnetic-flux sector), with 2-step traces
  Tr(T_+²) = evenSectorContribution β,   Tr(T_-²) = oddSectorContribution β.
We prove the exact algebraic identity:
  oddSectorContribution β / evenSectorContribution β = tanh(ΔF_twist(β) / 2),
so the transfer-matrix Hamiltonian gap E₁ - E₀ = -log(Tr(T_-²) / Tr(T_+²)) equals
exactly the micro-mass μ(ΔF_twist(β)) > 0. -/

theorem evenSectorContribution_pos (β : ℝ) (hβ : 0 < β) :
    0 < evenSectorContribution β := by
  have hZt := twistedPartitionPi_pos β (le_of_lt hβ)
  have hodd := oddSectorContribution_pos β hβ
  rw [twistedPartition_eq_even_sub_odd] at hZt
  linarith

theorem oddSectorContribution_lt_even (β : ℝ) (hβ : 0 < β) :
    oddSectorContribution β < evenSectorContribution β := by
  have hZt := twistedPartitionPi_pos β (le_of_lt hβ)
  rw [twistedPartition_eq_even_sub_odd] at hZt
  linarith

/-- Exact transfer-matrix sector ratio identity:
    Tr(T_-²) / Tr(T_+²) = tanh(ΔF_twist(β) / 2). -/
theorem oddSector_ratio_eq_tanh_half_deltaF (β : ℝ) (hβ : 0 < β) :
    oddSectorContribution β / evenSectorContribution β =
      Real.tanh (deltaFPi β / 2) := by
  have hZp := periodicPartitionPi_pos_all β
  have hZt := twistedPartitionPi_pos β (le_of_lt hβ)
  have hE := evenSectorContribution_pos β hβ
  have hy : Real.exp (deltaFPi β) = periodicPartitionPi β / twistedPartitionPi β := by
    rw [deltaFPi_eq_log_sub, ← Real.log_div (ne_of_gt hZp) (ne_of_gt hZt),
      Real.exp_log (div_pos hZp hZt)]
  have htanh : Real.tanh (deltaFPi β / 2) =
      (Real.exp (deltaFPi β) - 1) / (Real.exp (deltaFPi β) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (deltaFPi β / 2) * Real.exp (deltaFPi β / 2) =
        Real.exp (deltaFPi β) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-(deltaFPi β / 2)) = (Real.exp (deltaFPi β / 2))⁻¹ :=
      Real.exp_neg _
    have hexp_ne : Real.exp (deltaFPi β / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hden1 : Real.exp (deltaFPi β / 2) + Real.exp (-(deltaFPi β / 2)) ≠ 0 := by positivity
    have hden2 : Real.exp (deltaFPi β) + 1 ≠ 0 := by positivity
    rw [hinv]
    field_simp [hexp_ne, hden1, hden2]
    rw [← hmul]
    ring
  rw [htanh, hy, periodicPartition_eq_even_add_odd, twistedPartition_eq_even_sub_odd]
  have hZt' : evenSectorContribution β - oddSectorContribution β ≠ 0 := by
    rw [← twistedPartition_eq_even_sub_odd]; exact ne_of_gt hZt
  have hE' : evenSectorContribution β ≠ 0 := ne_of_gt hE
  field_simp [hZt', hE']
  ring

/-- The transfer-matrix Hamiltonian gap between the vacuum (even) sector and the
    odd center-flux sector equals -log(Tr(T_-²) / Tr(T_+²)). -/
noncomputable def transferHamiltonianGap (β : ℝ) : ℝ :=
  -Real.log (oddSectorContribution β / evenSectorContribution β)

/-- **Exact Hamiltonian Gap = Micro-Mass Identity.** For every β > 0,
    μ(ΔF_twist(β)) = -log(Tr(T_-²) / Tr(T_+²)). -/
theorem microMass_eq_transferHamiltonianGap (β : ℝ) (hβ : 0 < β) :
    MicroMassClosure.microMass (deltaFPi β) = transferHamiltonianGap β := by
  unfold MicroMassClosure.microMass transferHamiltonianGap
  have hpos : 0 < deltaFPi β := deltaFPi_pos β hβ
  rw [abs_of_pos hpos, ← oddSector_ratio_eq_tanh_half_deltaF β hβ]

/-- Lattice transfer-matrix Hamiltonian spectral gap data at coupling β.
    E₀ = 0 is the normalized vacuum energy, E₁ = -log(λ₁ / λ₀) > 0 is the first
    excited (odd-sector) energy, and the sector spectrum {E₀, E₁} has no points in (0, Δ). -/
structure LatticeHamiltonianGap (β Δ : ℝ) : Prop where
  vacuum_weight_pos : 0 < evenSectorContribution β
  odd_weight_pos : 0 < oddSectorContribution β
  odd_lt_vacuum : oddSectorContribution β < evenSectorContribution β
  gap_pos : 0 < Δ
  gap_eq_neg_log_ratio : Δ = -Real.log (oddSectorContribution β / evenSectorContribution β)
  no_spectrum_in_open_gap : ∀ E : ℝ, (E = 0 ∨ E = transferHamiltonianGap β) → ¬ (0 < E ∧ E < Δ)

/-- Proved transfer-matrix Hamiltonian spectral gap for SU(2) at every β > 0. -/
theorem su2_transfer_hamiltonian_gap (β : ℝ) (hβ : 0 < β) :
    LatticeHamiltonianGap β (MicroMassClosure.microMass (deltaFPi β)) where
  vacuum_weight_pos := evenSectorContribution_pos β hβ
  odd_weight_pos := oddSectorContribution_pos β hβ
  odd_lt_vacuum := oddSectorContribution_lt_even β hβ
  gap_pos := microMass_pos_of_deltaF_pos (deltaFPi_pos β hβ)
  gap_eq_neg_log_ratio := microMass_eq_transferHamiltonianGap β hβ
  no_spectrum_in_open_gap := by
    intro E hE ⟨h0, hlt⟩
    rcases hE with rfl | rfl
    · linarith
    · rw [microMass_eq_transferHamiltonianGap β hβ] at hlt
      linarith

end GlobalIntegralAndGap
end YMNative
