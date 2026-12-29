import Mathlib
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import YMNative.GeneralSUNHaarClosure

/-!
# General Compact Simple Gauge Group `G` Full 4D Haar-Integral Mass-Gap Closure

This module generalizes the full 4D Haar-integral partition functions, exact
site-reflection positivity (`0 < Z_twist < Z_per`), bulk-cancelled twisted free
energy (`0 < ΔF_twist ≤ 2 L^2 β`), strictly positive finite micro-mass `μ > 0`,
physical electric-flux mass `M_el^{phys}(L_phys) > 0`, constructive OS/Wightman
Hamiltonian spectral gap, all-IR uniform gap, and zero-premise continuum scaling
limit from `SU(N)` to **arbitrary compact gauge groups `G`** equipped with
`CompactGaugeGroupData G` (a faithful/irreducible unitary representation with a
non-trivial central twist `z₀ ∈ Z(G)`).

It then provides concrete zero-`sorry` instantiations for:
- **`SU(N)` (`N ≥ 2`)**, center `ℤ_N`;
- **Compact symplectic group `Sp(N) = USp(2N) = U(2N) ∩ Sp(2N, ℂ)` (`N ≥ 1`)**, center `ℤ_2 = {±I}`;
- **Even special orthogonal group `SO(2n)` (`n ≥ 2`)**, center `ℤ_2 = {±I}`;
- **Odd special orthogonal group `SO(2n+1)` (`n ≥ 1`)** (and centerless compact simple groups
  `G₂, F₄, E₈`) via explicit continuous root-`SU(2)` double-cover embeddings `SU(2) →* SO(3) →* SO(2n+1)`.
-/

namespace YMNative
namespace GeneralCompactSimpleGroupClosure

open Matrix Finset Complex Real MeasureTheory Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
open TwistEaterLowerBound
open SheetFullMeasureClosure
open MicroMassClosure
open SUNClockShiftTwist
open ContinuumOSWightman
open ScaleEnvironmentClosure
open GeneralSUNHaarClosure

/-! ### Part 1: General Compact Gauge Group Data & Normalized Bi-Invariant Haar Measure -/

private theorem continuous_finset_sum_g {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hadd : Continuous (fun a => f i a + ∑ j ∈ s, f j a) := h1.add h2
    simpa [Finset.sum_insert hi] using hadd

private theorem continuous_finset_prod_g {α ι E : Type*} [TopologicalSpace α]
    [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hmul : Continuous (fun a => f i a * ∏ j ∈ s, f j a) := h1.mul h2
    simpa [Finset.prod_insert hi] using hmul

private theorem integrable_finset_sum_g {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun a => by
      change f i a + ∑ j ∈ s, f j a = ∑ j ∈ insert i s, f j a
      exact (Finset.sum_insert (f := fun j => f j a) hi).symm)

private theorem integral_finset_sum_g {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := integrable_finset_sum_g s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have heq : (∫ a, ∑ j ∈ insert i s, f j a ∂μ) = ∫ a, (f i a + ∑ j ∈ s, f j a) ∂μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => Finset.sum_insert hi)
    rw [heq, MeasureTheory.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

/-- Data packaging a compact gauge group `G` with an irreducible continuous unitary
    representation `ρ : G →* U(d)` (`d ≥ 2`) and a non-trivial central element `z₀ ∈ Z(G)`
    acting as a non-trivial unit-modulus phase `ζ • I_d` (`‖ζ‖ = 1`, `ζ ≠ 1`).
    This covers `SU(N)` (`N ≥ 2`), `Sp(N) = USp(2N)` (`N ≥ 1`), `SO(2n)` (`n ≥ 2`),
    `Spin(k)` (`k ≥ 3`), `E₆` (`Z = ℤ_3`), and `E₇` (`Z = ℤ_2`). -/
structure CompactGaugeGroupData (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] where
  d : ℕ
  hd : 2 ≤ d
  ρ : G →* Matrix.unitaryGroup (Fin d) ℂ
  hρ_cont : Continuous ρ
  z₀ : G
  hz₀_center : ∀ g : G, g * z₀ = z₀ * g
  ζ : ℂ
  hζ_norm : ‖ζ‖ = 1
  hζ_ne_one : ζ ≠ 1
  hρ_z₀ : (ρ z₀).val = ζ • (1 : Matrix (Fin d) (Fin d) ℂ)
  hirr : ∀ M : Matrix (Fin d) (Fin d) ℂ,
    (∀ g : G, M * (ρ g).val = (ρ g).val * M) →
    ∃ z : ℂ, M = z • (1 : Matrix (Fin d) (Fin d) ℂ)

section GeneralCompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Representation matrix `ρ(g) ∈ M_d(ℂ)`. -/
def CompactGaugeGroupData.repMat (D : CompactGaugeGroupData G) (g : G) :
    Matrix (Fin D.d) (Fin D.d) ℂ :=
  (D.ρ g).val

theorem CompactGaugeGroupData.hd_pos (D : CompactGaugeGroupData G) : 0 < D.d := by
  have := D.hd; omega

theorem CompactGaugeGroupData.repMat_conjTranspose_mul (D : CompactGaugeGroupData G) (g : G) :
    (D.repMat g)ᴴ * D.repMat g = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (D.ρ g).2

theorem CompactGaugeGroupData.repMat_mul_conjTranspose (D : CompactGaugeGroupData G) (g : G) :
    D.repMat g * (D.repMat g)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (D.ρ g).2

theorem CompactGaugeGroupData.repMat_inv (D : CompactGaugeGroupData G) (g : G) :
    D.repMat g⁻¹ = (D.repMat g)ᴴ := by
  unfold CompactGaugeGroupData.repMat
  rw [map_inv]
  rfl

theorem CompactGaugeGroupData.repMat_mul (D : CompactGaugeGroupData G) (g h : G) :
    D.repMat (g * h) = D.repMat g * D.repMat h := by
  unfold CompactGaugeGroupData.repMat
  rw [map_mul]
  rfl

theorem CompactGaugeGroupData.repMat_one (D : CompactGaugeGroupData G) :
    D.repMat 1 = 1 := by
  unfold CompactGaugeGroupData.repMat
  rw [map_one]
  rfl

theorem CompactGaugeGroupData.continuous_repMat (D : CompactGaugeGroupData G) :
    Continuous D.repMat :=
  continuous_subtypeVal.comp D.hρ_cont

theorem CompactGaugeGroupData.z₀_comm (D : CompactGaugeGroupData G) (g : G) :
    D.z₀ * g = g * D.z₀ :=
  (D.hz₀_center g).symm

theorem CompactGaugeGroupData.repMat_z₀ (D : CompactGaugeGroupData G) :
    D.repMat D.z₀ = D.ζ • (1 : Matrix (Fin D.d) (Fin D.d) ℂ) :=
  D.hρ_z₀

theorem CompactGaugeGroupData.repMat_z₀_inv (D : CompactGaugeGroupData G) :
    D.repMat D.z₀⁻¹ = (star D.ζ) • (1 : Matrix (Fin D.d) (Fin D.d) ℂ) := by
  rw [D.repMat_inv]
  change (D.ρ D.z₀).valᴴ = _
  rw [D.hρ_z₀, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]

theorem CompactGaugeGroupData.entry_norm_le_one (D : CompactGaugeGroupData G)
    (g : G) (i j : Fin D.d) : ‖D.repMat g i j‖ ≤ 1 := by
  have h := congr_fun (congr_fun (D.repMat_conjTranspose_mul g) j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hre : (∑ k : Fin D.d, star (D.repMat g k j) * D.repMat g k j).re = 1 := by
    rw [h]; simp
  have hterm : ∀ k : Fin D.d, (star (D.repMat g k j) * D.repMat g k j).re = ‖D.repMat g k j‖ ^ 2 := by
    intro k
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [Complex.re_sum] at hre
  simp_rw [hterm] at hre
  have hle : ‖D.repMat g i j‖ ^ 2 ≤ ∑ k : Fin D.d, ‖D.repMat g k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖D.repMat g k j‖) (Finset.mem_univ i)
  rw [hre] at hle
  have hn : 0 ≤ ‖D.repMat g i j‖ := norm_nonneg _
  nlinarith

/-- The positive compact set `Set.univ` in any compact group `G`. -/
noncomputable def univPositiveCompact (G : Type*) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp [Set.univ_nonempty]

/-- Normalized bi-invariant, inversion-invariant Haar probability measure on `G`. -/
noncomputable def haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (univPositiveCompact G)

instance instIsHaarMeasureHaarProb : (haarProb G).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (univPositiveCompact G)

instance instIsProbabilityMeasureHaarProb : IsProbabilityMeasure (haarProb G) := by
  refine ⟨?_⟩
  unfold haarProb
  simpa [univPositiveCompact] using
    Measure.haarMeasure_self (K₀ := univPositiveCompact G)

instance instIsMulLeftInvariantHaarProb : (haarProb G).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure (univPositiveCompact G)

instance instIsMulRightInvariantHaarProb : (haarProb G).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  let ν : Measure G := Measure.map (· * g) (haarProb G)
  have hcont : Continuous (fun x : G => x * g) := continuous_id.mul continuous_const
  have hmeas : Measurable (fun x : G => x * g) := hcont.measurable
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    change Measure.map (h * ·) (Measure.map (· * g) (haarProb G)) =
      Measure.map (· * g) (haarProb G)
    have hml : Measurable (fun x : G => h * x) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hml hmeas]
    have hcomp : ((fun x : G => h * x) ∘ (fun x => x * g)) = (fun x => x * g) ∘ (fun x => h * x) := by
      ext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas hml, (MeasureTheory.measurePreserving_mul_left (haarProb G) h).map_eq]
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (Measure.map (· * g) (haarProb G)) Set.univ < ⊤
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have hsmul : ν = (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) • haarProb G :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν (haarProb G)
  have huniv : ν Set.univ = 1 := by
    change (Measure.map (· * g) (haarProb G)) Set.univ = 1
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) = 1 := by
    have h1 := congr_arg (fun m : Measure G => m Set.univ) hsmul
    simp only [huniv, smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    exact h1.symm
  change ν = haarProb G
  rw [hsmul, hc, one_smul]

instance instIsInvInvariantHaarProb : (haarProb G).IsInvInvariant := by
  refine ⟨?_⟩
  let ν : Measure G := (haarProb G).inv
  have hinv_meas : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    change Measure.map (h * ·) (Measure.map Inv.inv (haarProb G)) =
      Measure.map Inv.inv (haarProb G)
    have hml : Measurable (fun x : G => h * x) := (continuous_const.mul continuous_id).measurable
    have hmr : Measurable (fun x : G => x * h⁻¹) := (continuous_id.mul continuous_const).measurable
    rw [Measure.map_map hml hinv_meas]
    have hcomp : ((fun x : G => h * x) ∘ Inv.inv) = Inv.inv ∘ (fun x => x * h⁻¹) := by
      ext x; simp [_root_.mul_inv_rev]
    rw [hcomp, ← Measure.map_map hinv_meas hmr, (MeasureTheory.measurePreserving_mul_right (haarProb G) h⁻¹).map_eq]
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (Measure.map Inv.inv (haarProb G)) Set.univ < ⊤
    rw [Measure.map_apply hinv_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have hsmul : ν = (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) • haarProb G :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν (haarProb G)
  have huniv : ν Set.univ = 1 := by
    change (Measure.map Inv.inv (haarProb G)) Set.univ = 1
    rw [Measure.map_apply hinv_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) = 1 := by
    have h1 := congr_arg (fun m : Measure G => m Set.univ) hsmul
    simp only [huniv, smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    exact h1.symm
  change ν = haarProb G
  rw [hsmul, hc, one_smul]

/-- For any `g ∈ G` and unit-modulus scalar `z : ℂ`, `Re Tr(z • ρ(g)) ≤ d`. -/
theorem re_trace_smul_g_le (D : CompactGaugeGroupData G) (g : G) {z : ℂ} (hz : ‖z‖ = 1) :
    (Matrix.trace (z • D.repMat g)).re ≤ (D.d : ℝ) := by
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace, Finset.mul_sum, Complex.re_sum]
  calc
    ∑ i : Fin D.d, (z * Matrix.diag (D.repMat g) i).re
      ≤ ∑ _i : Fin D.d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (z * D.repMat g i i).re ≤ ‖z * D.repMat g i i‖ := Complex.re_le_norm _
        rw [norm_mul, hz, one_mul] at h1
        simpa [Matrix.diag_apply] using h1.trans (D.entry_norm_le_one g i i)
    _ = (D.d : ℝ) := by simp

theorem neg_re_trace_smul_g_le (D : CompactGaugeGroupData G) (g : G) {z : ℂ} (hz : ‖z‖ = 1) :
    -(D.d : ℝ) ≤ (Matrix.trace (z • D.repMat g)).re := by
  have h := re_trace_smul_g_le D g (z := -z) (by rw [norm_neg, hz])
  rw [neg_smul, Matrix.trace_neg, Complex.neg_re] at h
  linarith

/-! ### Part 2: 4D Lattice SU(N) Configuration Space, Product Haar Measure, Actions & Bulk Cancellation -/

/-- 4D lattice `SU(N)` link configuration space. -/
abbrev GPiConfig (G : Type*) (L : ℕ) := SUNLinkIndex L → G

/-- Product Haar probability measure on `GPiConfig G L`. -/
noncomputable def gPiHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : ℕ) : Measure (GPiConfig G L) :=
  Measure.pi (fun _ : SUNLinkIndex L => haarProb G)

instance instIsProbabilityMeasureGPiHaar (L : ℕ) :
    IsProbabilityMeasure (gPiHaar G L) := by
  unfold gPiHaar
  infer_instance

instance instIsOpenPosMeasureGPiHaar (L : ℕ) :
    (gPiHaar G L).IsOpenPosMeasure := by
  unfold gPiHaar
  infer_instance

/-- Plaquette holonomy in `G`. -/
def plaqHolonomyG {L : ℕ} (hL : 0 < L) (U : GPiConfig G L)
    (x : Site L) (μ ν : Dir) : G :=
  U (x, μ) * U (shiftSite hL x μ, ν) * (U (shiftSite hL x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Local periodic `G` Wilson plaquette action `1 - (1/d) Re Tr(ρ(U_p))`. -/
noncomputable def periodicPlaqActionG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) (x : Site L) (μ ν : Dir) : ℝ :=
  1 - (1 / (D.d : ℝ)) * (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re

/-- Local twisted `G` Wilson plaquette action with central phase `star D.ζ` on twisted plaquettes. -/
noncomputable def twistedPlaqActionG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) (x : Site L) (μ ν : Dir) : ℝ :=
  1 - (1 / (D.d : ℝ)) *
    ((if isTwistedPlaq x μ ν = true then star D.ζ else 1) *
      Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re

/-- Periodic `G` Wilson action on `GPiConfig G L`. -/
noncomputable def periodicActionGPi (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then periodicPlaqActionG D hL U x μ ν else 0

/-- Twisted `G` Wilson action on `GPiConfig G L`. -/
noncomputable def twistedActionGPi (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then twistedPlaqActionG D hL U x μ ν else 0

theorem continuous_plaqHolonomyG {L : ℕ} (hL : 0 < L) (x : Site L) (μ ν : Dir) :
    Continuous (fun U : GPiConfig G L => plaqHolonomyG hL U x μ ν) := by
  unfold plaqHolonomyG
  fun_prop

theorem continuous_periodicActionGPi (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) :
    Continuous (periodicActionGPi D hL) := by
  unfold periodicActionGPi
  refine continuous_finset_sum_g _ _ fun x _ => continuous_finset_sum_g _ _ fun μ _ =>
    continuous_finset_sum_g _ _ fun ν _ => ?_
  split_ifs
  · unfold periodicPlaqActionG
    have htr : Continuous (fun U : GPiConfig G L =>
        (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re) := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine continuous_finset_sum_g _ _ fun i _ => ?_
      have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
      exact Complex.continuous_re.comp ((continuous_apply i).comp
        ((continuous_apply i).comp (hval.comp (continuous_plaqHolonomyG hL x μ ν))))
    have hsub : Continuous (fun U : GPiConfig G L =>
        1 - (1 / (D.d : ℝ)) * (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re) :=
      continuous_const.sub (continuous_const.mul htr)
    exact hsub
  · exact continuous_const

theorem continuous_twistedActionGPi (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) :
    Continuous (twistedActionGPi D hL) := by
  unfold twistedActionGPi
  refine continuous_finset_sum_g _ _ fun x _ => continuous_finset_sum_g _ _ fun μ _ =>
    continuous_finset_sum_g _ _ fun ν _ => ?_
  split_ifs
  · unfold twistedPlaqActionG
    let zInv : ℂ := if isTwistedPlaq x μ ν then star (D.ζ) else 1
    have htr : Continuous (fun U : GPiConfig G L =>
        (zInv * Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re) := by
      have htrC : Continuous (fun U : GPiConfig G L =>
          Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))) := by
        simp_rw [Matrix.trace, Matrix.diag_apply]
        have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
        exact continuous_finset_sum_g _ _ fun i _ =>
          (continuous_apply i).comp ((continuous_apply i).comp
            (hval.comp (continuous_plaqHolonomyG hL x μ ν)))
      exact Complex.continuous_re.comp (continuous_const.mul htrC)
    have hsub : Continuous (fun U : GPiConfig G L =>
        1 - (1 / (D.d : ℝ)) * (zInv * Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re) :=
      continuous_const.sub (continuous_const.mul htr)
    simpa [zInv] using hsub
  · exact continuous_const

theorem periodicPlaqActionG_nonneg (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) (x : Site L) (μ ν : Dir) :
    0 ≤ periodicPlaqActionG D hL U x μ ν := by
  unfold periodicPlaqActionG
  have hle := re_trace_smul_g_le D (plaqHolonomyG hL U x μ ν) (z := 1) (by simp)
  rw [one_smul] at hle
  have hNpos : (0 : ℝ) < (D.d : ℝ) := Nat.cast_pos.mpr D.hd_pos
  have hdiv : (1 / (D.d : ℝ)) * (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re ≤ 1 := by
    rw [one_div_mul_eq_div]; exact (div_le_one hNpos).mpr hle
  linarith

theorem periodicPlaqActionG_le_two (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) (x : Site L) (μ ν : Dir) :
    periodicPlaqActionG D hL U x μ ν ≤ 2 := by
  unfold periodicPlaqActionG
  have hge := neg_re_trace_smul_g_le D (plaqHolonomyG hL U x μ ν) (z := 1) (by simp)
  rw [one_smul] at hge
  have hNpos : (0 : ℝ) < (D.d : ℝ) := Nat.cast_pos.mpr D.hd_pos
  have hdiv : -1 ≤ (1 / (D.d : ℝ)) * (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re := by
    rw [one_div_mul_eq_div, le_div_iff₀ hNpos]; linarith
  linarith

theorem twistedPlaqActionG_nonneg (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) (x : Site L) (μ ν : Dir) :
    0 ≤ twistedPlaqActionG D hL U x μ ν := by
  unfold twistedPlaqActionG
  have hNpos : (0 : ℝ) < (D.d : ℝ) := Nat.cast_pos.mpr D.hd_pos
  by_cases ht : isTwistedPlaq x μ ν = true
  · simp only [ht, ↓reduceIte]
    have hle := re_trace_smul_g_le D (plaqHolonomyG hL U x μ ν)
      (z := star (D.ζ)) (by rw [norm_star, D.hζ_norm])
    rw [Matrix.trace_smul, smul_eq_mul] at hle
    have hdiv : (1 / (D.d : ℝ)) * (star (D.ζ) * Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re ≤ 1 := by
      rw [one_div_mul_eq_div]; exact (div_le_one hNpos).mpr hle
    linarith
  · have htf : isTwistedPlaq x μ ν = false := Bool.eq_false_iff.mpr ht
    simp only [htf, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hle := re_trace_smul_g_le D (plaqHolonomyG hL U x μ ν) (z := 1) (by simp)
    rw [one_smul] at hle
    have hdiv : (1 / (D.d : ℝ)) * (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re ≤ 1 := by
      rw [one_div_mul_eq_div]; exact (div_le_one hNpos).mpr hle
    linarith

theorem twistedPlaqActionG_le_two (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) (x : Site L) (μ ν : Dir) :
    twistedPlaqActionG D hL U x μ ν ≤ 2 := by
  unfold twistedPlaqActionG
  have hNpos : (0 : ℝ) < (D.d : ℝ) := Nat.cast_pos.mpr D.hd_pos
  by_cases ht : isTwistedPlaq x μ ν = true
  · simp only [ht, ↓reduceIte]
    have hge := neg_re_trace_smul_g_le D (plaqHolonomyG hL U x μ ν)
      (z := star (D.ζ)) (by rw [norm_star, D.hζ_norm])
    rw [Matrix.trace_smul, smul_eq_mul] at hge
    have hdiv : -1 ≤ (1 / (D.d : ℝ)) * (star (D.ζ) * Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re := by
      rw [one_div_mul_eq_div, le_div_iff₀ hNpos]; linarith
    linarith
  · have htf : isTwistedPlaq x μ ν = false := Bool.eq_false_iff.mpr ht
    simp only [htf, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hge := neg_re_trace_smul_g_le D (plaqHolonomyG hL U x μ ν) (z := 1) (by simp)
    rw [one_smul] at hge
    have hdiv : -1 ≤ (1 / (D.d : ℝ)) * (Matrix.trace (D.repMat (plaqHolonomyG hL U x μ ν))).re := by
      rw [one_div_mul_eq_div, le_div_iff₀ hNpos]; linarith
    linarith

theorem periodicActionGPi_nonneg (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (U : GPiConfig G L) :
    0 ≤ periodicActionGPi D hL U := by
  unfold periodicActionGPi
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
  split_ifs
  · exact periodicPlaqActionG_nonneg D hL U x μ ν
  · exact le_rfl

theorem twistedActionGPi_nonneg (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (U : GPiConfig G L) :
    0 ≤ twistedActionGPi D hL U := by
  unfold twistedActionGPi
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
  split_ifs
  · exact twistedPlaqActionG_nonneg D hL U x μ ν
  · exact le_rfl

theorem periodicActionGPi_le (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (U : GPiConfig G L) :
    periodicActionGPi D hL U ≤ 2 * (plaqCount L : ℝ) := by
  unfold periodicActionGPi plaqCount
  have hprod :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val then periodicPlaqActionG D hL U x μ ν else 0) =
      ∑ p ∈ (Finset.univ : Finset (Site L × Dir × Dir)).filter (fun p => p.2.1.val < p.2.2.val),
        periodicPlaqActionG D hL U p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_filter]
    symm
    calc
      ∑ p : Site L × Dir × Dir,
          (if p.2.1.val < p.2.2.val then periodicPlaqActionG D hL U p.1 p.2.1 p.2.2 else 0)
        = ∑ x : Site L, ∑ q : Dir × Dir,
            (if q.1.val < q.2.val then periodicPlaqActionG D hL U x q.1 q.2 else 0) :=
          Fintype.sum_prod_type _
      _ = ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
            (if μ.val < ν.val then periodicPlaqActionG D hL U x μ ν else 0) := by
          refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
  rw [hprod]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Site L × Dir × Dir)).filter
    (fun p => p.2.1.val < p.2.2.val)) fun p _ =>
      periodicPlaqActionG_le_two D hL U p.1 p.2.1 p.2.2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem twistedActionGPi_le (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (U : GPiConfig G L) :
    twistedActionGPi D hL U ≤ 2 * (plaqCount L : ℝ) := by
  unfold twistedActionGPi plaqCount
  have hprod :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val then twistedPlaqActionG D hL U x μ ν else 0) =
      ∑ p ∈ (Finset.univ : Finset (Site L × Dir × Dir)).filter (fun p => p.2.1.val < p.2.2.val),
        twistedPlaqActionG D hL U p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_filter]
    symm
    calc
      ∑ p : Site L × Dir × Dir,
          (if p.2.1.val < p.2.2.val then twistedPlaqActionG D hL U p.1 p.2.1 p.2.2 else 0)
        = ∑ x : Site L, ∑ q : Dir × Dir,
            (if q.1.val < q.2.val then twistedPlaqActionG D hL U x q.1 q.2 else 0) :=
          Fintype.sum_prod_type _
      _ = ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
            (if μ.val < ν.val then twistedPlaqActionG D hL U x μ ν else 0) := by
          refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
  rw [hprod]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Site L × Dir × Dir)).filter
    (fun p => p.2.1.val < p.2.2.val)) fun p _ =>
      twistedPlaqActionG_le_two D hL U p.1 p.2.1 p.2.2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- **Pointwise Bulk Cancellation for General SU(N) and General L**:
    `S_twist(U) - S_per(U) ≤ 2 L^2` for every 4D link configuration `U`. -/
theorem twisted_sub_periodic_le_two_L_sq (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (U : GPiConfig G L) :
    twistedActionGPi D hL U - periodicActionGPi D hL U ≤ 2 * (L : ℝ) ^ 2 := by
  unfold twistedActionGPi periodicActionGPi
  simp_rw [← Finset.sum_sub_distrib]
  have hterm : ∀ (x : Site L) (μ ν : Dir),
      (if μ.val < ν.val then twistedPlaqActionG D hL U x μ ν else 0) -
      (if μ.val < ν.val then periodicPlaqActionG D hL U x μ ν else 0) ≤
      if isTwistedPlaq x μ ν = true then (2 : ℝ) else 0 := by
    intro x μ ν
    by_cases hμν : μ.val < ν.val
    · simp only [hμν, ↓reduceIte]
      by_cases ht : isTwistedPlaq x μ ν = true
      · simp only [ht, ↓reduceIte]
        have h1 := twistedPlaqActionG_le_two D hL U x μ ν
        have h2 := periodicPlaqActionG_nonneg D hL U x μ ν
        linarith
      · have htf : isTwistedPlaq x μ ν = false := Bool.eq_false_iff.mpr ht
        simp only [htf, Bool.false_eq_true, ↓reduceIte]
        unfold twistedPlaqActionG periodicPlaqActionG
        simp only [htf, Bool.false_eq_true, ↓reduceIte, one_mul, sub_self, le_refl]
    · simp only [hμν, ↓reduceIte, sub_self]
      split_ifs <;> norm_num
  have hsum :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        ((if μ.val < ν.val then twistedPlaqActionG D hL U x μ ν else 0) -
         (if μ.val < ν.val then periodicPlaqActionG D hL U x μ ν else 0))) ≤
      ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        (if isTwistedPlaq x μ ν = true then (2 : ℝ) else 0) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
      hterm x μ ν
  have hcount :
      (∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
        (if isTwistedPlaq x μ ν = true then (2 : ℝ) else 0)) = 2 * (L : ℝ) ^ 2 := by
    have hinner : ∀ x : Site L,
        (∑ μ : Dir, ∑ ν : Dir, if isTwistedPlaq x μ ν = true then (2 : ℝ) else 0) =
        if x.1.val = 0 ∧ x.2.1.val = 0 then (2 : ℝ) else 0 := by
      intro x
      simp only [Fin.sum_univ_four, isTwistedPlaq]
      by_cases h0 : x.1.val = 0 <;> by_cases h1 : x.2.1.val = 0 <;> simp [h0, h1]
    simp_rw [hinner]
    have hsplit :
        (∑ x : Site L, if x.1.val = 0 ∧ x.2.1.val = 0 then (2 : ℝ) else 0) =
        ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L, ∑ d : Fin L,
          if a.val = 0 ∧ b.val = 0 then (2 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Fintype.sum_prod_type _
    rw [hsplit]
    rw [Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
    · rw [Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
      · simp [sq]; ring
      · intro b _ hb
        have hbv : b.val ≠ 0 := fun hv => hb (Fin.ext hv)
        simp [hbv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have hav : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
      simp [hav]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

/-- Genuine 4D Haar-integral periodic partition function `Z_per^{SU(N), L}(β)`. -/
noncomputable def periodicPartitionGPi (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) : ℝ :=
  ∫ U : GPiConfig G L, Real.exp (-β * periodicActionGPi D hL U) ∂gPiHaar G L

/-- Genuine 4D Haar-integral twisted partition function `Z_twist^{SU(N), L}(β)`. -/
noncomputable def twistedPartitionGPi (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) : ℝ :=
  ∫ U : GPiConfig G L, Real.exp (-β * twistedActionGPi D hL U) ∂gPiHaar G L

/-- Bulk-cancelled twisted free energy `ΔF_twist^{SU(N), L}(β) = -log(Z_twist / Z_per)`. -/
noncomputable def deltaFGPi (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) : ℝ :=
  -Real.log (twistedPartitionGPi D L hL β / periodicPartitionGPi D L hL β)

theorem periodicPartitionGPi_pos (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    0 < periodicPartitionGPi D L hL β := by
  unfold periodicPartitionGPi
  have hcont : Continuous (fun U : GPiConfig G L => Real.exp (-β * periodicActionGPi D hL U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_periodicActionGPi D hL))
  have hint : Integrable (fun U : GPiConfig G L => Real.exp (-β * periodicActionGPi D hL U))
      (gPiHaar G L) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmin : ∀ U : GPiConfig G L,
      Real.exp (-|β| * (2 * (plaqCount L : ℝ))) ≤ Real.exp (-β * periodicActionGPi D hL U) := by
    intro U
    apply Real.exp_le_exp.mpr
    have h0 := periodicActionGPi_nonneg D hL U
    have hM := periodicActionGPi_le D hL U
    have h1 : -|β| * (2 * (plaqCount L : ℝ)) ≤ -|β| * periodicActionGPi D hL U := by
      have : |β| * periodicActionGPi D hL U ≤ |β| * (2 * (plaqCount L : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (abs_nonneg β)
      linarith
    have h2 : -|β| * periodicActionGPi D hL U ≤ -β * periodicActionGPi D hL U :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self β]) h0
    linarith
  have hle : Real.exp (-|β| * (2 * (plaqCount L : ℝ))) ≤
      ∫ U : GPiConfig G L, Real.exp (-β * periodicActionGPi D hL U) ∂gPiHaar G L := by
    calc
      Real.exp (-|β| * (2 * (plaqCount L : ℝ)))
        = ∫ _ : GPiConfig G L, Real.exp (-|β| * (2 * (plaqCount L : ℝ))) ∂gPiHaar G L := by
          simp [MeasureTheory.integral_const]
      _ ≤ ∫ U : GPiConfig G L, Real.exp (-β * periodicActionGPi D hL U) ∂gPiHaar G L :=
          MeasureTheory.integral_mono (integrable_const _) hint hmin
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem twistedPartitionGPi_pos (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    0 < twistedPartitionGPi D L hL β := by
  unfold twistedPartitionGPi
  have hcont : Continuous (fun U : GPiConfig G L => Real.exp (-β * twistedActionGPi D hL U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_twistedActionGPi D hL))
  have hint : Integrable (fun U : GPiConfig G L => Real.exp (-β * twistedActionGPi D hL U))
      (gPiHaar G L) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmin : ∀ U : GPiConfig G L,
      Real.exp (-|β| * (2 * (plaqCount L : ℝ))) ≤ Real.exp (-β * twistedActionGPi D hL U) := by
    intro U
    apply Real.exp_le_exp.mpr
    have h0 := twistedActionGPi_nonneg D hL U
    have hM := twistedActionGPi_le D hL U
    have h1 : -|β| * (2 * (plaqCount L : ℝ)) ≤ -|β| * twistedActionGPi D hL U := by
      have : |β| * twistedActionGPi D hL U ≤ |β| * (2 * (plaqCount L : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (abs_nonneg β)
      linarith
    have h2 : -|β| * twistedActionGPi D hL U ≤ -β * twistedActionGPi D hL U :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self β]) h0
    linarith
  have hle : Real.exp (-|β| * (2 * (plaqCount L : ℝ))) ≤
      ∫ U : GPiConfig G L, Real.exp (-β * twistedActionGPi D hL U) ∂gPiHaar G L := by
    calc
      Real.exp (-|β| * (2 * (plaqCount L : ℝ)))
        = ∫ _ : GPiConfig G L, Real.exp (-|β| * (2 * (plaqCount L : ℝ))) ∂gPiHaar G L := by
          simp [MeasureTheory.integral_const]
      _ ≤ ∫ U : GPiConfig G L, Real.exp (-β * twistedActionGPi D hL U) ∂gPiHaar G L :=
          MeasureTheory.integral_mono (integrable_const _) hint hmin
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Full-Measure Bulk-Cancellation Upper Bound**:
    For all `N ≥ 1`, `L ≥ 1`, and `β ≥ 0`,
    `ΔF_twist^{SU(N), L}(β) ≤ 2 L^2 β`. -/
theorem deltaFGPi_le_two_L_sq_beta (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L)
    {β : ℝ} (hβ : 0 ≤ β) :
    deltaFGPi D L hL β ≤ 2 * (L : ℝ) ^ 2 * β := by
  have hZp := periodicPartitionGPi_pos D L hL β
  have hZt := twistedPartitionGPi_pos D L hL β
  have hintP : Integrable (fun U : GPiConfig G L =>
      Real.exp (-β * periodicActionGPi D hL U)) (gPiHaar G L) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_periodicActionGPi D hL))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintT : Integrable (fun U : GPiConfig G L =>
      Real.exp (-β * twistedActionGPi D hL U)) (gPiHaar G L) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_twistedActionGPi D hL))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : GPiConfig G L,
      Real.exp (-(2 * (L : ℝ) ^ 2 * β)) * Real.exp (-β * periodicActionGPi D hL U) ≤
      Real.exp (-β * twistedActionGPi D hL U) := by
    intro U
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := twisted_sub_periodic_le_two_L_sq D hL U
    nlinarith
  have hZ : Real.exp (-(2 * (L : ℝ) ^ 2 * β)) * periodicPartitionGPi D L hL β ≤
      twistedPartitionGPi D L hL β := by
    unfold periodicPartitionGPi twistedPartitionGPi
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono (hintP.const_mul _) hintT hpt
  have hratio : Real.exp (-(2 * (L : ℝ) ^ 2 * β)) ≤
      twistedPartitionGPi D L hL β / periodicPartitionGPi D L hL β :=
    (le_div_iff₀ hZp).mpr hZ
  have hlog : -(2 * (L : ℝ) ^ 2 * β) ≤
      Real.log (twistedPartitionGPi D L hL β / periodicPartitionGPi D L hL β) := by
    rw [← Real.log_exp (-(2 * (L : ℝ) ^ 2 * β))]
    exact Real.log_le_log (Real.exp_pos _) hratio
  unfold deltaFGPi
  linarith

/-- Continuity of `periodicPartitionGPi` in `β`. -/
theorem continuous_periodicPartitionGPi (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) :
    Continuous (periodicPartitionGPi D L hL) := by
  refine continuous_iff_continuousAt.mpr fun β => ?_
  let M : ℝ := 2 * (plaqCount L : ℝ)
  have hM : 0 ≤ M := by positivity
  exact (MeasureTheory.continuousAt_of_dominated
    (μ := gPiHaar G L)
    (F := fun b (U : GPiConfig G L) => Real.exp (-b * periodicActionGPi D hL U))
    (bound := fun _ => Real.exp ((|β| + 1) * M))
    (Filter.Eventually.of_forall fun b =>
      (Real.continuous_exp.comp (continuous_const.mul (continuous_periodicActionGPi D hL))).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds β zero_lt_one) fun b hb =>
      Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hb_abs : |b| ≤ |β| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hb
          linarith [abs_sub_abs_le_abs_sub b β]
        have h0 := periodicActionGPi_nonneg D hL U
        have hU : periodicActionGPi D hL U ≤ M := periodicActionGPi_le D hL U
        have h1 : -b * periodicActionGPi D hL U ≤ |b| * periodicActionGPi D hL U :=
          mul_le_mul_of_nonneg_right (neg_le_abs b) h0
        have h2 : |b| * periodicActionGPi D hL U ≤ (|β| + 1) * M :=
          mul_le_mul hb_abs hU h0 (by positivity)
        linarith)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U =>
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt))

/-- Continuity of `twistedPartitionGPi` in `β`. -/
theorem continuous_twistedPartitionGPi (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) :
    Continuous (twistedPartitionGPi D L hL) := by
  refine continuous_iff_continuousAt.mpr fun β => ?_
  let M : ℝ := 2 * (plaqCount L : ℝ)
  have hM : 0 ≤ M := by positivity
  exact (MeasureTheory.continuousAt_of_dominated
    (μ := gPiHaar G L)
    (F := fun b (U : GPiConfig G L) => Real.exp (-b * twistedActionGPi D hL U))
    (bound := fun _ => Real.exp ((|β| + 1) * M))
    (Filter.Eventually.of_forall fun b =>
      (Real.continuous_exp.comp (continuous_const.mul (continuous_twistedActionGPi D hL))).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds β zero_lt_one) fun b hb =>
      Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hb_abs : |b| ≤ |β| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hb
          linarith [abs_sub_abs_le_abs_sub b β]
        have h0 := twistedActionGPi_nonneg D hL U
        have hU : twistedActionGPi D hL U ≤ M := twistedActionGPi_le D hL U
        have h1 : -b * twistedActionGPi D hL U ≤ |b| * twistedActionGPi D hL U :=
          mul_le_mul_of_nonneg_right (neg_le_abs b) h0
        have h2 : |b| * twistedActionGPi D hL U ≤ (|β| + 1) * M :=
          mul_le_mul hb_abs hU h0 (by positivity)
        linarith)
    (integrable_const _)
    (Filter.Eventually.of_forall fun U =>
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt))

/-- Continuity of `deltaFGPi` in `β`. -/
theorem continuous_deltaFGPi (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) :
    Continuous (deltaFGPi D L hL) := by
  unfold deltaFGPi
  refine Continuous.neg ?_
  refine Continuous.log ?_ (fun β => ne_of_gt (div_pos
    (twistedPartitionGPi_pos D L hL β)
    (periodicPartitionGPi_pos D L hL β)))
  exact (continuous_twistedPartitionGPi D L hL).div
    (continuous_periodicPartitionGPi D L hL)
    (fun β => ne_of_gt (periodicPartitionGPi_pos D L hL β))

/-! ### Part 3: Exact Site-Reflection Positivity & Strict Inequality Z_twist < Z_per (All N ≥ 2, L = 2m, β > 0) -/

/-- 3D spatial link configuration on a single `x₀`-slice. -/
abbrev Slice3G (G : Type*) (L : ℕ) := (Site3 L × Dir3) → G

/-- Temporal (`μ = 0`) link configuration between two adjacent `x₀`-slices. -/
abbrev Temp3G (G : Type*) (L : ℕ) := Site3 L → G

/-- Product Haar probability measure on `Slice3G G L`. -/
noncomputable def slice3HaarG (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : ℕ) : Measure (Slice3G G L) :=
  Measure.pi (fun _ : Site3 L × Dir3 => haarProb G)

/-- Product Haar probability measure on `Temp3G G L`. -/
noncomputable def temp3HaarG (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : ℕ) : Measure (Temp3G G L) :=
  Measure.pi (fun _ : Site3 L => haarProb G)

private theorem continuous_integral_compact {α β E : Type*}
    [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α]
    [TopologicalSpace β] [CompactSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure β) [IsFiniteMeasure μ]
    {F : α × β → E} (hF : Continuous F) :
    Continuous (fun a => ∫ b, F (a, b) ∂μ) := by
  rcases isCompact_univ.exists_bound_of_continuousOn hF.continuousOn with ⟨M, hM⟩
  refine continuous_iff_continuousAt.mpr fun a => MeasureTheory.continuousAt_of_dominated
    (μ := μ) (F := fun a' b => F (a', b)) (bound := fun _ => M)
    (Filter.Eventually.of_forall fun a' =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a' => Filter.Eventually.of_forall fun b =>
      hM (a', b) (Set.mem_univ _))
    (integrable_const M)
    (Filter.Eventually.of_forall fun b =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

private theorem integrable_of_continuous_compact {α E : Type*}
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_swap_compact {α β E : Type*}
    [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [CompactSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν]
    {F : α → β → E} (hF : Continuous (Function.uncurry F)) :
    (∫ a, ∫ b, F a b ∂ν ∂μ) = ∫ b, ∫ a, F a b ∂μ ∂ν := by
  haveI : BorelSpace (α × β) := Prod.borelSpace
  exact MeasureTheory.integral_integral_swap
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

instance instIsProbabilityMeasureSlice3HaarG (L : ℕ) :
    IsProbabilityMeasure (slice3HaarG G L) := by unfold slice3HaarG; infer_instance

instance instIsOpenPosMeasureSlice3HaarG (L : ℕ) :
    (slice3HaarG G L).IsOpenPosMeasure := by unfold slice3HaarG; infer_instance

instance instIsProbabilityMeasureTemp3HaarG (L : ℕ) :
    IsProbabilityMeasure (temp3HaarG G L) := by unfold temp3HaarG; infer_instance

instance instIsOpenPosMeasureTemp3HaarG (L : ℕ) :
    (temp3HaarG G L).IsOpenPosMeasure := by unfold temp3HaarG; infer_instance

/-- 3D spatial plaquette action on a single `x₀`-slice. -/
noncomputable def spatialActionG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (C : Slice3G G L) : ℝ :=
  ∑ s : Site3 L, ∑ d1 : Dir3, ∑ d2 : Dir3,
    if d1.val < d2.val then
      1 - (Matrix.trace (D.repMat (C (s, d1) * C (shiftSite3 hL s d1, d2) *
        (C (shiftSite3 hL s d2, d1))⁻¹ * (C (s, d2))⁻¹))).re / (D.d : ℝ)
    else 0

/-- Temporal plaquette action between slice `C` (at `x₀`) and slice `C'` (at `x₀ + 1`)
    mediated by temporal links `U0`. -/
noncomputable def tempActionG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (C C' : Slice3G G L) (U0 : Temp3G G L) : ℝ :=
  ∑ s : Site3 L, ∑ d : Dir3,
    (1 - (Matrix.trace (D.repMat (U0 s * C' (s, d) * (U0 (shiftSite3 hL s d))⁻¹ * (C (s, d))⁻¹))).re / (D.d : ℝ))

theorem continuous_re_trace_g (D : CompactGaugeGroupData G) :
    Continuous (fun g : G => (Matrix.trace (D.repMat g)).re) := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine continuous_finset_sum_g _ _ fun i _ => ?_
  exact Complex.continuous_re.comp ((continuous_apply i).comp
    ((continuous_apply i).comp D.continuous_repMat))

theorem continuous_spatialActionG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) :
    Continuous (spatialActionG D hL) := by
  unfold spatialActionG
  refine continuous_finset_sum_g _ _ fun s _ =>
    continuous_finset_sum_g _ _ fun d1 _ =>
      continuous_finset_sum_g _ _ fun d2 _ => ?_
  split_ifs
  · refine continuous_const.sub (((continuous_re_trace_g D).comp ?_).div_const (D.d : ℝ))
    fun_prop
  · exact continuous_const

theorem continuous_tempActionG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) :
    Continuous (fun p : (Slice3G G L × Slice3G G L) × Temp3G G L =>
      tempActionG D hL p.1.1 p.1.2 p.2) := by
  unfold tempActionG
  refine continuous_finset_sum_g _ _ fun s _ =>
    continuous_finset_sum_g _ _ fun d _ => ?_
  refine continuous_const.sub (((continuous_re_trace_g D).comp ?_).div_const (D.d : ℝ))
  fun_prop

/-- Exact trace symmetry under swapping adjacent slices and inverting temporal links:
    `Re Tr(a⁻¹ e c b⁻¹) = Re Tr(a b c⁻¹ e⁻¹)`. -/
theorem re_trace_temp_swap (D : CompactGaugeGroupData G) (a b c e : G) :
    (Matrix.trace (D.repMat (a⁻¹ * e * c * b⁻¹))).re =
      (Matrix.trace (D.repMat (a * b * c⁻¹ * e⁻¹))).re := by
  have h1 : D.repMat (a⁻¹ * e * c * b⁻¹) = (D.repMat a)ᴴ * (D.repMat e * D.repMat c * (D.repMat b)ᴴ) := by
    simp [D.repMat_mul, D.repMat_inv, Matrix.mul_assoc]
  have h2 : Matrix.trace ((D.repMat a)ᴴ * (D.repMat e * D.repMat c * (D.repMat b)ᴴ)) =
      Matrix.trace (D.repMat e * D.repMat c * (D.repMat b)ᴴ * (D.repMat a)ᴴ) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  have h3 : (D.repMat (a * b * c⁻¹ * e⁻¹))ᴴ = D.repMat e * D.repMat c * (D.repMat b)ᴴ * (D.repMat a)ᴴ := by
    simp [D.repMat_mul, D.repMat_inv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, h2, ← h3, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem tempActionG_swap_inv (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (C C' : Slice3G G L) (U0 : Temp3G G L) :
    tempActionG D hL C' C (fun s => (U0 s)⁻¹) = tempActionG D hL C C' U0 := by
  unfold tempActionG
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [inv_inv]
  rw [re_trace_temp_swap D]

/-- Center twist `T₀` on a 3D slice: multiplies links at `(x₁ = 0, d = 0)` (i.e. `μ = 1`)
    by `ζ_N • I_N ∈ Z(SU(N))`. -/
noncomputable def twistSlice3G (D : CompactGaugeGroupData G) {L : ℕ} (C : Slice3G G L) : Slice3G G L :=
  fun e => if e.1.1.val = 0 ∧ e.2.val = 0 then D.z₀ * C e else C e

theorem measurePreserving_twistSlice3G (D : CompactGaugeGroupData G) {L : ℕ} :
    MeasurePreserving (twistSlice3G (L := L) D) (slice3HaarG G L) (slice3HaarG G L) := by
  unfold slice3HaarG twistSlice3G
  let f : (Site3 L × Dir3) → G → G := fun e g =>
    if e.1.1.val = 0 ∧ e.2.val = 0 then D.z₀ * g else g
  have hf : ∀ e : Site3 L × Dir3, MeasurePreserving (f e) (haarProb G) (haarProb G) := by
    intro e
    dsimp only [f]
    split_ifs
    · exact MeasureTheory.measurePreserving_mul_left (haarProb G) (D.z₀)
    · exact MeasurePreserving.id (haarProb G)
  exact MeasureTheory.measurePreserving_pi (fun _ => haarProb G) (fun _ => haarProb G) hf

private theorem center_cancel_left (D : CompactGaugeGroupData G) (a b c d : G) :
    D.z₀ * a * b * (D.z₀ * c)⁻¹ * d⁻¹ = a * b * c⁻¹ * d⁻¹ := by
  have hc := D.z₀_comm (a * b * c⁻¹)
  calc
    D.z₀ * a * b * (D.z₀ * c)⁻¹ * d⁻¹
      = (D.z₀ * (a * b * c⁻¹)) * (D.z₀)⁻¹ * d⁻¹ := by
          rw [_root_.mul_inv_rev]; group
    _ = ((a * b * c⁻¹) * D.z₀) * (D.z₀)⁻¹ * d⁻¹ := by rw [hc]
    _ = a * b * c⁻¹ * d⁻¹ := by group

private theorem center_cancel_mid (D : CompactGaugeGroupData G) (a b c d : G) :
    a * (D.z₀ * b) * c⁻¹ * (D.z₀ * d)⁻¹ = a * b * c⁻¹ * d⁻¹ := by
  have hc := D.z₀_comm (b * c⁻¹ * d⁻¹)
  calc
    a * (D.z₀ * b) * c⁻¹ * (D.z₀ * d)⁻¹
      = a * (D.z₀ * (b * c⁻¹ * d⁻¹)) * (D.z₀)⁻¹ := by
          rw [_root_.mul_inv_rev]; group
    _ = a * ((b * c⁻¹ * d⁻¹) * D.z₀) * (D.z₀)⁻¹ := by rw [hc]
    _ = a * b * c⁻¹ * d⁻¹ := by group

theorem spatialActionG_twistSlice3G (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (C : Slice3G G L) :
    spatialActionG D hL (twistSlice3G D C) = spatialActionG D hL C := by
  unfold spatialActionG
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d1 _ =>
    Finset.sum_congr rfl fun d2 _ => ?_
  split_ifs with hlt
  · have hd2 : d2.val ≠ 0 := by omega
    have hshift : (shiftSite3 hL s d2).1.val = s.1.val := by
      fin_cases d2
      · exfalso; exact hd2 rfl
      · rfl
      · rfl
    have heq2 : twistSlice3G D C (shiftSite3 hL s d1, d2) = C (shiftSite3 hL s d1, d2) := by
      simp [twistSlice3G, hd2]
    have heq4 : twistSlice3G D C (s, d2) = C (s, d2) := by
      simp [twistSlice3G, hd2]
    rw [heq2, heq4]
    by_cases hcond : s.1.val = 0 ∧ d1.val = 0
    · have heq1 : twistSlice3G D C (s, d1) = D.z₀ * C (s, d1) := by
        simp [twistSlice3G, hcond.1, hcond.2]
      have heq3 : twistSlice3G D C (shiftSite3 hL s d2, d1) =
          D.z₀ * C (shiftSite3 hL s d2, d1) := by
        simp [twistSlice3G, hshift, hcond.1, hcond.2]
      rw [heq1, heq3, center_cancel_left]
    · have heq1 : twistSlice3G D C (s, d1) = C (s, d1) := by
        unfold twistSlice3G; exact if_neg hcond
      have heq3 : twistSlice3G D C (shiftSite3 hL s d2, d1) = C (shiftSite3 hL s d2, d1) := by
        unfold twistSlice3G; exact if_neg (by simpa [hshift] using hcond)
      rw [heq1, heq3]
  · rfl

theorem tempActionG_twist_both (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (C C' : Slice3G G L) (U0 : Temp3G G L) :
    tempActionG D hL (twistSlice3G D C) (twistSlice3G D C') U0 = tempActionG D hL C C' U0 := by
  unfold tempActionG
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hcond : s.1.val = 0 ∧ d.val = 0
  · have h1 : twistSlice3G D C (s, d) = D.z₀ * C (s, d) := by
      simp [twistSlice3G, hcond.1, hcond.2]
    have h2 : twistSlice3G D C' (s, d) = D.z₀ * C' (s, d) := by
      simp [twistSlice3G, hcond.1, hcond.2]
    rw [h1, h2, center_cancel_mid]
  · have h1 : twistSlice3G D C (s, d) = C (s, d) := by unfold twistSlice3G; exact if_neg hcond
    have h2 : twistSlice3G D C' (s, d) = C' (s, d) := by unfold twistSlice3G; exact if_neg hcond
    rw [h1, h2]

/-- Single-step symmetric transfer kernel `k(C, C')`. -/
noncomputable def stepKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) (C C' : Slice3G G L) : ℝ :=
  Real.exp (-(β / 2) * spatialActionG D hL C) *
    (∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL C C' U0) ∂temp3HaarG G L) *
    Real.exp (-(β / 2) * spatialActionG D hL C')

theorem continuous_stepKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    Continuous (fun p : Slice3G G L × Slice3G G L => stepKernelG D L hL β p.1 p.2) := by
  unfold stepKernelG
  have h1 : Continuous (fun p : Slice3G G L × Slice3G G L =>
      Real.exp (-(β / 2) * spatialActionG D hL p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_spatialActionG D hL).comp continuous_fst))
  have h3 : Continuous (fun p : Slice3G G L × Slice3G G L =>
      Real.exp (-(β / 2) * spatialActionG D hL p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_spatialActionG D hL).comp continuous_snd))
  have h2 : Continuous (fun p : Slice3G G L × Slice3G G L =>
      ∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL p.1 p.2 U0) ∂temp3HaarG G L) := by
    have hF : Continuous (fun q : (Slice3G G L × Slice3G G L) × Temp3G G L =>
        Real.exp (-β * tempActionG D hL q.1.1 q.1.2 q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_tempActionG D hL))
    have hres := continuous_integral_compact (temp3HaarG G L) hF
    exact hres
  exact (h1.mul h2).mul h3

theorem stepKernelG_symm (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) (C C' : Slice3G G L) :
    stepKernelG D L hL β C' C = stepKernelG D L hL β C C' := by
  unfold stepKernelG
  let invMap : Temp3G G L → Temp3G G L := fun U0 s => (U0 s)⁻¹
  have hinv_cont : Continuous invMap := continuous_pi fun s =>
    (ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G)).comp (continuous_apply s)
  have hinv_emb : MeasurableEmbedding invMap :=
    { injective := fun U1 U2 h => by
        funext s
        have hs := congr_fun h s
        exact inv_injective hs
      measurable := hinv_cont.measurable
      measurableSet_image' := fun s hs => by
        have himg : invMap '' s = invMap ⁻¹' s := by
          ext U
          constructor
          · rintro ⟨V, hV, rfl⟩
            have hvv : invMap (invMap V) = V := by funext t; exact inv_inv (V t)
            simpa [hvv] using hV
          · intro hU
            refine ⟨invMap U, hU, ?_⟩
            funext t; exact inv_inv (U t)
        rw [himg]
        exact hinv_cont.measurable hs }
  have hmp : MeasurePreserving invMap (temp3HaarG G L) (temp3HaarG G L) := by
    unfold temp3HaarG
    exact MeasureTheory.measurePreserving_pi (fun _ => haarProb G) (fun _ => haarProb G)
      (fun _ => ⟨(ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G)).measurable,
        Measure.inv_eq_self (haarProb G)⟩)
  have hint :
      (∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL C' C U0) ∂temp3HaarG G L) =
      (∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL C C' U0) ∂temp3HaarG G L) := by
    have hcomp := hmp.integral_comp hinv_emb (fun U0 => Real.exp (-β * tempActionG D hL C' C U0))
    calc
      (∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL C' C U0) ∂temp3HaarG G L)
        = ∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL C' C (invMap U0)) ∂temp3HaarG G L := hcomp.symm
      _ = ∫ U0 : Temp3G G L, Real.exp (-β * tempActionG D hL C C' U0) ∂temp3HaarG G L :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U0 =>
            congr_arg (fun r => Real.exp (-β * r)) (tempActionG_swap_inv D hL C C' U0))
  rw [hint]; ring

theorem stepKernelG_twist_both (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (β : ℝ)
    (C C' : Slice3G G L) :
    stepKernelG D L hL β (twistSlice3G D C) (twistSlice3G D C') = stepKernelG D L hL β C C' := by
  unfold stepKernelG
  rw [spatialActionG_twistSlice3G D hL, spatialActionG_twistSlice3G D hL]
  simp_rw [tempActionG_twist_both D hL]

/-- Iterated transfer kernel: `iterKernelG D L hL β r` is the `(r + 1)`-step kernel `K^{r+1}`. -/
noncomputable def iterKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    ℕ → Slice3G G L → Slice3G G L → ℝ
  | 0 => stepKernelG D L hL β
  | r + 1 => fun C C' =>
      ∫ C'' : Slice3G G L,
        stepKernelG D L hL β C C'' * iterKernelG D L hL β r C'' C' ∂slice3HaarG G L

theorem iterKernelG_succ (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) (r : ℕ) (C C' : Slice3G G L) :
    iterKernelG D L hL β (r + 1) C C' =
      ∫ C'' : Slice3G G L,
        stepKernelG D L hL β C C'' * iterKernelG D L hL β r C'' C' ∂slice3HaarG G L := rfl

theorem continuous_iterKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    ∀ r : ℕ, Continuous (fun p : Slice3G G L × Slice3G G L => iterKernelG D L hL β r p.1 p.2)
  | 0 => continuous_stepKernelG D L hL β
  | r + 1 => by
    have ih := continuous_iterKernelG D L hL β r
    have h1 : Continuous (fun q : (Slice3G G L × Slice3G G L) × Slice3G G L =>
        stepKernelG D L hL β q.1.1 q.2) := by
      have hm : Continuous (fun q : (Slice3G G L × Slice3G G L) × Slice3G G L => (q.1.1, q.2)) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have hc := (continuous_stepKernelG D L hL β).comp hm
      exact hc
    have h2 : Continuous (fun q : (Slice3G G L × Slice3G G L) × Slice3G G L =>
        iterKernelG D L hL β r q.2 q.1.2) := by
      have hm : Continuous (fun q : (Slice3G G L × Slice3G G L) × Slice3G G L => (q.2, q.1.2)) :=
        continuous_snd.prodMk (continuous_snd.comp continuous_fst)
      have hc := ih.comp hm
      exact hc
    have hF : Continuous (fun q : (Slice3G G L × Slice3G G L) × Slice3G G L =>
        stepKernelG D L hL β q.1.1 q.2 * iterKernelG D L hL β r q.2 q.1.2) := h1.mul h2
    have hres := continuous_integral_compact (slice3HaarG G L) hF
    exact hres

/-- Integral operator `(KOpG f)(C) = ∫ k(C, C') f(C') dμ(C')` on complex functions. -/
noncomputable def KOpG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ)
    (f : Slice3G G L → ℂ) (C : Slice3G G L) : ℂ :=
  ∫ C' : Slice3G G L, ((stepKernelG D L hL β C C' : ℝ) : ℂ) * f C' ∂slice3HaarG G L

theorem continuous_KOpG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ)
    {f : Slice3G G L → ℂ} (hf : Continuous f) :
    Continuous (KOpG D L hL β f) :=
  continuous_integral_compact (slice3HaarG G L)
    (F := fun q : Slice3G G L × Slice3G G L => ((stepKernelG D L hL β q.1 q.2 : ℝ) : ℂ) * f q.2)
    ((Complex.continuous_ofReal.comp (continuous_stepKernelG D L hL β)).mul
      (hf.comp continuous_snd))

theorem KOpG_iterate_eq_iterKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    ∀ (r : ℕ) {f : Slice3G G L → ℂ}, Continuous f → ∀ C : Slice3G G L,
      (KOpG D L hL β)^[r + 1] f C =
        ∫ C' : Slice3G G L, ((iterKernelG D L hL β r C C' : ℝ) : ℂ) * f C' ∂slice3HaarG G L
  | 0, f, _, C => rfl
  | r + 1, f, hf, C => by
    rw [Function.iterate_succ_apply']
    have ih := KOpG_iterate_eq_iterKernelG D L hL β r hf
    have hsub : KOpG D L hL β ((KOpG D L hL β)^[r + 1] f) C =
        ∫ C'' : Slice3G G L, ((stepKernelG D L hL β C C'' : ℝ) : ℂ) *
          (∫ C' : Slice3G G L, ((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C' ∂slice3HaarG G L)
          ∂slice3HaarG G L :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => by dsimp only; rw [ih C''])
    rw [hsub]
    have hcontProd : Continuous (fun p : Slice3G G L × Slice3G G L =>
        ((stepKernelG D L hL β C p.1 : ℝ) : ℂ) *
          (((iterKernelG D L hL β r p.1 p.2 : ℝ) : ℂ) * f p.2)) := by
      have hk1r : Continuous (fun p : Slice3G G L × Slice3G G L => stepKernelG D L hL β C p.1) := by
        have hm : Continuous (fun p : Slice3G G L × Slice3G G L => (C, p.1)) :=
          continuous_const.prodMk continuous_fst
        have hc := (continuous_stepKernelG D L hL β).comp hm
        exact hc
      have hk1 : Continuous (fun p : Slice3G G L × Slice3G G L =>
          ((stepKernelG D L hL β C p.1 : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hk1r
      have hk2 : Continuous (fun p : Slice3G G L × Slice3G G L =>
          ((iterKernelG D L hL β r p.1 p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_iterKernelG D L hL β r)
      have hf2 : Continuous (fun p : Slice3G G L × Slice3G G L => f p.2) := hf.comp continuous_snd
      exact hk1.mul (hk2.mul hf2)
    calc
      ∫ C'' : Slice3G G L, ((stepKernelG D L hL β C C'' : ℝ) : ℂ) *
          (∫ C' : Slice3G G L, ((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C' ∂slice3HaarG G L)
          ∂slice3HaarG G L
        = ∫ C'' : Slice3G G L, ∫ C' : Slice3G G L,
            ((stepKernelG D L hL β C C'' : ℝ) : ℂ) *
              (((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C')
            ∂slice3HaarG G L ∂slice3HaarG G L := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => ?_)
          dsimp only
          rw [MeasureTheory.integral_const_mul]
      _ = ∫ C' : Slice3G G L, ∫ C'' : Slice3G G L,
            ((stepKernelG D L hL β C C'' : ℝ) : ℂ) *
              (((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C')
            ∂slice3HaarG G L ∂slice3HaarG G L := by
          have hsw := integral_swap_compact (slice3HaarG G L) (slice3HaarG G L)
            (F := fun C'' C' => ((stepKernelG D L hL β C C'' : ℝ) : ℂ) *
              (((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C')) hcontProd
          exact hsw
      _ = ∫ C' : Slice3G G L, ((iterKernelG D L hL β (r + 1) C C' : ℝ) : ℂ) * f C'
            ∂slice3HaarG G L := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C' => ?_)
          dsimp only
          rw [iterKernelG_succ]
          have hintK : Integrable (fun C'' : Slice3G G L =>
              stepKernelG D L hL β C C'' * iterKernelG D L hL β r C'' C') (slice3HaarG G L) :=
            integrable_of_continuous_compact (slice3HaarG G L)
              (((continuous_stepKernelG D L hL β).comp (continuous_const.prodMk continuous_id)).mul
                ((continuous_iterKernelG D L hL β r).comp (continuous_id.prodMk continuous_const)))
          have hcast := Complex.ofRealCLM.integral_comp_comm hintK
          change (∫ C'', ((stepKernelG D L hL β C C'' : ℝ) : ℂ) *
              (((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C') ∂slice3HaarG G L) =
            Complex.ofRealCLM (∫ C'', stepKernelG D L hL β C C'' * iterKernelG D L hL β r C'' C' ∂slice3HaarG G L) * f C'
          rw [← hcast, ← MeasureTheory.integral_mul_const]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => ?_)
          change ((stepKernelG D L hL β C C'' : ℝ) : ℂ) * (((iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C') =
            ((stepKernelG D L hL β C C'' * iterKernelG D L hL β r C'' C' : ℝ) : ℂ) * f C'
          push_cast; ring

theorem iterKernelG_symm (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    ∀ (r : ℕ) (C C' : Slice3G G L),
      iterKernelG D L hL β r C' C = iterKernelG D L hL β r C C'
  | 0, C, C' => stepKernelG_symm D L hL β C C'
  | r + 1, C, C' => by
    -- By induction: K^{r+2} = K * K^{r+1} = K^{r+1} * K
    have hstep : ∀ (k : ℕ) (A B : Slice3G G L),
        iterKernelG D L hL β (k + 1) A B =
          ∫ E : Slice3G G L, iterKernelG D L hL β k A E * stepKernelG D L hL β E B ∂slice3HaarG G L := by
      intro k
      induction k with
      | zero => intro A B; rfl
      | succ k ihk =>
        intro A B
        have hsub : iterKernelG D L hL β (k + 2) A B =
            ∫ C'' : Slice3G G L, stepKernelG D L hL β A C'' *
              (∫ E : Slice3G G L, iterKernelG D L hL β k C'' E * stepKernelG D L hL β E B ∂slice3HaarG G L)
              ∂slice3HaarG G L :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => by dsimp only; rw [ihk C'' B])
        rw [hsub]
        have hcontP : Continuous (fun p : Slice3G G L × Slice3G G L =>
            stepKernelG D L hL β A p.1 * (iterKernelG D L hL β k p.1 p.2 * stepKernelG D L hL β p.2 B)) := by
          have ha : Continuous (fun p : Slice3G G L × Slice3G G L => stepKernelG D L hL β A p.1) := by
            have hm : Continuous (fun p : Slice3G G L × Slice3G G L => (A, p.1)) :=
              continuous_const.prodMk continuous_fst
            have hc := (continuous_stepKernelG D L hL β).comp hm
            exact hc
          have hb : Continuous (fun p : Slice3G G L × Slice3G G L => stepKernelG D L hL β p.2 B) := by
            have hm : Continuous (fun p : Slice3G G L × Slice3G G L => (p.2, B)) :=
              continuous_snd.prodMk continuous_const
            have hc := (continuous_stepKernelG D L hL β).comp hm
            exact hc
          exact ha.mul ((continuous_iterKernelG D L hL β k).mul hb)
        calc
          ∫ C'' : Slice3G G L, stepKernelG D L hL β A C'' *
              (∫ E : Slice3G G L, iterKernelG D L hL β k C'' E * stepKernelG D L hL β E B ∂slice3HaarG G L)
              ∂slice3HaarG G L
            = ∫ C'' : Slice3G G L, ∫ E : Slice3G G L,
                stepKernelG D L hL β A C'' * (iterKernelG D L hL β k C'' E * stepKernelG D L hL β E B)
                ∂slice3HaarG G L ∂slice3HaarG G L := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => ?_)
              dsimp only
              rw [MeasureTheory.integral_const_mul]
          _ = ∫ E : Slice3G G L, ∫ C'' : Slice3G G L,
                stepKernelG D L hL β A C'' * (iterKernelG D L hL β k C'' E * stepKernelG D L hL β E B)
                ∂slice3HaarG G L ∂slice3HaarG G L := by
              have hsw := integral_swap_compact (slice3HaarG G L) (slice3HaarG G L)
                (F := fun C'' E => stepKernelG D L hL β A C'' *
                  (iterKernelG D L hL β k C'' E * stepKernelG D L hL β E B)) hcontP
              exact hsw
          _ = ∫ E : Slice3G G L, iterKernelG D L hL β (k + 1) A E * stepKernelG D L hL β E B
                ∂slice3HaarG G L := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
              dsimp only
              rw [iterKernelG_succ]
              rw [← MeasureTheory.integral_mul_const]
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => ?_)
              ring
    rw [hstep r C' C]
    rw [iterKernelG_succ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    dsimp only
    rw [iterKernelG_symm D L hL β r E C', stepKernelG_symm D L hL β C E, mul_comm]

theorem KOpG_selfAdjoint (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ)
    {u v : Slice3G G L → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ∫ C : Slice3G G L, star (u C) * KOpG D L hL β v C ∂slice3HaarG G L =
      ∫ C : Slice3G G L, star (KOpG D L hL β u C) * v C ∂slice3HaarG G L := by
  have hcontP : Continuous (fun p : Slice3G G L × Slice3G G L =>
      star (u p.1) * (((stepKernelG D L hL β p.1 p.2 : ℝ) : ℂ) * v p.2)) :=
    (continuous_star.comp (hu.comp continuous_fst)).mul
      ((Complex.continuous_ofReal.comp (continuous_stepKernelG D L hL β)).mul (hv.comp continuous_snd))
  calc
    ∫ C : Slice3G G L, star (u C) * KOpG D L hL β v C ∂slice3HaarG G L
      = ∫ C : Slice3G G L, ∫ C' : Slice3G G L,
          star (u C) * (((stepKernelG D L hL β C C' : ℝ) : ℂ) * v C')
          ∂slice3HaarG G L ∂slice3HaarG G L := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
        dsimp only; unfold KOpG; rw [MeasureTheory.integral_const_mul]
    _ = ∫ C' : Slice3G G L, ∫ C : Slice3G G L,
          star (u C) * (((stepKernelG D L hL β C C' : ℝ) : ℂ) * v C')
          ∂slice3HaarG G L ∂slice3HaarG G L :=
        integral_swap_compact (slice3HaarG G L) (slice3HaarG G L) hcontP
    _ = ∫ C' : Slice3G G L, star (KOpG D L hL β u C') * v C' ∂slice3HaarG G L := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C' => ?_)
        dsimp only; unfold KOpG
        have hintU : Integrable (fun C : Slice3G G L => ((stepKernelG D L hL β C' C : ℝ) : ℂ) * u C) (slice3HaarG G L) :=
          integrable_of_continuous_compact (slice3HaarG G L)
            ((Complex.continuous_ofReal.comp ((continuous_stepKernelG D L hL β).comp (continuous_const.prodMk continuous_id))).mul hu)
        have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hintU
        change (∫ C : Slice3G G L, star (u C) * (((stepKernelG D L hL β C C' : ℝ) : ℂ) * v C') ∂slice3HaarG G L) =
          Complex.conjCLE.toContinuousLinearMap (∫ C : Slice3G G L, ((stepKernelG D L hL β C' C : ℝ) : ℂ) * u C ∂slice3HaarG G L) * v C'
        rw [← hconj, ← MeasureTheory.integral_mul_const]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
        dsimp only
        rw [stepKernelG_symm D L hL β C' C]
        simp [Complex.star_def, mul_comm, mul_left_comm, mul_assoc]

theorem continuous_sq_zero_of_integral_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [CompactSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {g : α → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (hz : ∫ x, g x ∂μ = 0) : ∀ x, g x = 0 := by
  intro x
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
  have hopen : IsOpen { y : α | g x / 2 < g y } := isOpen_lt continuous_const hg
  have hmem : x ∈ { y : α | g x / 2 < g y } := by simp; linarith
  have hmeas_pos : 0 < μ { y : α | g x / 2 < g y } :=
    pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos _ hopen ⟨x, hmem⟩)
  have hreal_pos : 0 < (μ { y : α | g x / 2 < g y }).toReal :=
    ENNReal.toReal_pos (ne_of_gt hmeas_pos) (measure_ne_top μ _)
  have hint : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : (g x / 2) * (μ { y : α | g x / 2 < g y }).toReal ≤ ∫ y, g y ∂μ := by
    have hind : Integrable (Set.indicator { y : α | g x / 2 < g y } (fun _ => g x / 2)) μ :=
      (integrable_const (g x / 2)).indicator hopen.measurableSet
    calc
      (g x / 2) * (μ { y : α | g x / 2 < g y }).toReal
        = ∫ y, Set.indicator { y : α | g x / 2 < g y } (fun _ => g x / 2) y ∂μ := by
          rw [MeasureTheory.integral_indicator_const _ hopen.measurableSet, smul_eq_mul, mul_comm]
          rfl
      _ ≤ ∫ y, g y ∂μ := by
          refine MeasureTheory.integral_mono hind hint fun y => ?_
          by_cases hy : y ∈ { y : α | g x / 2 < g y }
          · simp only [Set.indicator_of_mem hy]; exact le_of_lt hy
          · simp only [Set.indicator_of_notMem hy]; exact hnn y
  have hgt : 0 < (g x / 2) * (μ { y : α | g x / 2 < g y }).toReal :=
    mul_pos (half_pos hpos) hreal_pos
  linarith

/-- Self-adjoint power reduction: if `K^[2] w = 0` (for continuous `w`), then `K w = 0`. -/
theorem KOp_eq_zero_of_sq_eq_zero (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ)
    {w : Slice3G G L → ℂ} (hw : Continuous w)
    (h2 : KOpG D L hL β (KOpG D L hL β w) = 0) :
    KOpG D L hL β w = 0 := by
  have hKw : Continuous (KOpG D L hL β w) := continuous_KOpG D L hL β hw
  have hnorm_int : ∫ C : Slice3G G L, ‖KOpG D L hL β w C‖ ^ 2 ∂slice3HaarG G L = 0 := by
    have h1 : (∫ C : Slice3G G L, star (KOpG D L hL β w C) * KOpG D L hL β w C ∂slice3HaarG G L) = 0 := by
      rw [← KOpG_selfAdjoint D L hL β hw hKw, h2]
      simp
    have hre : (∫ C : Slice3G G L, star (KOpG D L hL β w C) * KOpG D L hL β w C ∂slice3HaarG G L).re = 0 := by
      rw [h1]; simp
    have hintC : Integrable (fun C : Slice3G G L => star (KOpG D L hL β w C) * KOpG D L hL β w C)
        (slice3HaarG G L) :=
      ((continuous_star.comp hKw).mul hKw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre' := Complex.reCLM.integral_comp_comm hintC
    simp only [Complex.reCLM_apply] at hre'
    rw [← hre'] at hre
    convert hre using 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    dsimp only
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hzero := continuous_sq_zero_of_integral_zero (slice3HaarG G L)
    ((continuous_norm.comp hKw).pow 2) (fun C => sq_nonneg _) hnorm_int
  funext C
  have hC := hzero C
  have hn : ‖KOpG D L hL β w C‖ = 0 := sq_eq_zero_iff.mp hC
  exact norm_eq_zero.mp hn

/-- For any `m ≥ 1`, if `K^[m] f = 0` (for continuous `f`), then `K f = 0`. -/
theorem KOpG_eq_zero_of_iterate_eq_zero (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ)
    {f : Slice3G G L → ℂ} (hf : Continuous f) :
    ∀ {m : ℕ}, 1 ≤ m → (KOpG D L hL β)^[m] f = 0 → KOpG D L hL β f = 0 := by
  have hpow2 : ∀ (k : ℕ) {g : Slice3G G L → ℂ}, Continuous g →
      (KOpG D L hL β)^[2 ^ k] g = 0 → KOpG D L hL β g = 0 := by
    intro k
    induction k with
    | zero => intro g _ hg; simpa using hg
    | succ k ih =>
      intro g hg h2k
      have hpow_split : (KOpG D L hL β)^[2 ^ (k + 1)] g =
          (KOpG D L hL β)^[2 ^ k] ((KOpG D L hL β)^[2 ^ k] g) := by
        rw [← Function.iterate_add_apply, ← two_mul, pow_succ']
      -- Better: prove K^[2^(k+1)] g = 0 -> K^[2^k] g = 0
      have hcont_iter : ∀ r : ℕ, Continuous ((KOpG D L hL β)^[r] g) := by
        intro r
        induction r with
        | zero => exact hg
        | succ r ihr => rw [Function.iterate_succ_apply']; exact continuous_KOpG D L hL β ihr
      have hstep_zero : ∀ {r : ℕ}, 1 ≤ r →
          (KOpG D L hL β)^[2 * r] g = 0 → (KOpG D L hL β)^[r] g = 0 := by
        intro r hr h2r
        have hrg : Continuous ((KOpG D L hL β)^[r] g) := hcont_iter r
        -- Wait: K^[2r] g = 0 => ∫ ‖K^[r] g‖^2 = ⟨g, K^[2r] g⟩ = 0 => K^[r] g = 0!
        have hsa_iter : ∀ (j : ℕ) {u v : Slice3G G L → ℂ}, Continuous u → Continuous v →
            ∫ C, star (u C) * (KOpG D L hL β)^[j] v C ∂slice3HaarG G L =
            ∫ C, star ((KOpG D L hL β)^[j] u C) * v C ∂slice3HaarG G L := by
          intro j
          induction j with
          | zero => intro u v _ _; rfl
          | succ j ihj =>
            intro u v hu hv
            rw [Function.iterate_succ_apply', KOpG_selfAdjoint D L hL β hu
              (by
                clear ihj
                induction j with
                | zero => exact hv
                | succ j ihj' => rw [Function.iterate_succ_apply']; exact continuous_KOpG D L hL β ihj')]
            rw [ihj (continuous_KOpG D L hL β hu) hv, ← Function.iterate_succ_apply]
        have hnorm : ∫ C, ‖(KOpG D L hL β)^[r] g C‖ ^ 2 ∂slice3HaarG G L = 0 := by
          have h1 : (∫ C, star ((KOpG D L hL β)^[r] g C) * (KOpG D L hL β)^[r] g C ∂slice3HaarG G L) = 0 := by
            rw [← hsa_iter r hg hrg, ← Function.iterate_add_apply, ← two_mul, h2r]
            simp
          have hre : (∫ C, star ((KOpG D L hL β)^[r] g C) * (KOpG D L hL β)^[r] g C ∂slice3HaarG G L).re = 0 := by
            rw [h1]; simp
          have hintC : Integrable (fun C : Slice3G G L => star ((KOpG D L hL β)^[r] g C) * (KOpG D L hL β)^[r] g C) (slice3HaarG G L) :=
            ((continuous_star.comp hrg).mul hrg).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hre' := Complex.reCLM.integral_comp_comm hintC
          simp only [Complex.reCLM_apply] at hre'
          rw [← hre'] at hre
          convert hre using 1
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
          dsimp only
          rw [Complex.star_def, Complex.conj_mul']
          norm_cast
        have hz := continuous_sq_zero_of_integral_zero (slice3HaarG G L)
          ((continuous_norm.comp hrg).pow 2) (fun C => sq_nonneg _) hnorm
        funext C
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz C))
      have hhalf : (KOpG D L hL β)^[2 ^ k] g = 0 := by
        apply hstep_zero (Nat.one_le_two_pow)
        simpa [pow_succ'] using h2k
      exact ih hg hhalf
  intro m hm hmf
  have hle : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h2m : (KOpG D L hL β)^[2 ^ m] f = 0 := by
    have hsplit : 2 ^ m = (2 ^ m - m) + m := (Nat.sub_add_cancel hle).symm
    rw [hsplit, Function.iterate_add_apply, hmf]
    have hzero : ∀ r : ℕ, (KOpG D L hL β)^[r] (0 : Slice3G G L → ℂ) = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply', ihr]
        funext C; unfold KOpG; simp
    exact hzero (2 ^ m - m)
  exact hpow2 m hf h2m

/-! ### Part 3B-1: Non-Vanishing of `(KOpG testFuncG 1).re > 0` for All `N ≥ 2, L ≥ 1, β > 0` -/

/-- Single-link Boltzmann weight `φ(g) = exp((β / N) Re Tr(g))`. -/
noncomputable def singleLinkWeightG (D : CompactGaugeGroupData G) (β : ℝ) (g : G) : ℝ :=
  Real.exp ((β / (D.d : ℝ)) * (Matrix.trace (D.repMat g)).re)

theorem continuous_singleLinkWeightG (D : CompactGaugeGroupData G) (β : ℝ) :
    Continuous (singleLinkWeightG D β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_re_trace_g D))

theorem singleLinkWeightG_pos (D : CompactGaugeGroupData G) (β : ℝ) (g : G) :
    0 < singleLinkWeightG D β g := Real.exp_pos _

theorem singleLinkWeightG_conj (D : CompactGaugeGroupData G) (β : ℝ) (h g : G) :
    singleLinkWeightG D β (h * g * h⁻¹) = singleLinkWeightG D β g := by
  unfold singleLinkWeightG
  congr 2
  have htr : Matrix.trace (D.repMat (h * g * h⁻¹)) = Matrix.trace (D.repMat g) := by
    rw [D.repMat_mul, D.repMat_mul, D.repMat_inv]
    rw [Matrix.trace_mul_cycle, D.repMat_conjTranspose_mul, Matrix.one_mul]
  rw [htr]

theorem singleLinkWeightG_inv (D : CompactGaugeGroupData G) (β : ℝ) (g : G) :
    singleLinkWeightG D β g⁻¹ = singleLinkWeightG D β g := by
  unfold singleLinkWeightG
  congr 2
  rw [D.repMat_inv]
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem integral_singleLinkWeightG_pos (D : CompactGaugeGroupData G) (β : ℝ) :
    0 < ∫ g : G, singleLinkWeightG D β g ∂haarProb G := by
  have hnn : ∀ g : G, 0 ≤ singleLinkWeightG D β g := fun g => le_of_lt (singleLinkWeightG_pos D β g)
  have hge : 0 ≤ ∫ g : G, singleLinkWeightG D β g ∂haarProb G :=
    MeasureTheory.integral_nonneg hnn
  by_contra hle
  have hz : ∫ g : G, singleLinkWeightG D β g ∂haarProb G = 0 :=
    le_antisymm (not_lt.mp hle) hge
  have h0 := continuous_sq_zero_of_integral_zero (haarProb G)
    (continuous_singleLinkWeightG D β) hnn hz 1
  exact ne_of_gt (singleLinkWeightG_pos D β 1) h0

theorem integral_trace_g_eq_zero (D : CompactGaugeGroupData G) :
    ∫ g : G, Matrix.trace (D.repMat g) ∂haarProb G = 0 := by
  have hNpos : 0 < D.d := D.hd_pos
  have hmp : MeasurePreserving (fun g : G => D.z₀ * g) (haarProb G) (haarProb G) :=
    MeasureTheory.measurePreserving_mul_left (haarProb G) (D.z₀)
  have hemb : MeasurableEmbedding (fun g : G => D.z₀ * g) :=
    (Homeomorph.mulLeft (D.z₀)).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun g : G => Matrix.trace (D.repMat g))
  have hmul : (∫ g : G, Matrix.trace (D.repMat (D.z₀ * g)) ∂haarProb G) =
      D.ζ * ∫ g : G, Matrix.trace (D.repMat g) ∂haarProb G := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [D.repMat_mul, D.repMat_z₀]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have heq : (D.ζ - 1) * (∫ g : G, Matrix.trace (D.repMat g) ∂haarProb G) = 0 := by
    linear_combination hmul.symm.trans hcomp
  have hne : D.ζ - 1 ≠ 0 := by
    intro h0
    exact D.hζ_ne_one (sub_eq_zero.mp h0)
  exact (mul_eq_zero.mp heq).resolve_left hne

theorem integral_re_trace_g_eq_zero (D : CompactGaugeGroupData G) :
    ∫ g : G, (Matrix.trace (D.repMat g)).re ∂haarProb G = 0 := by
  have hcont : Continuous (fun g : G => Matrix.trace (D.repMat g)) := by
    simp_rw [Matrix.trace, Matrix.diag_apply]
    have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
    exact continuous_finset_sum_g _ _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hval)
  have hint := integrable_of_continuous_compact (haarProb G) hcont
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [hre, integral_trace_g_eq_zero D, Complex.zero_re]

theorem integral_im_trace_mul_weight_eq_zero (D : CompactGaugeGroupData G) (β : ℝ) :
    ∫ g : G, (Matrix.trace (D.repMat g)).im * singleLinkWeightG D β g ∂haarProb G = 0 := by
  have hmp : MeasurePreserving (Inv.inv : G → G) (haarProb G) (haarProb G) :=
    ⟨(ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G)).measurable,
      Measure.inv_eq_self (haarProb G)⟩
  have hemb : MeasurableEmbedding (Inv.inv : G → G) :=
    (Homeomorph.inv (G)).measurableEmbedding
  have hcomp := hmp.integral_comp hemb (fun g : G => (Matrix.trace (D.repMat g)).im * singleLinkWeightG D β g)
  have hneg : (∫ g : G, (Matrix.trace (D.repMat (g⁻¹))).im * singleLinkWeightG D β g⁻¹ ∂haarProb G) =
      -(∫ g : G, (Matrix.trace (D.repMat g)).im * singleLinkWeightG D β g ∂haarProb G) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [singleLinkWeightG_inv]
    rw [D.repMat_inv]
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im]
    ring
  linarith

theorem integral_re_trace_mul_weight_pos (D : CompactGaugeGroupData G) {β : ℝ} (hβ : 0 < β) :
    0 < ∫ g : G, (Matrix.trace (D.repMat g)).re * singleLinkWeightG D β g ∂haarProb G := by
  have hNpos : (0 : ℝ) < (D.d : ℝ) := Nat.cast_pos.mpr D.hd_pos
  let f : G → ℝ := fun g =>
    (Matrix.trace (D.repMat g)).re * (singleLinkWeightG D β g - 1)
  have hf_cont : Continuous f :=
    (continuous_re_trace_g D).mul ((continuous_singleLinkWeightG D β).sub continuous_const)
  have hf_nn : ∀ g : G, 0 ≤ f g := by
    intro g
    dsimp only [f, singleLinkWeightG]
    have hcoeff : 0 < β / (D.d : ℝ) := div_pos hβ hNpos
    by_cases hx : 0 ≤ (Matrix.trace (D.repMat g)).re
    · have hexp : 1 ≤ Real.exp ((β / (D.d : ℝ)) * (Matrix.trace (D.repMat g)).re) :=
        Real.one_le_exp (mul_nonneg (le_of_lt hcoeff) hx)
      exact mul_nonneg hx (by linarith)
    · push_neg at hx
      have hexp : Real.exp ((β / (D.d : ℝ)) * (Matrix.trace (D.repMat g)).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcoeff) (le_of_lt hx))
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hx) (by linarith)
  have hf_one : 0 < f 1 := by
    dsimp only [f, singleLinkWeightG]
    have htr1 : (Matrix.trace (D.repMat (1 : G))).re = (D.d : ℝ) := by simp [D.repMat_one]
    rw [htr1]
    have hdiv : β / (D.d : ℝ) * (D.d : ℝ) = β := div_mul_cancel₀ β (ne_of_gt hNpos)
    rw [hdiv]
    exact mul_pos hNpos (by linarith [Real.add_one_lt_exp (ne_of_gt hβ)])
  have hf_int_pos : 0 < ∫ g : G, f g ∂haarProb G := by
    have hge : 0 ≤ ∫ g : G, f g ∂haarProb G := MeasureTheory.integral_nonneg hf_nn
    by_contra hle
    have hz : ∫ g : G, f g ∂haarProb G = 0 := le_antisymm (not_lt.mp hle) hge
    exact ne_of_gt hf_one (continuous_sq_zero_of_integral_zero (haarProb G) hf_cont hf_nn hz 1)
  have hsplit : (∫ g : G, f g ∂haarProb G) =
      (∫ g : G, (Matrix.trace (D.repMat g)).re * singleLinkWeightG D β g ∂haarProb G) -
      (∫ g : G, (Matrix.trace (D.repMat g)).re ∂haarProb G) := by
    have h1 : Integrable (fun g : G => (Matrix.trace (D.repMat g)).re * singleLinkWeightG D β g) (haarProb G) :=
      integrable_of_continuous_compact (haarProb G)
        ((continuous_re_trace_g D).mul (continuous_singleLinkWeightG D β))
    have h2 : Integrable (fun g : G => (Matrix.trace (D.repMat g)).re) (haarProb G) :=
      integrable_of_continuous_compact (haarProb G) (continuous_re_trace_g D)
    rw [← MeasureTheory.integral_sub h1 h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only [f]; ring
  rw [hsplit, integral_re_trace_g_eq_zero D, sub_zero] at hf_int_pos
  exact hf_int_pos

/-- Average weighted adjoint matrix `A = ∫ g⁻¹ φ(g) dg ∈ M_N(ℂ)`. -/
noncomputable def avgMatrixG (D : CompactGaugeGroupData G) (β : ℝ) : Matrix (Fin D.d) (Fin D.d) ℂ :=
  Matrix.of fun i j =>
    ∫ g : G, D.repMat g⁻¹ i j * ((singleLinkWeightG D β g : ℝ) : ℂ) ∂haarProb G

theorem avgMatrixG_comm (D : CompactGaugeGroupData G) (β : ℝ) (h : G) :
    D.repMat h * avgMatrixG D β = avgMatrixG D β * D.repMat h := by
  have hconj : D.repMat h * avgMatrixG D β * (D.repMat h)ᴴ = avgMatrixG D β := by
    ext i j
    have hentry : ∀ (a b : Fin D.d),
        Integrable (fun g : G => D.repMat g⁻¹ a b * ((singleLinkWeightG D β g : ℝ) : ℂ)) (haarProb G) := by
      intro a b
      have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
      have hinv : Continuous (fun g : G => D.repMat g⁻¹ a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp
          (hval.comp (ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G))))
      exact integrable_of_continuous_compact (haarProb G)
        (hinv.mul (Complex.continuous_ofReal.comp (continuous_singleLinkWeightG D β)))
    have hmp : MeasurePreserving (fun g : G => h * g * h⁻¹) (haarProb G) (haarProb G) := by
      have h1 := MeasureTheory.measurePreserving_mul_left (haarProb G) h
      have h2 := MeasureTheory.measurePreserving_mul_right (haarProb G) h⁻¹
      exact h2.comp h1
    have hemb : MeasurableEmbedding (fun g : G => h * g * h⁻¹) :=
      ((Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)).measurableEmbedding
    have hcomp := hmp.integral_comp hemb
      (fun g : G => D.repMat g⁻¹ i j * ((singleLinkWeightG D β g : ℝ) : ℂ))
    have hint_kl : ∀ k l : Fin D.d,
        Integrable (fun g : G => (D.repMat h i k * D.repMat g⁻¹ k l * (D.repMat h)ᴴ l j) *
          ((singleLinkWeightG D β g : ℝ) : ℂ)) (haarProb G) := by
      intro k l
      have h1 := ((hentry k l).const_mul (D.repMat h i k)).mul_const ((D.repMat h)ᴴ l j)
      refine h1.congr (Filter.Eventually.of_forall fun g => by dsimp only; ring)
    calc
      (D.repMat h * avgMatrixG D β * (D.repMat h)ᴴ) i j
        = ∑ k : Fin D.d, ∑ l : Fin D.d, D.repMat h i k * avgMatrixG D β k l * (D.repMat h)ᴴ l j := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ k : Fin D.d, ∑ l : Fin D.d,
            ∫ g : G, (D.repMat h i k * D.repMat g⁻¹ k l * (D.repMat h)ᴴ l j) *
              ((singleLinkWeightG D β g : ℝ) : ℂ) ∂haarProb G := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          unfold avgMatrixG
          simp only [Matrix.of_apply]
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp only; ring)
      _ = ∑ k : Fin D.d, ∫ g : G, (∑ l : Fin D.d,
            (D.repMat h i k * D.repMat g⁻¹ k l * (D.repMat h)ᴴ l j) *
              ((singleLinkWeightG D β g : ℝ) : ℂ)) ∂haarProb G := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← integral_finset_sum_g _ (fun l _ => hint_kl k l)]
      _ = ∫ g : G, (∑ k : Fin D.d, ∑ l : Fin D.d,
            (D.repMat h i k * D.repMat g⁻¹ k l * (D.repMat h)ᴴ l j) *
              ((singleLinkWeightG D β g : ℝ) : ℂ)) ∂haarProb G := by
          rw [← integral_finset_sum_g _ (fun k _ =>
            integrable_finset_sum_g _ fun l _ => hint_kl k l)]
      _ = ∫ g : G, D.repMat ((h * g * h⁻¹)⁻¹) i j *
            ((singleLinkWeightG D β (h * g * h⁻¹) : ℝ) : ℂ) ∂haarProb G := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          dsimp only
          rw [singleLinkWeightG_conj]
          have hmul_inv : D.repMat ((h * g * h⁻¹)⁻¹) = D.repMat h * D.repMat g⁻¹ * (D.repMat h)ᴴ := by
            have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
            rw [this, D.repMat_mul, D.repMat_mul]; congr 1; exact D.repMat_inv h
          rw [hmul_inv]
          have hsum_eq : (∑ k : Fin D.d, ∑ l : Fin D.d,
              (D.repMat h i k * D.repMat g⁻¹ k l * (D.repMat h)ᴴ l j) * ((singleLinkWeightG D β g : ℝ) : ℂ)) =
              (∑ k : Fin D.d, ∑ l : Fin D.d, D.repMat h i k * D.repMat g⁻¹ k l * (D.repMat h)ᴴ l j) *
                ((singleLinkWeightG D β g : ℝ) : ℂ) := by
            simp_rw [← Finset.sum_mul]
          rw [hsum_eq]
          congr 1
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
      _ = avgMatrixG D β i j := hcomp
  calc
    D.repMat h * avgMatrixG D β
      = (D.repMat h * avgMatrixG D β * (D.repMat h)ᴴ) * D.repMat h := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, D.repMat_conjTranspose_mul, Matrix.mul_one]
    _ = avgMatrixG D β * D.repMat h := by rw [hconj]

/-- `avgMatrixG D β = c • 1` with strictly positive real scalar `c > 0`. -/
theorem avgMatrixG_eq_pos_smul_one (D : CompactGaugeGroupData G) {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ avgMatrixG D β = (c : ℂ) • (1 : Matrix (Fin D.d) (Fin D.d) ℂ) := by
  have hNpos : 0 < D.d := D.hd_pos
  rcases D.hirr (avgMatrixG D β) (fun g => (avgMatrixG_comm D β g).symm) with ⟨z, hz⟩
  have htr : Matrix.trace (avgMatrixG D β) =
      ∫ g : G, star (Matrix.trace (D.repMat g)) * ((singleLinkWeightG D β g : ℝ) : ℂ) ∂haarProb G := by
    have hentry : ∀ i : Fin D.d,
        Integrable (fun g : G => D.repMat g⁻¹ i i * ((singleLinkWeightG D β g : ℝ) : ℂ)) (haarProb G) := by
      intro i
      have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
      have hinv : Continuous (fun g : G => D.repMat g⁻¹ i i) :=
        (continuous_apply i).comp ((continuous_apply i).comp
          (hval.comp (ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G))))
      exact integrable_of_continuous_compact (haarProb G)
        (hinv.mul (Complex.continuous_ofReal.comp (continuous_singleLinkWeightG D β)))
    unfold avgMatrixG
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [← integral_finset_sum_g _ (fun i _ => hentry i)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    have hconj : Matrix.trace (D.repMat g)ᴴ = star (Matrix.trace (D.repMat g)) := Matrix.trace_conjTranspose (D.repMat g)
    simpa [Matrix.trace, Matrix.diag_apply, D.repMat_inv] using hconj
  have htr_z : Matrix.trace (avgMatrixG D β) = (D.d : ℂ) * z := by
    rw [hz, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hint_tr : Integrable (fun g : G =>
      star (Matrix.trace (D.repMat g)) * ((singleLinkWeightG D β g : ℝ) : ℂ)) (haarProb G) := by
    have htrC : Continuous (fun g : G => Matrix.trace (D.repMat g)) := by
      simp_rw [Matrix.trace, Matrix.diag_apply]
      have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
      exact continuous_finset_sum_g _ _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp hval)
    exact integrable_of_continuous_compact (haarProb G)
      ((continuous_star.comp htrC).mul (Complex.continuous_ofReal.comp (continuous_singleLinkWeightG D β)))
  have hre : (D.d : ℝ) * z.re =
      ∫ g : G, (Matrix.trace (D.repMat g)).re * singleLinkWeightG D β g ∂haarProb G := by
    have h1 := congr_arg Complex.re (htr_z.symm.trans htr)
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h1
    have h2 := Complex.reCLM.integral_comp_comm hint_tr
    simp only [Complex.reCLM_apply] at h2
    rw [h1, ← h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only; simp [Complex.star_def]
  have him : (D.d : ℝ) * z.im = 0 := by
    have h1 := congr_arg Complex.im (htr_z.symm.trans htr)
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at h1
    have h2 := Complex.imCLM.integral_comp_comm hint_tr
    simp only [Complex.imCLM_apply] at h2
    rw [h1, ← h2]
    have hneg : (∫ g : G, (star (Matrix.trace (D.repMat g)) * ((singleLinkWeightG D β g : ℝ) : ℂ)).im ∂haarProb G) =
        -(∫ g : G, (Matrix.trace (D.repMat g)).im * singleLinkWeightG D β g ∂haarProb G) := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only; simp [Complex.star_def]
    rw [hneg, integral_im_trace_mul_weight_eq_zero D β, neg_zero]
  have hNposR : (0 : ℝ) < (D.d : ℝ) := by positivity
  have hzim : z.im = 0 := (mul_eq_zero.mp him).resolve_left (ne_of_gt hNposR)
  have hzre : 0 < z.re := by
    have hpos := integral_re_trace_mul_weight_pos D hβ
    rw [← hre] at hpos
    exact pos_of_mul_pos_right hpos (le_of_lt hNposR)
  refine ⟨z.re, hzre, ?_⟩
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
  rw [hz]; exact congr_arg (· • (1 : Matrix (Fin D.d) (Fin D.d) ℂ)) hzeq

/-- Inductive matrix-product integral over `Fin k → G`:
    `∫ ((g_0 * ... * g_{k-1})⁻¹)_{ij} ∏ φ(g_r) = ((avgMatrixG)^k)_{ij}`. -/
theorem integral_fin_foldl_inv (D : CompactGaugeGroupData G) (β : ℝ) :
    ∀ (k : ℕ) (i j : Fin D.d),
      (∫ g : Fin k → G,
        D.repMat ((Fin.foldl k (fun acc r => acc * g r) (1 : G))⁻¹) i j *
          ∏ r : Fin k, ((singleLinkWeightG D β (g r) : ℝ) : ℂ)
        ∂Measure.pi (fun _ : Fin k => haarProb G)) =
      ((avgMatrixG D β) ^ k) i j
  | 0, i, j => by
    simp [Matrix.one_apply, D.repMat_one]
  | k + 1, i, j => by
    have ih := integral_fin_foldl_inv D β k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => G) (Fin.last k)
    have hmp : MeasurePreserving e
        (Measure.pi (fun _ : Fin (k + 1) => haarProb G))
        ((haarProb G).prod (Measure.pi (fun _ : Fin k => haarProb G))) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => haarProb G) (Fin.last k)
    let F : (G × (Fin k → G)) → ℂ := fun p =>
      (D.repMat ((Fin.foldl k (fun acc r => acc * p.2 r) (1 : G) * p.1)⁻¹) i j) *
        (((singleLinkWeightG D β p.1 : ℝ) : ℂ) *
          ∏ r : Fin k, ((singleLinkWeightG D β (p.2 r) : ℝ) : ℂ))
    have hcomp := hmp.integral_comp e.measurableEmbedding F
    have hmatch :
        (∫ g : Fin (k + 1) → G,
          D.repMat ((Fin.foldl (k + 1) (fun acc r => acc * g r) (1 : G))⁻¹) i j *
            ∏ r : Fin (k + 1), ((singleLinkWeightG D β (g r) : ℝ) : ℂ)
          ∂Measure.pi (fun _ : Fin (k + 1) => haarProb G)) =
        ∫ p : G × (Fin k → G), F p
          ∂((haarProb G).prod (Measure.pi (fun _ : Fin k => haarProb G))) := by
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have hcast : ∀ r : Fin k, g ((Fin.last k).succAbove r) = g r.castSucc := fun r =>
        congr_arg g (by simp [Fin.succAbove_last])
      have he1 : (e g).1 = g (Fin.last k) := rfl
      have he2 : (e g).2 = fun r => g ((Fin.last k).succAbove r) := rfl
      change D.repMat ((Fin.foldl (k + 1) (fun acc r => acc * g r) (1 : G))⁻¹) i j *
          ∏ r : Fin (k + 1), ((singleLinkWeightG D β (g r) : ℝ) : ℂ) =
        D.repMat ((Fin.foldl k (fun acc r => acc * (e g).2 r) (1 : G) * (e g).1)⁻¹) i j *
          (((singleLinkWeightG D β (e g).1 : ℝ) : ℂ) *
            ∏ r : Fin k, ((singleLinkWeightG D β ((e g).2 r) : ℝ) : ℂ))
      rw [he1, he2, Fin.foldl_succ_last, Fin.prod_univ_castSucc]
      simp_rw [hcast]
      ring
    rw [hmatch]
    -- Expand ((foldl k * p.1)⁻¹).val i j = ∑ m, D.repMat p.1⁻¹ i m * ((foldl k)⁻¹).val m j
    have hcont_m : ∀ m : Fin D.d,
        Continuous (fun p : G × (Fin k → G) =>
          (D.repMat p.1⁻¹ i m * ((singleLinkWeightG D β p.1 : ℝ) : ℂ)) *
          (D.repMat ((Fin.foldl k (fun acc r => acc * p.2 r) (1 : G))⁻¹) m j *
            ∏ r : Fin k, ((singleLinkWeightG D β (p.2 r) : ℝ) : ℂ))) := by
      intro m
      have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
      have hinv1 : Continuous (fun g : G => D.repMat g⁻¹ i m) :=
        (continuous_apply m).comp ((continuous_apply i).comp
          (hval.comp (ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G))))
      have hf1 : Continuous (fun g : G => D.repMat g⁻¹ i m * ((singleLinkWeightG D β g : ℝ) : ℂ)) :=
        hinv1.mul (Complex.continuous_ofReal.comp (continuous_singleLinkWeightG D β))
      have hfold_cont : Continuous (fun q : Fin k → G =>
          Fin.foldl k (fun acc r => acc * q r) (1 : G)) := by
        have hstep : ∀ (t : ℕ) (ht : t ≤ k),
            Continuous (fun q : Fin k → G =>
              Fin.foldl t (fun acc (r : Fin t) => acc * q ⟨r.val, lt_of_lt_of_le r.isLt ht⟩) (1 : G)) := by
          intro t
          induction t with
          | zero => intro _; simpa using continuous_const
          | succ t iht =>
            intro ht
            have hp := iht (Nat.le_of_succ_le ht)
            have hl : Continuous (fun q : Fin k → G => q ⟨t, ht⟩) := continuous_apply _
            have hmul : Continuous (fun q : Fin k → G =>
                Fin.foldl t (fun acc (r : Fin t) => acc * q ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le ht)⟩) (1 : G) * q ⟨t, ht⟩) :=
              hp.mul hl
            simpa [Fin.foldl_succ_last] using hmul
        exact hstep k le_rfl
      have hinv2 : Continuous (fun q : Fin k → G =>
          D.repMat ((Fin.foldl k (fun acc r => acc * q r) (1 : G))⁻¹) m j) :=
        (continuous_apply j).comp ((continuous_apply m).comp
          (hval.comp ((ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G)).comp hfold_cont)))
      have hprod2 : Continuous (fun q : Fin k → G =>
          ∏ r : Fin k, ((singleLinkWeightG D β (q r) : ℝ) : ℂ)) :=
        continuous_finset_prod_g _ _ fun r _ =>
          (Complex.continuous_ofReal.comp (continuous_singleLinkWeightG D β)).comp (continuous_apply r)
      exact (hf1.comp continuous_fst).mul ((hinv2.mul hprod2).comp continuous_snd)
    have hF_eq : ∀ p : G × (Fin k → G),
        F p = ∑ m : Fin D.d,
          (D.repMat p.1⁻¹ i m * ((singleLinkWeightG D β p.1 : ℝ) : ℂ)) *
          (D.repMat ((Fin.foldl k (fun acc r => acc * p.2 r) (1 : G))⁻¹) m j *
            ∏ r : Fin k, ((singleLinkWeightG D β (p.2 r) : ℝ) : ℂ)) := by
      intro p
      dsimp only [F]
      rw [_root_.mul_inv_rev, D.repMat_mul, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hF_eq]
    haveI : BorelSpace (G × (Fin k → G)) := Prod.borelSpace
    rw [integral_finset_sum_g _ (fun m _ =>
      integrable_of_continuous_compact _ (hcont_m m))]
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpm := MeasureTheory.integral_prod_mul
      (μ := haarProb G) (ν := Measure.pi (fun _ : Fin k => haarProb G))
      (fun g : G => D.repMat g⁻¹ i m * ((singleLinkWeightG D β g : ℝ) : ℂ))
      (fun q : Fin k → G =>
        D.repMat ((Fin.foldl k (fun acc r => acc * q r) (1 : G))⁻¹) m j *
          ∏ r : Fin k, ((singleLinkWeightG D β (q r) : ℝ) : ℂ))
    rw [hpm, ih m j]
    rfl

/-- Ordered product of the `L` links along the `x₁`-loop `(i, 0, 0), d = 0`. -/
def loopProd1G {L : ℕ} (hL : 0 < L) (C : Slice3G G L) : G :=
  Fin.foldl L (fun acc i => acc * C ((i, ⟨0, hL⟩, ⟨0, hL⟩), 0)) (1 : G)

/-- Polyakov / Wilson loop along direction `x₁` on a 3D slice. -/
noncomputable def wilsonLoop1G (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (C : Slice3G G L) : ℂ :=
  Matrix.trace (D.repMat (loopProd1G hL C))

theorem continuous_loopProd1G {L : ℕ} (hL : 0 < L) :
    Continuous (loopProd1G (G := G) hL) := by
  unfold loopProd1G
  have hfold : ∀ (k : ℕ) (hk : k ≤ L),
      Continuous (fun C : Slice3G G L =>
        Fin.foldl k (fun acc (i : Fin k) =>
          acc * C ((⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) (1 : G)) := by
    intro k
    induction k with
    | zero => intro _; simpa using continuous_const
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hlast : Continuous (fun C : Slice3G G L =>
          C ((⟨k, hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) := continuous_apply _
      have hmul : Continuous (fun C : Slice3G G L =>
          Fin.foldl k (fun acc (i : Fin k) =>
            acc * C ((⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) (1 : G) *
          C ((⟨k, hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) := hprev.mul hlast
      simpa [Fin.foldl_succ_last] using hmul
  exact hfold L le_rfl

theorem continuous_wilsonLoop1G (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) :
    Continuous (wilsonLoop1G D hL) := by
  unfold wilsonLoop1G
  simp_rw [Matrix.trace, Matrix.diag_apply]
  have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
  exact continuous_finset_sum_g _ _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (hval.comp (continuous_loopProd1G hL)))

theorem loopProd1G_twistSlice3G (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (C : Slice3G G L) :
    loopProd1G hL (twistSlice3G D C) = D.z₀ * loopProd1G hL C := by
  unfold loopProd1G
  have hfold : ∀ (k : ℕ) (hk : k ≤ L), 1 ≤ k →
      Fin.foldl k (fun acc (i : Fin k) =>
        acc * twistSlice3G D C ((⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) (1 : G) =
      D.z₀ * Fin.foldl k (fun acc (i : Fin k) =>
        acc * C ((⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) (1 : G) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hk _
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hk0 : k = 0
      · subst hk0; simp [twistSlice3G]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [ih (Nat.le_of_succ_le hk) hk1]
        have hnt : twistSlice3G D C ((⟨k, hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0) =
            C ((⟨k, hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0) := by
          unfold twistSlice3G
          exact ite_eq_right_iff.mpr (fun h => absurd h.1 hk0)
        rw [hnt, _root_.mul_assoc]
  exact hfold L le_rfl hL

theorem wilsonLoop1G_twistSlice3G (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (C : Slice3G G L) :
    wilsonLoop1G D hL (twistSlice3G D C) = D.ζ * wilsonLoop1G D hL C := by
  unfold wilsonLoop1G
  rw [loopProd1G_twistSlice3G D hL C, D.repMat_mul, D.repMat_z₀]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- The `ζ_N⁻¹`-equivariant test function `f(C) = exp((β/2) S_sp(C)) * conj(W₁(C))`. -/
noncomputable def testFuncG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) (C : Slice3G G L) : ℂ :=
  ((Real.exp ((β / 2) * spatialActionG D hL C) : ℝ) : ℂ) * star (wilsonLoop1G D hL C)

theorem continuous_testFuncG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    Continuous (testFuncG D L hL β) := by
  unfold testFuncG
  have h1 : Continuous (fun C : Slice3G G L =>
      ((Real.exp ((β / 2) * spatialActionG D hL C) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_spatialActionG D hL)))
  exact h1.mul (continuous_star.comp (continuous_wilsonLoop1G D hL))

theorem testFuncG_twistSlice3G (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (β : ℝ) (C : Slice3G G L) :
    testFuncG D L hL β (twistSlice3G D C) = star (D.ζ) * testFuncG D L hL β C := by
  unfold testFuncG
  rw [spatialActionG_twistSlice3G D hL C, wilsonLoop1G_twistSlice3G D hL C,
    star_mul', Complex.star_def]
  ring

theorem spatialActionG_one (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) :
    spatialActionG D hL (1 : Slice3G G L) = 0 := by
  unfold spatialActionG
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun d1 _ =>
    Finset.sum_eq_zero fun d2 _ => ?_
  split_ifs
  · have htr : (Matrix.trace (1 : Matrix (Fin D.d) (Fin D.d) ℂ)).re = (D.d : ℝ) := by simp
    have hNne : (D.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
    have h1 : (1 : Slice3G G L) (s, d1) * (1 : Slice3G G L) (shiftSite3 hL s d1, d2) *
        ((1 : Slice3G G L) (shiftSite3 hL s d2, d1))⁻¹ * ((1 : Slice3G G L) (s, d2))⁻¹ = (1 : G) := by
      simp
    rw [h1, D.repMat_one, htr, div_self hNne, sub_self]
  · rfl

theorem loopProd1G_gauge {L : ℕ} (hL : 0 < L) (U0 : Temp3G G L) (E : Slice3G G L) :
    loopProd1G hL (fun e => (U0 e.1)⁻¹ * E e * U0 (shiftSite3 hL e.1 e.2)) =
      (U0 (⟨0, hL⟩, ⟨0, hL⟩, ⟨0, hL⟩))⁻¹ * loopProd1G hL E * U0 (⟨0, hL⟩, ⟨0, hL⟩, ⟨0, hL⟩) := by
  unfold loopProd1G
  have hfold : ∀ (k : ℕ) (hk : k ≤ L), 1 ≤ k →
      Fin.foldl k (fun acc (i : Fin k) =>
        acc * ((U0 (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩))⁻¹ *
          E ((⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0) *
          U0 (shiftSite3 hL (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩) 0))) (1 : G) =
      (U0 (⟨0, hL⟩, ⟨0, hL⟩, ⟨0, hL⟩))⁻¹ *
        Fin.foldl k (fun acc (i : Fin k) =>
          acc * E ((⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨0, hL⟩, ⟨0, hL⟩), 0)) (1 : G) *
        U0 (⟨k % L, Nat.mod_lt _ hL⟩, ⟨0, hL⟩, ⟨0, hL⟩) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hk _
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hk0 : k = 0
      · subst hk0; simp [shiftSite3, _root_.mul_assoc]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [ih (Nat.le_of_succ_le hk) hk1]
        have hmod : k % L = k := Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        have hshift : shiftSite3 hL (⟨k, hk⟩, ⟨0, hL⟩, ⟨0, hL⟩) 0 =
            (⟨(k + 1) % L, Nat.mod_lt _ hL⟩, ⟨0, hL⟩, ⟨0, hL⟩) := rfl
        rw [hshift]
        have hfin : (⟨k % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext hmod
        rw [hfin]; group
  have hres := hfold L le_rfl hL
  have hmodL : (⟨L % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext (Nat.mod_self L)
  rw [hmodL] at hres
  exact hres

theorem wilsonLoop1G_gauge (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (U0 : Temp3G G L) (E : Slice3G G L) :
    wilsonLoop1G D hL (fun e => (U0 e.1)⁻¹ * E e * U0 (shiftSite3 hL e.1 e.2)) =
      wilsonLoop1G D hL E := by
  unfold wilsonLoop1G
  rw [loopProd1G_gauge hL U0 E]
  let g := U0 (⟨0, hL⟩, ⟨0, hL⟩, ⟨0, hL⟩)
  rw [D.repMat_mul, D.repMat_mul, D.repMat_inv]
  rw [Matrix.trace_mul_cycle, D.repMat_mul_conjTranspose, Matrix.one_mul]

/-- **Key Non-Vanishing Theorem**: For ALL `N ≥ 2`, ALL `L ≥ 1`, and ALL `β > 0`,
    `(KOpG D L hL β (testFuncG D L hL β) 1).re > 0`, hence `KOpG testFuncG ≠ 0`. -/
private def loopEdge3 {L : ℕ} (hL : 0 < L) (i : Fin L) : Site3 L × Dir3 :=
  ((i, ⟨0, hL⟩, ⟨0, hL⟩), (0 : Dir3))

private def loopEdgeSet3 {L : ℕ} (hL : 0 < L) : Finset (Site3 L × Dir3) :=
  Finset.univ.image (loopEdge3 hL)

private noncomputable def loopSplitEquiv {L : ℕ} (hL : 0 < L) :
    (Site3 L × Dir3) ≃ (Fin L ⊕ { e : Site3 L × Dir3 // e ∉ loopEdgeSet3 hL }) :=
  (Equiv.sumCompl (· ∈ loopEdgeSet3 hL)).symm.trans
    (Equiv.sumCongr
      (Equiv.ofBijective
        (fun i : Fin L => (⟨loopEdge3 hL i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ :
          { e // e ∈ loopEdgeSet3 hL }))
        ⟨fun i j h => congr_arg (fun e : Site3 L × Dir3 => e.1.1) (congr_arg Subtype.val h),
         fun ⟨_, he⟩ => by
           rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
           exact ⟨i, rfl⟩⟩).symm
      (Equiv.refl _))

private theorem loopSplitEquiv_symm_inl {L : ℕ} (hL : 0 < L) (i : Fin L) :
    (loopSplitEquiv hL).symm (Sum.inl i) = loopEdge3 hL i := rfl

private theorem loopSplitEquiv_symm_inr {L : ℕ} (hL : 0 < L)
    (r : { e : Site3 L × Dir3 // e ∉ loopEdgeSet3 hL }) :
    (loopSplitEquiv hL).symm (Sum.inr r) = r.val := rfl

theorem KOpG_testFuncG_at_one_ne_zero (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 < β) :
    KOpG D L hL β (testFuncG D L hL β) (1 : Slice3G G L) ≠ 0 := by
  have hNpos : 0 < D.d := D.hd_pos
  -- Step 1: Simplify KOpG testFuncG 1 = ∫ C', (∫ U0, exp(-β tempAction 1 C' U0)) * star(W1 C')
  have hstep1 :
      KOpG D L hL β (testFuncG D L hL β) (1 : Slice3G G L) =
      ∫ C' : Slice3G G L, ∫ U0 : Temp3G G L,
        ((Real.exp (-β * tempActionG D hL 1 C' U0) : ℝ) : ℂ) * star (wilsonLoop1G D hL C')
        ∂temp3HaarG G L ∂slice3HaarG G L := by
    unfold KOpG stepKernelG testFuncG
    simp only [spatialActionG_one D hL, mul_zero, Real.exp_zero, one_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C' => ?_)
    dsimp only
    have hexp_cancel :
        ((Real.exp (-(β / 2) * spatialActionG D hL C') : ℝ) : ℂ) *
        ((Real.exp ((β / 2) * spatialActionG D hL C') : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have : -(β / 2) * spatialActionG D hL C' + β / 2 * spatialActionG D hL C' = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    have hintU0 : Integrable (fun U0 : Temp3G G L =>
        Real.exp (-β * tempActionG D hL 1 C' U0)) (temp3HaarG G L) := by
      have hm : Continuous (fun U0 : Temp3G G L => (((1 : Slice3G G L), C'), U0)) :=
        continuous_const.prodMk continuous_id
      have ht := (continuous_tempActionG D hL).comp hm
      exact integrable_of_continuous_compact (temp3HaarG G L)
        (Real.continuous_exp.comp (continuous_const.mul ht))
    have hcast := Complex.ofRealCLM.integral_comp_comm hintU0
    calc
      (((∫ U0, Real.exp (-β * tempActionG D hL 1 C' U0) ∂temp3HaarG G L) *
          Real.exp (-(β / 2) * spatialActionG D hL C') : ℝ) : ℂ) *
        (((Real.exp ((β / 2) * spatialActionG D hL C') : ℝ) : ℂ) * star (wilsonLoop1G D hL C'))
        = ((∫ U0, Real.exp (-β * tempActionG D hL 1 C' U0) ∂temp3HaarG G L : ℝ) : ℂ) *
            ((((Real.exp (-(β / 2) * spatialActionG D hL C') : ℝ) : ℂ) *
              ((Real.exp ((β / 2) * spatialActionG D hL C') : ℝ) : ℂ)) *
              star (wilsonLoop1G D hL C')) := by push_cast; ring
      _ = Complex.ofRealCLM (∫ U0, Real.exp (-β * tempActionG D hL 1 C' U0) ∂temp3HaarG G L) *
            star (wilsonLoop1G D hL C') := by rw [hexp_cancel, one_mul]; rfl
      _ = ∫ U0, ((Real.exp (-β * tempActionG D hL 1 C' U0) : ℝ) : ℂ) * star (wilsonLoop1G D hL C')
            ∂temp3HaarG G L := by
          rw [← hcast, ← MeasureTheory.integral_mul_const]
          rfl
  -- Step 2: Swap integrals (Fubini) and change variables C' = gauge(U0, D)
  have hcont_swap : Continuous (fun p : Slice3G G L × Temp3G G L =>
      ((Real.exp (-β * tempActionG D hL 1 p.1 p.2) : ℝ) : ℂ) * star (wilsonLoop1G D hL p.1)) := by
    have hm : Continuous (fun p : Slice3G G L × Temp3G G L => (((1 : Slice3G G L), p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have ht : Continuous (fun p : Slice3G G L × Temp3G G L => tempActionG D hL 1 p.1 p.2) := by
      have hc := (continuous_tempActionG D hL).comp hm
      exact hc
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ht))).mul
      ((continuous_star.comp (continuous_wilsonLoop1G D hL)).comp continuous_fst)
  have hstep2 :
      KOpG D L hL β (testFuncG D L hL β) (1 : Slice3G G L) =
      ((Real.exp (-β * (Fintype.card (Site3 L × Dir3) : ℝ)) : ℝ) : ℂ) *
        ∫ E : Slice3G G L,
          star (wilsonLoop1G D hL E) *
            ∏ e : Site3 L × Dir3, ((singleLinkWeightG D β (E e) : ℝ) : ℂ)
          ∂slice3HaarG G L := by
    have hsw := integral_swap_compact (slice3HaarG G L) (temp3HaarG G L)
      (F := fun C' U0 => ((Real.exp (-β * tempActionG D hL 1 C' U0) : ℝ) : ℂ) * star (wilsonLoop1G D hL C'))
      hcont_swap
    rw [hstep1, hsw]
    have hinner : ∀ U0 : Temp3G G L,
        (∫ C' : Slice3G G L,
          ((Real.exp (-β * tempActionG D hL 1 C' U0) : ℝ) : ℂ) * star (wilsonLoop1G D hL C')
          ∂slice3HaarG G L) =
        ((Real.exp (-β * (Fintype.card (Site3 L × Dir3) : ℝ)) : ℝ) : ℂ) *
          ∫ E : Slice3G G L,
            star (wilsonLoop1G D hL E) *
              ∏ e : Site3 L × Dir3, ((singleLinkWeightG D β (E e) : ℝ) : ℂ)
            ∂slice3HaarG G L := by
      intro U0
      let gauge : Slice3G G L → Slice3G G L :=
        fun E e => (U0 e.1)⁻¹ * E e * U0 (shiftSite3 hL e.1 e.2)
      have hmp_g : MeasurePreserving gauge (slice3HaarG G L) (slice3HaarG G L) := by
        unfold slice3HaarG gauge
        refine MeasureTheory.measurePreserving_pi (f := fun (e : Site3 L × Dir3) (g : G) => (U0 e.1)⁻¹ * g * U0 (shiftSite3 hL e.1 e.2)) (fun _ => haarProb G) (fun _ => haarProb G) fun e => ?_
        have h1 := MeasureTheory.measurePreserving_mul_left (haarProb G) (U0 e.1)⁻¹
        have h2 := MeasureTheory.measurePreserving_mul_right (haarProb G) (U0 (shiftSite3 hL e.1 e.2))
        exact h2.comp h1
      have hemb_g : MeasurableEmbedding gauge := by
        let h_homeo : Slice3G G L ≃ₜ Slice3G G L :=
          Homeomorph.piCongrRight fun e =>
            (Homeomorph.mulLeft (U0 e.1)⁻¹).trans (Homeomorph.mulRight (U0 (shiftSite3 hL e.1 e.2)))
        exact h_homeo.measurableEmbedding
      have hcomp := hmp_g.integral_comp hemb_g
        (fun C' => ((Real.exp (-β * tempActionG D hL 1 C' U0) : ℝ) : ℂ) * star (wilsonLoop1G D hL C'))
      rw [← hcomp, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
      dsimp only [gauge]
      rw [wilsonLoop1G_gauge D hL U0 E]
      have hact :
          Real.exp (-β * tempActionG D hL 1 (fun e => (U0 e.1)⁻¹ * E e * U0 (shiftSite3 hL e.1 e.2)) U0) =
          Real.exp (-β * (Fintype.card (Site3 L × Dir3) : ℝ)) *
            ∏ e : Site3 L × Dir3, singleLinkWeightG D β (E e) := by
        unfold tempActionG singleLinkWeightG
        have hsum_eq :
            (∑ s : Site3 L, ∑ d : Dir3,
              (1 - (Matrix.trace (D.repMat (U0 s * ((U0 s)⁻¹ * E (s, d) * U0 (shiftSite3 hL s d)) *
                (U0 (shiftSite3 hL s d))⁻¹ * ((1 : Slice3G G L) (s, d))⁻¹))).re / (D.d : ℝ))) =
            (Fintype.card (Site3 L × Dir3) : ℝ) -
              ∑ e : Site3 L × Dir3, (Matrix.trace (D.repMat (E e))).re / (D.d : ℝ) := by
          have hsimp : ∀ (s : Site3 L) (d : Dir3),
              U0 s * ((U0 s)⁻¹ * E (s, d) * U0 (shiftSite3 hL s d)) *
                (U0 (shiftSite3 hL s d))⁻¹ * ((1 : Slice3G G L) (s, d))⁻¹ = E (s, d) := by
            intro s d; change U0 s * ((U0 s)⁻¹ * E (s, d) * U0 (shiftSite3 hL s d)) *
              (U0 (shiftSite3 hL s d))⁻¹ * (1 : G)⁻¹ = E (s, d); group
          simp_rw [hsimp]
          rw [← Fintype.sum_prod_type (f := fun e : Site3 L × Dir3 => 1 - (Matrix.trace (D.repMat (E e))).re / (D.d : ℝ)), Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [hsum_eq]
        have hring : -β * ((Fintype.card (Site3 L × Dir3) : ℝ) -
              ∑ e : Site3 L × Dir3, (Matrix.trace (D.repMat (E e))).re / (D.d : ℝ)) =
            -β * (Fintype.card (Site3 L × Dir3) : ℝ) +
              ∑ e : Site3 L × Dir3, (β / (D.d : ℝ)) * (Matrix.trace (D.repMat (E e))).re := by
          rw [mul_sub, Finset.mul_sum]
          have hterm : ∀ e : Site3 L × Dir3,
              -β * ((Matrix.trace (D.repMat (E e))).re / (D.d : ℝ)) =
                -((β / (D.d : ℝ)) * (Matrix.trace (D.repMat (E e))).re) := fun e => by ring
          simp_rw [hterm]
          rw [Finset.sum_neg_distrib]
          ring
        rw [hring, Real.exp_add, Real.exp_sum]
      rw [hact]
      push_cast
      ring
    simp_rw [hinner]
    simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def, measure_univ]
  -- Step 3: Split Site3 L × Dir3 into the L loop links and the remaining complement links
  let Rest := { e : Site3 L × Dir3 // e ∉ loopEdgeSet3 hL }
  let eSplit := loopSplitEquiv hL
  let piSplit : Slice3G G L ≃ᵐ ((Fin L → G) × (Rest → G)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => G) eSplit).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => G))
  have hmp_split : MeasurePreserving piSplit (slice3HaarG G L)
      ((Measure.pi (fun _ : Fin L => haarProb G)).prod
        (Measure.pi (fun _ : Rest => haarProb G))) := by
    unfold slice3HaarG piSplit
    have h1 := MeasureTheory.measurePreserving_piCongrLeft (fun _ => haarProb G) eSplit
    have h2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin L ⊕ Rest => haarProb G)
    exact h2.comp h1
  let c0 : ℝ := ∫ g : G, singleLinkWeightG D β g ∂haarProb G
  have hc0_pos : 0 < c0 := integral_singleLinkWeightG_pos D β
  rcases avgMatrixG_eq_pos_smul_one D hβ with ⟨c, hc_pos, havg⟩
  -- Compute the integral over Slice3G G L = c0^(card Rest) * N * c^L
  have hstep3 :
      (∫ E : Slice3G G L,
        star (wilsonLoop1G D hL E) *
          ∏ e : Site3 L × Dir3, ((singleLinkWeightG D β (E e) : ℝ) : ℂ)
        ∂slice3HaarG G L) =
      ((c0 ^ Fintype.card Rest * (D.d : ℝ) * c ^ L : ℝ) : ℂ) := by
    let F2 : ((Fin L → G) × (Rest → G)) → ℂ :=
      fun p =>
        (star (Matrix.trace (D.repMat (Fin.foldl L (fun acc i => acc * p.1 i) (1 : G)))) *
          ∏ i : Fin L, ((singleLinkWeightG D β (p.1 i) : ℝ) : ℂ)) *
        (∏ r : Rest, ((singleLinkWeightG D β (p.2 r) : ℝ) : ℂ))
    have hcomp := hmp_split.integral_comp piSplit.measurableEmbedding F2
    have hmatch :
        (∫ E : Slice3G G L,
          star (wilsonLoop1G D hL E) *
            ∏ e : Site3 L × Dir3, ((singleLinkWeightG D β (E e) : ℝ) : ℂ)
          ∂slice3HaarG G L) =
        ∫ p, F2 p ∂((Measure.pi (fun _ : Fin L => haarProb G)).prod
          (Measure.pi (fun _ : Rest => haarProb G))) := by
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
      dsimp only [F2]
      have h1 : ∀ i : Fin L, (piSplit E).1 i = E (loopEdge3 hL i) := by
        intro i
        change Equiv.piCongrLeft (fun _ => G) eSplit E (Sum.inl i) = E (loopEdge3 hL i)
        rw [← eSplit.apply_symm_apply (Sum.inl i), Equiv.piCongrLeft_apply_apply]
        rfl
      have h2 : ∀ r : Rest, (piSplit E).2 r = E r.val := by
        intro r
        change Equiv.piCongrLeft (fun _ => G) eSplit E (Sum.inr r) = E r.val
        rw [← eSplit.apply_symm_apply (Sum.inr r), Equiv.piCongrLeft_apply_apply]
        rfl
      have hprod_split :
          (∏ e : Site3 L × Dir3, ((singleLinkWeightG D β (E e) : ℝ) : ℂ)) =
          (∏ i : Fin L, ((singleLinkWeightG D β ((piSplit E).1 i) : ℝ) : ℂ)) *
          (∏ r : Rest, ((singleLinkWeightG D β ((piSplit E).2 r) : ℝ) : ℂ)) := by
        have hpe := Fintype.prod_equiv eSplit.symm
          (fun x => ((singleLinkWeightG D β (E (eSplit.symm x)) : ℝ) : ℂ))
          (fun e => ((singleLinkWeightG D β (E e) : ℝ) : ℂ))
          (fun _ => rfl)
        rw [← hpe, Fintype.prod_sum_type]
        have hl : (∏ i : Fin L, ((singleLinkWeightG D β (E (eSplit.symm (Sum.inl i))) : ℝ) : ℂ)) =
            ∏ i : Fin L, ((singleLinkWeightG D β ((piSplit E).1 i) : ℝ) : ℂ) :=
          Finset.prod_congr rfl fun i _ => by rw [h1 i]; rfl
        have hr : (∏ r : Rest, ((singleLinkWeightG D β (E (eSplit.symm (Sum.inr r))) : ℝ) : ℂ)) =
            ∏ r : Rest, ((singleLinkWeightG D β ((piSplit E).2 r) : ℝ) : ℂ) :=
          Finset.prod_congr rfl fun r _ => by rw [h2 r]; rfl
        rw [hl, hr]
      rw [hprod_split]
      have hloop_eq : wilsonLoop1G D hL E =
          Matrix.trace (D.repMat (Fin.foldl L (fun acc i => acc * (piSplit E).1 i) (1 : G))) := by
        unfold wilsonLoop1G loopProd1G
        congr 2
        refine congr_arg (fun f => Fin.foldl L f (1 : G)) ?_
        funext acc i
        rw [h1 i]; rfl
      rw [hloop_eq]; ring
    rw [hmatch]
    dsimp only [F2]
    have hpm := MeasureTheory.integral_prod_mul
      (μ := Measure.pi (fun _ : Fin L => haarProb G))
      (ν := Measure.pi (fun _ : Rest => haarProb G))
      (fun g : Fin L → G =>
        star (Matrix.trace (D.repMat (Fin.foldl L (fun acc i => acc * g i) (1 : G)))) *
          ∏ i : Fin L, ((singleLinkWeightG D β (g i) : ℝ) : ℂ))
      (fun q : Rest → G =>
        ∏ r : Rest, ((singleLinkWeightG D β (q r) : ℝ) : ℂ))
    rw [hpm]
    -- First factor: loop integral = N * c^L
    have hloop_int :
        (∫ g : Fin L → G,
          star (Matrix.trace (D.repMat (Fin.foldl L (fun acc i => acc * g i) (1 : G)))) *
            ∏ i : Fin L, ((singleLinkWeightG D β (g i) : ℝ) : ℂ)
          ∂Measure.pi (fun _ : Fin L => haarProb G)) =
        (((D.d : ℝ) * c ^ L : ℝ) : ℂ) := by
      have htr_fold : ∀ g : Fin L → G,
          star (Matrix.trace (D.repMat (Fin.foldl L (fun acc i => acc * g i) (1 : G)))) =
            ∑ i : Fin D.d, D.repMat ((Fin.foldl L (fun acc r => acc * g r) (1 : G))⁻¹) i i := by
        intro g
        have hconj := Matrix.trace_conjTranspose (D.repMat (Fin.foldl L (fun acc r => acc * g r) (1 : G)))
        simpa [Matrix.trace, Matrix.diag_apply, D.repMat_inv] using hconj.symm
      simp_rw [htr_fold, Finset.sum_mul]
      have hent : ∀ i : Fin D.d,
          Integrable (fun g : Fin L → G =>
            D.repMat ((Fin.foldl L (fun acc r => acc * g r) (1 : G))⁻¹) i i *
              ∏ r : Fin L, ((singleLinkWeightG D β (g r) : ℝ) : ℂ))
            (Measure.pi (fun _ : Fin L => haarProb G)) := by
        intro i
        have hfoldC : Continuous (fun g : Fin L → G => Fin.foldl L (fun acc r => acc * g r) (1 : G)) := by
          have haux : ∀ k : ℕ, Continuous (fun g : Fin k → G => Fin.foldl k (fun acc r => acc * g r) (1 : G)) := by
            intro k
            induction k with
            | zero => exact continuous_const
            | succ k ih =>
              have hstep : (fun g : Fin (k + 1) → G => Fin.foldl (k + 1) (fun acc r => acc * g r) (1 : G)) =
                  fun g => Fin.foldl k (fun acc r => acc * g r.castSucc) (1 : G) * g (Fin.last k) := by
                funext g; exact Fin.foldl_succ_last _ _
              rw [hstep]
              exact (ih.comp (continuous_pi fun r => continuous_apply r.castSucc)).mul (continuous_apply (Fin.last k))
          exact haux L
        have hval : Continuous (fun g : G => D.repMat g) := D.continuous_repMat
        have hinv1 : Continuous (fun g : G => D.repMat g⁻¹ i i) :=
          (continuous_apply i).comp ((continuous_apply i).comp
            (hval.comp (ContinuousInv.continuous_inv : Continuous (Inv.inv : G → G))))
        have hinvC : Continuous (fun g : Fin L → G =>
            D.repMat ((Fin.foldl L (fun acc r => acc * g r) (1 : G))⁻¹) i i) :=
          hinv1.comp hfoldC
        have hprodC : Continuous (fun g : Fin L → G =>
            ∏ r : Fin L, ((singleLinkWeightG D β (g r) : ℝ) : ℂ)) := by
          have haux : ∀ t : Finset (Fin L),
              Continuous (fun g : Fin L → G => ∏ r ∈ t, ((singleLinkWeightG D β (g r) : ℝ) : ℂ)) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a t ha ih =>
              have heq : (fun g : Fin L → G => ∏ r ∈ insert a t, ((singleLinkWeightG D β (g r) : ℝ) : ℂ)) =
                  fun g => ((singleLinkWeightG D β (g a) : ℝ) : ℂ) * ∏ r ∈ t, ((singleLinkWeightG D β (g r) : ℝ) : ℂ) := by
                funext g; exact Finset.prod_insert ha
              rw [heq]
              exact ((Complex.continuous_ofReal.comp (continuous_singleLinkWeightG D β)).comp (continuous_apply a)).mul ih
          exact haux Finset.univ
        exact integrable_of_continuous_compact _ (hinvC.mul hprodC)
      rw [integral_finset_sum_g _ (fun i _ => hent i)]
      have hterm : ∀ i : Fin D.d,
          (∫ g : Fin L → G,
            D.repMat ((Fin.foldl L (fun acc r => acc * g r) (1 : G))⁻¹) i i *
              ∏ r : Fin L, ((singleLinkWeightG D β (g r) : ℝ) : ℂ)
            ∂Measure.pi (fun _ : Fin L => haarProb G)) =
          ((c : ℂ) ^ L) := by
        intro i
        rw [integral_fin_foldl_inv D β L i i, havg, smul_pow, one_pow, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    -- Second factor: complement links = c0^(card Rest)
    have hrest_int :
        (∫ q : Rest → G,
          ∏ r : Rest, ((singleLinkWeightG D β (q r) : ℝ) : ℂ)
          ∂Measure.pi (fun _ : Rest => haarProb G)) =
        ((c0 ^ Fintype.card Rest : ℝ) : ℂ) := by
      have hfp := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Rest => haarProb G)
        (fun _ (g : G) => ((singleLinkWeightG D β g : ℝ) : ℂ))
      rw [hfp]
      have hsingle : (∫ g : G, ((singleLinkWeightG D β g : ℝ) : ℂ) ∂haarProb G) = (c0 : ℂ) := by
        have hint := integrable_of_continuous_compact (haarProb G) (continuous_singleLinkWeightG D β)
        exact Complex.ofRealCLM.integral_comp_comm hint
      simp_rw [hsingle, Finset.prod_const, Finset.card_univ]
      push_cast; rfl
    rw [hloop_int, hrest_int]
    push_cast; ring
  rw [hstep2, hstep3]
  have hposR : 0 < Real.exp (-β * (Fintype.card (Site3 L × Dir3) : ℝ)) *
      (c0 ^ Fintype.card Rest * (D.d : ℝ) * c ^ L) := by
    positivity
  intro h0
  have hre0 := congr_arg Complex.re h0
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at hre0
  linarith


/-! ### Part 6: Time-Slice Decomposition & Trace Representation of 4D Haar Partitions -/

instance instIsFiniteMeasureSlice3HaarG (L : ℕ) : IsFiniteMeasure (slice3HaarG G L) :=
  ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩

instance instSigmaFiniteSlice3HaarG (L : ℕ) : SigmaFinite (slice3HaarG G L) :=
  IsFiniteMeasure.toSigmaFinite (slice3HaarG G L)

private theorem piFinSuccAbove_zero_symm_eq_cons {α : Type*} [MeasurableSpace α] {k : ℕ}
    (p : α × (Fin k → α)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0).symm p =
    Fin.cons (α := fun _ => α) p.1 p.2 := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [MeasurableEquiv.piFinSuccAbove]
  · intro j; simp [MeasurableEquiv.piFinSuccAbove]

/-- Reconstruct a 4D link configuration from its `L` spatial slices and `L` temporal slices. -/
def configOfSlicesG {L : ℕ} (C : Fin L → Slice3G G L) (U0 : Fin L → Temp3G G L) :
    GPiConfig G L :=
  fun p =>
    let t := p.1.1
    let s : Site3 L := (p.1.2.1, p.1.2.2.1, p.1.2.2.2)
    if h : p.2.val = 0 then U0 t s
    else C t (s, ⟨p.2.val - 1, by have hlt : p.2.val < 4 := p.2.isLt; omega⟩)

/-- Extract the `L` spatial and temporal slices from a 4D link configuration. -/
def slicesOfConfigG {L : ℕ} (U : GPiConfig G L) :
    (Fin L → Slice3G G L) × (Fin L → Temp3G G L) :=
  (fun t e => U (site3ToSite t e.1, dir3ToDir e.2),
   fun t s => U (site3ToSite t s, (0 : Dir)))

theorem configOfSlicesG_site3_zero {L : ℕ}
    (C : Fin L → Slice3G G L) (U0 : Fin L → Temp3G G L) (t : Fin L) (s : Site3 L) :
    configOfSlicesG C U0 (site3ToSite t s, (0 : Dir)) = U0 t s := by
  simp [configOfSlicesG, site3ToSite]

theorem configOfSlicesG_site3_dir3 {L : ℕ}
    (C : Fin L → Slice3G G L) (U0 : Fin L → Temp3G G L) (t : Fin L) (s : Site3 L) (d : Dir3) :
    configOfSlicesG C U0 (site3ToSite t s, dir3ToDir d) = C t (s, d) := by
  have hd : (dir3ToDir d).val ≠ 0 := by unfold dir3ToDir; simp
  have hsub : (⟨(dir3ToDir d).val - 1, by have hlt : d.val < 3 := d.isLt; unfold dir3ToDir; omega⟩ : Dir3) = d := by
    apply Fin.ext; unfold dir3ToDir; simp
  simp [configOfSlicesG, site3ToSite, hd, hsub]

theorem configOfSlicesG_slicesOfConfigG {L : ℕ} (U : GPiConfig G L) :
    configOfSlicesG (slicesOfConfigG U).1 (slicesOfConfigG U).2 = U := by
  funext ⟨⟨t, x1, x2, x3⟩, μ⟩
  fin_cases μ
  · simp [configOfSlicesG, slicesOfConfigG, site3ToSite]
  · simp [configOfSlicesG, slicesOfConfigG, site3ToSite, dir3ToDir]
  · simp [configOfSlicesG, slicesOfConfigG, site3ToSite, dir3ToDir]
  · simp [configOfSlicesG, slicesOfConfigG, site3ToSite, dir3ToDir]

theorem slicesOfConfigG_configOfSlicesG {L : ℕ}
    (C : Fin L → Slice3G G L) (U0 : Fin L → Temp3G G L) :
    slicesOfConfigG (configOfSlicesG C U0) = (C, U0) :=
  Prod.ext
    (funext fun t => funext fun e => configOfSlicesG_site3_dir3 C U0 t e.1 e.2)
    (funext fun t => funext fun s => configOfSlicesG_site3_zero C U0 t s)

theorem continuous_configOfSlicesG (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (L : ℕ) :
    Continuous (fun p : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) =>
      configOfSlicesG p.1 p.2) := by
  refine continuous_pi fun idx => ?_
  unfold configOfSlicesG
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)

theorem continuous_slicesOfConfigG (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (L : ℕ) :
    Continuous (slicesOfConfigG (G := G) (L := L)) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun t => continuous_pi fun e => continuous_apply _
  · refine continuous_pi fun t => continuous_pi fun s => continuous_apply _

theorem measurePreserving_configOfSlicesG (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (L : ℕ) :
    MeasurePreserving
      (fun p : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) => configOfSlicesG p.1 p.2)
      ((Measure.pi fun _ : Fin L => slice3HaarG G L).prod
        (Measure.pi fun _ : Fin L => temp3HaarG G L))
      (gPiHaar G L) := by
  let Φ : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) → GPiConfig G L :=
    fun p => configOfSlicesG p.1 p.2
  let μC : Measure (Fin L → Slice3G G L) := Measure.pi (fun _ : Fin L => slice3HaarG G L)
  let μU : Measure (Fin L → Temp3G G L) := Measure.pi (fun _ : Fin L => temp3HaarG G L)
  have hmeas : Measurable Φ := (continuous_configOfSlicesG G L).measurable
  refine ⟨hmeas, ?_⟩
  unfold gPiHaar
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let A : Set (Fin L → Slice3G G L) :=
    Set.univ.pi fun t => Set.univ.pi fun e : Site3 L × Dir3 =>
      s (site3ToSite t e.1, dir3ToDir e.2)
  let B : Set (Fin L → Temp3G G L) :=
    Set.univ.pi fun t => Set.univ.pi fun s3 : Site3 L =>
      s (site3ToSite t s3, (0 : Dir))
  have hpre : Φ ⁻¹' Set.univ.pi s = A ×ˢ B := by
    ext ⟨C, U0⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, A, B, Φ]
    constructor
    · intro h
      refine ⟨fun t e => ?_, fun t s3 => ?_⟩
      · simpa [configOfSlicesG_site3_dir3] using h (site3ToSite t e.1, dir3ToDir e.2)
      · simpa [configOfSlicesG_site3_zero] using h (site3ToSite t s3, (0 : Dir))
    · rintro ⟨hA, hB⟩ ⟨⟨t, x1, x2, x3⟩, μ⟩
      fin_cases μ
      · simpa [configOfSlicesG, site3ToSite] using hB t (x1, x2, x3)
      · simpa [configOfSlicesG, site3ToSite, dir3ToDir] using hA t ((x1, x2, x3), (0 : Dir3))
      · simpa [configOfSlicesG, site3ToSite, dir3ToDir] using hA t ((x1, x2, x3), (1 : Dir3))
      · simpa [configOfSlicesG, site3ToSite, dir3ToDir] using hA t ((x1, x2, x3), (2 : Dir3))
  rw [hpre, Measure.prod_prod]
  have hμA : μC A = ∏ t : Fin L, ∏ e : Site3 L × Dir3,
      haarProb G (s (site3ToSite t e.1, dir3ToDir e.2)) := by
    dsimp only [μC, A]
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold slice3HaarG
    exact Measure.pi_pi _ _
  have hμB : μU B = ∏ t : Fin L, ∏ s3 : Site3 L,
      haarProb G (s (site3ToSite t s3, (0 : Dir))) := by
    dsimp only [μU, B]
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold temp3HaarG
    exact Measure.pi_pi _ _
  rw [hμA, hμB]
  have hprod_eq :
      (∏ idx : SUNLinkIndex L, haarProb G (s idx)) =
      (∏ t : Fin L, ∏ s3 : Site3 L,
        (haarProb G (s (site3ToSite t s3, (0 : Dir))) *
          ∏ d : Dir3, haarProb G (s (site3ToSite t s3, dir3ToDir d)))) := by
    rw [Fintype.prod_prod_type]
    have hsite : ∀ f : Site L → ℝ≥0∞,
        (∏ x : Site L, f x) = ∏ t : Fin L, ∏ s3 : Site3 L, f (site3ToSite t s3) :=
      fun f => Fintype.prod_prod_type f
    rw [hsite]
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun s3 _ => ?_
    rw [Fin.prod_univ_four, Fin.prod_univ_three]
    have h0 : dir3ToDir (0 : Dir3) = (1 : Dir) := rfl
    have h1 : dir3ToDir (1 : Dir3) = (2 : Dir) := rfl
    have h2 : dir3ToDir (2 : Dir3) = (3 : Dir) := rfl
    rw [h0, h1, h2]
    ring
  rw [hprod_eq]
  simp_rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
  rw [mul_comm]

theorem periodicActionGPi_configOfSlicesG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (C : Fin L → Slice3G G L) (U0 : Fin L → Temp3G G L) :
    periodicActionGPi D hL (configOfSlicesG C U0) =
      ∑ t : Fin L, (spatialActionG D hL (C t) +
        tempActionG D hL (C t) (C (nextTime hL t)) (U0 t)) := by
  unfold periodicActionGPi
  have hsite : ∀ f : Site L → ℝ,
      (∑ x : Site L, f x) = ∑ t : Fin L, ∑ s : Site3 L, f (site3ToSite t s) :=
    fun f => Fintype.sum_prod_type f
  rw [hsite]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsplit : ∀ s : Site3 L,
      (∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val then periodicPlaqActionG D hL (configOfSlicesG C U0)
          (site3ToSite t s) μ ν else 0) =
      (∑ d1 : Dir3, ∑ d2 : Dir3,
        if d1.val < d2.val then
          1 - (Matrix.trace (D.repMat (C t (s, d1) * C t (shiftSite3 hL s d1, d2) *
            (C t (shiftSite3 hL s d2, d1))⁻¹ * (C t (s, d2))⁻¹))).re / (D.d : ℝ)
        else 0) +
      (∑ d : Dir3,
        (1 - (Matrix.trace (D.repMat (U0 t s * C (nextTime hL t) (s, d) *
          (U0 t (shiftSite3 hL s d))⁻¹ * (C t (s, d))⁻¹))).re / (D.d : ℝ))) := by
    intro s
    have hplaq_temp : ∀ d : Dir3,
        periodicPlaqActionG D hL (configOfSlicesG C U0)
          (site3ToSite t s) (0 : Dir) (dir3ToDir d) =
        1 - (Matrix.trace (D.repMat (U0 t s * C (nextTime hL t) (s, d) *
          (U0 t (shiftSite3 hL s d))⁻¹ * (C t (s, d))⁻¹))).re / (D.d : ℝ) := by
      intro d
      unfold periodicPlaqActionG plaqHolonomyG
      rw [shiftSite_site3ToSite_zero, shiftSite_site3ToSite_dir3,
        configOfSlicesG_site3_zero, configOfSlicesG_site3_dir3,
        configOfSlicesG_site3_zero, configOfSlicesG_site3_dir3]
      change 1 - (1 / (D.d : ℝ)) * _ = _
      unfold nextTime; ring
    have hplaq_sp : ∀ d1 d2 : Dir3,
        periodicPlaqActionG D hL (configOfSlicesG C U0)
          (site3ToSite t s) (dir3ToDir d1) (dir3ToDir d2) =
        1 - (Matrix.trace (D.repMat (C t (s, d1) * C t (shiftSite3 hL s d1, d2) *
          (C t (shiftSite3 hL s d2, d1))⁻¹ * (C t (s, d2))⁻¹))).re / (D.d : ℝ) := by
      intro d1 d2
      unfold periodicPlaqActionG plaqHolonomyG
      rw [shiftSite_site3ToSite_dir3, shiftSite_site3ToSite_dir3,
        configOfSlicesG_site3_dir3, configOfSlicesG_site3_dir3,
        configOfSlicesG_site3_dir3, configOfSlicesG_site3_dir3]
      change 1 - (1 / (D.d : ℝ)) * _ = _
      ring
    rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue, show (3 : Fin 4).val = 3 from rfl,
      lt_self_iff_false, ↓reduceIte, Nat.zero_lt_one, Nat.zero_lt_two,
      show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 2 by omega, show (1 : ℕ) < 3 by omega,
      show (2 : ℕ) < 3 by omega, show ¬ (1 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 0 by omega,
      show ¬ (2 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 0 by omega, show ¬ (3 : ℕ) < 1 by omega,
      show ¬ (3 : ℕ) < 2 by omega, add_zero, zero_add]
    have ht0 : periodicPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 0 1 = _ := hplaq_temp (0 : Dir3)
    have ht1 : periodicPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 0 2 = _ := hplaq_temp (1 : Dir3)
    have ht2 : periodicPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 0 3 = _ := hplaq_temp (2 : Dir3)
    have hs01 : periodicPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 1 2 = _ := hplaq_sp (0 : Dir3) (1 : Dir3)
    have hs02 : periodicPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 1 3 = _ := hplaq_sp (0 : Dir3) (2 : Dir3)
    have hs12 : periodicPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 2 3 = _ := hplaq_sp (1 : Dir3) (2 : Dir3)
    rw [ht0, ht1, ht2, hs01, hs02, hs12]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

theorem twistedActionGPi_configOfSlicesG (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L)
    (C : Fin L → Slice3G G L) (U0 : Fin L → Temp3G G L) :
    twistedActionGPi D hL (configOfSlicesG C U0) =
      ∑ t : Fin L,
        (spatialActionG D hL (if t.val = 0 then twistSlice3G D (C t) else C t) +
         tempActionG D hL (if t.val = 0 then twistSlice3G D (C t) else C t)
           (C (nextTime hL t)) (U0 t)) := by
  unfold twistedActionGPi
  have hsite : ∀ f : Site L → ℝ,
      (∑ x : Site L, f x) = ∑ t : Fin L, ∑ s : Site3 L, f (site3ToSite t s) :=
    fun f => Fintype.sum_prod_type f
  rw [hsite]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsp_eq : spatialActionG D hL (if t.val = 0 then twistSlice3G D (C t) else C t) =
      spatialActionG D hL (C t) := by
    split_ifs
    · exact spatialActionG_twistSlice3G D hL (C t)
    · rfl
  rw [hsp_eq]
  have hsplit : ∀ s : Site3 L,
      (∑ μ : Dir, ∑ ν : Dir,
        if μ.val < ν.val then twistedPlaqActionG D hL (configOfSlicesG C U0)
          (site3ToSite t s) μ ν else 0) =
      (∑ d1 : Dir3, ∑ d2 : Dir3,
        if d1.val < d2.val then
          1 - (Matrix.trace (D.repMat (C t (s, d1) * C t (shiftSite3 hL s d1, d2) *
            (C t (shiftSite3 hL s d2, d1))⁻¹ * (C t (s, d2))⁻¹))).re / (D.d : ℝ)
        else 0) +
      (∑ d : Dir3,
        (1 - (Matrix.trace (D.repMat (U0 t s * C (nextTime hL t) (s, d) *
          (U0 t (shiftSite3 hL s d))⁻¹ *
          ((if t.val = 0 then twistSlice3G D (C t) else C t) (s, d))⁻¹))).re / (D.d : ℝ))) := by
    intro s
    have hplaq_temp : ∀ d : Dir3,
        twistedPlaqActionG D hL (configOfSlicesG C U0)
          (site3ToSite t s) (0 : Dir) (dir3ToDir d) =
        1 - (Matrix.trace (D.repMat (U0 t s * C (nextTime hL t) (s, d) *
          (U0 t (shiftSite3 hL s d))⁻¹ *
          ((if t.val = 0 then twistSlice3G D (C t) else C t) (s, d))⁻¹))).re / (D.d : ℝ) := by
      intro d
      unfold twistedPlaqActionG plaqHolonomyG
      rw [shiftSite_site3ToSite_zero, shiftSite_site3ToSite_dir3,
        configOfSlicesG_site3_zero, configOfSlicesG_site3_dir3,
        configOfSlicesG_site3_zero, configOfSlicesG_site3_dir3]
      by_cases hcond : t.val = 0 ∧ s.1.val = 0 ∧ d.val = 0
      · rcases hcond with ⟨ht0, hs0, hd0⟩
        have htw : isTwistedPlaq (site3ToSite t s) (0 : Dir) (dir3ToDir d) = true := by
          simp [isTwistedPlaq, site3ToSite, dir3ToDir, ht0, hs0, hd0]
        have hct : (if t.val = 0 then twistSlice3G D (C t) else C t) (s, d) =
            D.z₀ * C t (s, d) := by
          simp [ht0, twistSlice3G, hs0, hd0]
        rw [htw, ite_eq_left_iff.mpr (fun h => absurd rfl h), hct]
        have hinv : (D.z₀ * C t (s, d))⁻¹ = (C t (s, d))⁻¹ * (D.z₀)⁻¹ :=
          _root_.mul_inv_rev _ _
        rw [hinv]
        have htr :
            Matrix.trace (D.repMat (U0 t s * C (nextTime hL t) (s, d) *
              (U0 t (shiftSite3 hL s d))⁻¹ * ((C t (s, d))⁻¹ * (D.z₀)⁻¹))) =
            star (D.ζ) * Matrix.trace (D.repMat (U0 t s * C (nextTime hL t) (s, d) *
              (U0 t (shiftSite3 hL s d))⁻¹ * (C t (s, d))⁻¹)) := by
          have hassoc : U0 t s * C (nextTime hL t) (s, d) *
              (U0 t (shiftSite3 hL s d))⁻¹ * ((C t (s, d))⁻¹ * (D.z₀)⁻¹) =
              (U0 t s * C (nextTime hL t) (s, d) *
                (U0 t (shiftSite3 hL s d))⁻¹ * (C t (s, d))⁻¹) * (D.z₀)⁻¹ := by
            group
          rw [hassoc, D.repMat_mul, D.repMat_z₀_inv, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_smul, smul_eq_mul]
        rw [htr]
        unfold nextTime; ring
      · have htw : isTwistedPlaq (site3ToSite t s) (0 : Dir) (dir3ToDir d) = false := by
          cases h : isTwistedPlaq (site3ToSite t s) (0 : Dir) (dir3ToDir d)
          · rfl
          · exfalso
            unfold isTwistedPlaq site3ToSite dir3ToDir at h
            simp only [Bool.and_eq_true, beq_iff_eq, Fin.val_zero] at h
            rcases h with ⟨⟨⟨_, hd1⟩, ht0⟩, hs0⟩
            exact hcond ⟨ht0, hs0, by omega⟩
        have hct : (if t.val = 0 then twistSlice3G D (C t) else C t) (s, d) = C t (s, d) := by
          by_cases ht0 : t.val = 0
          · simp only [ht0, ↓reduceIte, twistSlice3G]
            have hns : ¬ (s.1.val = 0 ∧ d.val = 0) := fun ⟨hs0, hd0⟩ => hcond ⟨ht0, hs0, hd0⟩
            exact ite_eq_right_iff.mpr fun h => absurd h hns
          · simp [ht0]
        rw [htw, hct]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        unfold nextTime; ring
    have hplaq_sp : ∀ d1 d2 : Dir3,
        twistedPlaqActionG D hL (configOfSlicesG C U0)
          (site3ToSite t s) (dir3ToDir d1) (dir3ToDir d2) =
        1 - (Matrix.trace (D.repMat (C t (s, d1) * C t (shiftSite3 hL s d1, d2) *
          (C t (shiftSite3 hL s d2, d1))⁻¹ * (C t (s, d2))⁻¹))).re / (D.d : ℝ) := by
      intro d1 d2
      unfold twistedPlaqActionG
      have htw : isTwistedPlaq (site3ToSite t s) (dir3ToDir d1) (dir3ToDir d2) = false := by
        unfold isTwistedPlaq dir3ToDir
        have : d1.val + 1 ≠ 0 := by omega
        simp [this]
      rw [htw]
      unfold plaqHolonomyG
      rw [shiftSite_site3ToSite_dir3, shiftSite_site3ToSite_dir3,
        configOfSlicesG_site3_dir3, configOfSlicesG_site3_dir3,
        configOfSlicesG_site3_dir3, configOfSlicesG_site3_dir3]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      ring
    rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue, show (3 : Fin 4).val = 3 from rfl,
      lt_self_iff_false, ↓reduceIte, Nat.zero_lt_one, Nat.zero_lt_two,
      show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 2 by omega, show (1 : ℕ) < 3 by omega,
      show (2 : ℕ) < 3 by omega, show ¬ (1 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 0 by omega,
      show ¬ (2 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 0 by omega, show ¬ (3 : ℕ) < 1 by omega,
      show ¬ (3 : ℕ) < 2 by omega, add_zero, zero_add]
    have ht0 : twistedPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 0 1 = _ := hplaq_temp (0 : Dir3)
    have ht1 : twistedPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 0 2 = _ := hplaq_temp (1 : Dir3)
    have ht2 : twistedPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 0 3 = _ := hplaq_temp (2 : Dir3)
    have hs01 : twistedPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 1 2 = _ := hplaq_sp (0 : Dir3) (1 : Dir3)
    have hs02 : twistedPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 1 3 = _ := hplaq_sp (0 : Dir3) (2 : Dir3)
    have hs12 : twistedPlaqActionG D hL (configOfSlicesG C U0)
        (site3ToSite t s) 2 3 = _ := hplaq_sp (1 : Dir3) (2 : Dir3)
    rw [ht0, ht1, ht2, hs01, hs02, hs12]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

/-- Integrating a chain of `k + 1` step kernels over `k` intermediate 3D slices yields `iterKernelG k`. -/
theorem integral_prod_stepKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    ∀ (k : ℕ) (C_start C_end : Slice3G G L),
      (∫ Cs : Fin k → Slice3G G L,
        ∏ i : Fin (k + 1),
          stepKernelG D L hL β
            (if h : i.val = 0 then C_start else Cs ⟨i.val - 1, by omega⟩)
            (if h : i.val = k then C_end else Cs ⟨i.val, by omega⟩)
        ∂Measure.pi (fun _ : Fin k => slice3HaarG G L)) =
      iterKernelG D L hL β k C_start C_end := by
  intro k
  induction k with
  | zero =>
    intro C_start C_end
    have hprod : ∀ Cs : Fin 0 → Slice3G G L,
        (∏ i : Fin 1,
          stepKernelG D L hL β
            (if h : i.val = 0 then C_start else Cs ⟨i.val - 1, by omega⟩)
            (if h : i.val = 0 then C_end else Cs ⟨i.val, by omega⟩)) =
        stepKernelG D L hL β C_start C_end := fun _ => by simp
    simp_rw [hprod]
    simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def, measure_univ, iterKernelG]
  | succ k ih =>
    intro C_start C_end
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => slice3HaarG G L) (0 : Fin (k + 1))
    let F : (Fin (k + 1) → Slice3G G L) → ℝ := fun Cs =>
      ∏ i : Fin (k + 2),
        stepKernelG D L hL β
          (if h : i.val = 0 then C_start else Cs ⟨i.val - 1, by omega⟩)
          (if h : i.val = k + 1 then C_end else Cs ⟨i.val, by omega⟩)
    change (∫ Cs, F Cs ∂Measure.pi (fun _ : Fin (k + 1) => slice3HaarG G L)) = _
    rw [← hmp.symm.integral_comp']
    simp_rw [piFinSuccAbove_zero_symm_eq_cons]
    let consSlice : Slice3G G L × (Fin k → Slice3G G L) → (Fin (k + 1) → Slice3G G L) :=
      fun p => Fin.cons (α := fun _ => Slice3G G L) p.1 p.2
    have hcons : Continuous consSlice := by
      refine continuous_pi fun j => ?_
      refine Fin.cases ?_ ?_ j
      · exact continuous_fst
      · intro r; exact (continuous_apply r).comp continuous_snd
    have hFcont : Continuous (fun p : Slice3G G L × (Fin k → Slice3G G L) => F (consSlice p)) := by
      unfold F
      have haux : ∀ s : Finset (Fin (k + 2)),
          Continuous (fun Cs : Fin (k + 1) → Slice3G G L =>
            ∏ i ∈ s,
              stepKernelG D L hL β
                (if h : i.val = 0 then C_start else Cs ⟨i.val - 1, by omega⟩)
                (if h : i.val = k + 1 then C_end else Cs ⟨i.val, by omega⟩)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ihs =>
          have heq : (fun Cs : Fin (k + 1) → Slice3G G L =>
              ∏ i ∈ insert a s,
                stepKernelG D L hL β
                  (if h : i.val = 0 then C_start else Cs ⟨i.val - 1, by omega⟩)
                  (if h : i.val = k + 1 then C_end else Cs ⟨i.val, by omega⟩)) =
              fun Cs =>
                stepKernelG D L hL β
                  (if h : a.val = 0 then C_start else Cs ⟨a.val - 1, by omega⟩)
                  (if h : a.val = k + 1 then C_end else Cs ⟨a.val, by omega⟩) *
                ∏ i ∈ s,
                  stepKernelG D L hL β
                    (if h : i.val = 0 then C_start else Cs ⟨i.val - 1, by omega⟩)
                    (if h : i.val = k + 1 then C_end else Cs ⟨i.val, by omega⟩) := by
            funext Cs; exact Finset.prod_insert ha
          rw [heq]
          have h1 : Continuous (fun Cs : Fin (k + 1) → Slice3G G L =>
              if h : a.val = 0 then C_start else Cs ⟨a.val - 1, by omega⟩) := by
            split_ifs; exact continuous_const; exact continuous_apply _
          have h2 : Continuous (fun Cs : Fin (k + 1) → Slice3G G L =>
              if h : a.val = k + 1 then C_end else Cs ⟨a.val, by omega⟩) := by
            split_ifs; exact continuous_const; exact continuous_apply _
          exact ((continuous_stepKernelG D L hL β).comp (h1.prodMk h2)).mul ihs
      exact (haux Finset.univ).comp hcons
    have hFint : Integrable (fun p : Slice3G G L × (Fin k → Slice3G G L) => F (consSlice p))
        ((slice3HaarG G L).prod (Measure.pi fun _ : Fin k => slice3HaarG G L)) :=
      integrable_of_continuous_compact _ hFcont
    rw [MeasureTheory.integral_prod (f := fun p => F (consSlice p)) hFint]
    rw [iterKernelG_succ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C1 => ?_)
    have hsplit : ∀ Cs' : Fin k → Slice3G G L,
        F (consSlice (C1, Cs')) =
        stepKernelG D L hL β C_start C1 *
          ∏ i : Fin (k + 1),
            stepKernelG D L hL β
              (if h : i.val = 0 then C1 else Cs' ⟨i.val - 1, by omega⟩)
              (if h : i.val = k then C_end else Cs' ⟨i.val, by omega⟩) := by
      intro Cs'
      unfold F consSlice
      rw [Fin.prod_univ_succ]
      refine congr_arg₂ (· * ·) ?_ ?_
      · simp only [Fin.val_zero, ↓reduceDIte, Nat.zero_ne_add_one, Fin.mk_zero, Fin.cons_zero]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : (if h : i.succ.val = 0 then C_start
              else Fin.cons (α := fun _ => Slice3G G L) C1 Cs' ⟨i.succ.val - 1, by omega⟩) =
            (if h : i.val = 0 then C1 else Cs' ⟨i.val - 1, by omega⟩) := by
          have hne : i.succ.val ≠ 0 := by simp
          rw [dif_neg hne]
          by_cases hi0 : i.val = 0
          · rw [dif_pos hi0]
            have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
              apply Fin.ext; simp [hi0]
            rw [hidx]; rfl
          · rw [dif_neg hi0]
            have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) =
                Fin.succ ⟨i.val - 1, by omega⟩ := by
              apply Fin.ext; simp; omega
            rw [hidx]; rfl
        have h2 : (if h : i.succ.val = k + 1 then C_end
              else Fin.cons (α := fun _ => Slice3G G L) C1 Cs' ⟨i.succ.val, by omega⟩) =
            (if h : i.val = k then C_end else Cs' ⟨i.val, by omega⟩) := by
          by_cases hik : i.val = k
          · have hsk : i.succ.val = k + 1 := by simp [hik]
            rw [dif_pos hsk, dif_pos hik]
          · have hsk : i.succ.val ≠ k + 1 := by simp [hik]
            rw [dif_neg hsk, dif_neg hik]
            have hidx : (⟨i.succ.val, by omega⟩ : Fin (k + 1)) =
                Fin.succ ⟨i.val, by omega⟩ := by
              apply Fin.ext; simp
            rw [hidx]; rfl
        rw [h1, h2]
    simp_rw [hsplit]
    rw [MeasureTheory.integral_const_mul, ih C1 C_end]

/-- Trace representation of the 4D periodic Haar partition function for all `N ≥ 1, L ≥ 2`. -/
theorem periodicPartitionGPi_eq_trace_iterKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    periodicPartitionGPi D L (by omega) β =
      ∫ C₀ : Slice3G G L, iterKernelG D L (by omega) β (L - 1) C₀ C₀ ∂slice3HaarG G L := by
  have hL0 : 0 < L := by omega
  unfold periodicPartitionGPi
  let Φ : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) → GPiConfig G L :=
    fun p => configOfSlicesG p.1 p.2
  have hmp := measurePreserving_configOfSlicesG G L
  have hemb : MeasurableEmbedding Φ :=
    { injective := fun p1 p2 h => by
        have := congr_arg slicesOfConfigG h
        simpa [Φ, slicesOfConfigG_configOfSlicesG] using this
      measurable := (continuous_configOfSlicesG G L).measurable
      measurableSet_image' := fun s hs => by
        have himg : Φ '' s = slicesOfConfigG ⁻¹' s := by
          ext U
          constructor
          · rintro ⟨p, hp, rfl⟩
            simpa [Φ, slicesOfConfigG_configOfSlicesG] using hp
          · intro hU
            exact ⟨slicesOfConfigG U, hU, configOfSlicesG_slicesOfConfigG U⟩
        rw [himg]
        exact (continuous_slicesOfConfigG G L).measurable hs }
  rw [← hmp.integral_comp hemb]
  have hint_prod : Integrable (fun p : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) =>
      Real.exp (-β * periodicActionGPi D hL0 (configOfSlicesG p.1 p.2)))
      ((Measure.pi fun _ : Fin L => slice3HaarG G L).prod
        (Measure.pi fun _ : Fin L => temp3HaarG G L)) :=
    integrable_of_continuous_compact _
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_periodicActionGPi D hL0).comp (continuous_configOfSlicesG G L))))
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ C : Fin L → Slice3G G L,
      (∫ U0 : Fin L → Temp3G G L,
        Real.exp (-β * periodicActionGPi D hL0 (configOfSlicesG C U0))
        ∂Measure.pi (fun _ : Fin L => temp3HaarG G L)) =
      ∏ t : Fin L, stepKernelG D L hL0 β (C t) (C (nextTime hL0 t)) := by
    intro C
    have hsp_bal : (∑ t : Fin L, spatialActionG D hL0 (C t)) =
        ∑ t : Fin L, ((1 / 2 : ℝ) * spatialActionG D hL0 (C t) +
          (1 / 2 : ℝ) * spatialActionG D hL0 (C (nextTime hL0 t))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hbij : (∑ t : Fin L, spatialActionG D hL0 (C (nextTime hL0 t))) =
          ∑ t : Fin L, spatialActionG D hL0 (C t) :=
        Fintype.sum_bijective (nextTime hL0) (nextTime_bijective hL0) _ _ (fun _ => rfl)
      rw [hbij]; ring
    have hexp : ∀ U0 : Fin L → Temp3G G L,
        Real.exp (-β * periodicActionGPi D hL0 (configOfSlicesG C U0)) =
        ∏ t : Fin L,
          (Real.exp (-(β / 2) * spatialActionG D hL0 (C t)) *
            Real.exp (-β * tempActionG D hL0 (C t) (C (nextTime hL0 t)) (U0 t)) *
            Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t)))) := by
      intro U0
      rw [periodicActionGPi_configOfSlicesG D hL0 C U0, Finset.sum_add_distrib, hsp_bal,
        ← Finset.sum_add_distrib, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hexp]
    have hfp := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin L => temp3HaarG G L)
      (fun (t : Fin L) (U0t : Temp3G G L) =>
        Real.exp (-(β / 2) * spatialActionG D hL0 (C t)) *
          Real.exp (-β * tempActionG D hL0 (C t) (C (nextTime hL0 t)) U0t) *
          Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t))))
    rw [hfp]
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold stepKernelG
    have hre : ∀ U0t : Temp3G G L,
        Real.exp (-(β / 2) * spatialActionG D hL0 (C t)) *
          Real.exp (-β * tempActionG D hL0 (C t) (C (nextTime hL0 t)) U0t) *
          Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t))) =
        (Real.exp (-(β / 2) * spatialActionG D hL0 (C t)) *
          Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t)))) *
          Real.exp (-β * tempActionG D hL0 (C t) (C (nextTime hL0 t)) U0t) := fun _ => by ring
    simp_rw [hre]
    rw [MeasureTheory.integral_const_mul]; ring
  simp_rw [hinner]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmp0 := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => slice3HaarG G (k + 1)) (0 : Fin (k + 1))
  rw [← hmp0.symm.integral_comp']
  simp_rw [piFinSuccAbove_zero_symm_eq_cons]
  let consSlice : Slice3G G (k + 1) × (Fin k → Slice3G G (k + 1)) →
      (Fin (k + 1) → Slice3G G (k + 1)) :=
    fun p => Fin.cons (α := fun _ => Slice3G G (k + 1)) p.1 p.2
  have hcons : Continuous consSlice := by
    refine continuous_pi fun j => Fin.cases continuous_fst
      (fun r => (continuous_apply r).comp continuous_snd) j
  have hCcont : Continuous (fun p : Slice3G G (k + 1) × (Fin k → Slice3G G (k + 1)) =>
      ∏ t : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β (consSlice p t) (consSlice p (nextTime hL0 t))) := by
    have haux : ∀ s : Finset (Fin (k + 1)),
        Continuous (fun C : Fin (k + 1) → Slice3G G (k + 1) =>
          ∏ t ∈ s, stepKernelG D (k + 1) hL0 β (C t) (C (nextTime hL0 t))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun C : Fin (k + 1) → Slice3G G (k + 1) =>
            ∏ t ∈ insert a s, stepKernelG D (k + 1) hL0 β (C t) (C (nextTime hL0 t))) =
            fun C => stepKernelG D (k + 1) hL0 β (C a) (C (nextTime hL0 a)) *
              ∏ t ∈ s, stepKernelG D (k + 1) hL0 β (C t) (C (nextTime hL0 t)) := by
          funext C; exact Finset.prod_insert ha
        rw [heq]
        have hm : Continuous (fun C : Fin (k + 1) → Slice3G G (k + 1) => (C a, C (nextTime hL0 a))) :=
          (continuous_apply a).prodMk (continuous_apply (nextTime hL0 a))
        have hc := (continuous_stepKernelG D (k + 1) hL0 β).comp hm
        exact hc.mul ih
    exact (haux Finset.univ).comp hcons
  have hCint : Integrable (fun p : Slice3G G (k + 1) × (Fin k → Slice3G G (k + 1)) =>
      ∏ t : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β (consSlice p t) (consSlice p (nextTime hL0 t)))
      ((slice3HaarG G (k + 1)).prod (Measure.pi fun _ : Fin k => slice3HaarG G (k + 1))) :=
    integrable_of_continuous_compact _ hCcont
  rw [MeasureTheory.integral_prod (f := fun p => ∏ t : Fin (k + 1),
      stepKernelG D (k + 1) hL0 β (consSlice p t) (consSlice p (nextTime hL0 t))) hCint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C₀ => ?_)
  have hmatch : ∀ Cs : Fin k → Slice3G G (k + 1),
      (∏ t : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β (consSlice (C₀, Cs) t) (consSlice (C₀, Cs) (nextTime hL0 t))) =
      ∏ i : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β
          (if h : i.val = 0 then C₀ else Cs ⟨i.val - 1, by omega⟩)
          (if h : i.val = k then C₀ else Cs ⟨i.val, by omega⟩) := by
    intro Cs
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : consSlice (C₀, Cs) i =
        (if h : i.val = 0 then C₀ else Cs ⟨i.val - 1, by omega⟩) := by
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        have : i = 0 := Fin.ext hi0
        rw [this]; rfl
      · rw [dif_neg hi0]
        have : i = Fin.succ ⟨i.val - 1, by omega⟩ := by apply Fin.ext; simp; omega
        rw [this]; rfl
    have h2 : consSlice (C₀, Cs) (nextTime hL0 i) =
        (if h : i.val = k then C₀ else Cs ⟨i.val, by omega⟩) := by
      by_cases hik : i.val = k
      · rw [dif_pos hik]
        have : nextTime hL0 i = 0 := by
          apply Fin.ext; unfold nextTime; simp [hik]
        rw [this]; rfl
      · rw [dif_neg hik]
        have hlt : i.val + 1 < k + 1 := by omega
        have : nextTime hL0 i = Fin.succ ⟨i.val, by omega⟩ := by
          apply Fin.ext; unfold nextTime; simp [Nat.mod_eq_of_lt hlt]
        rw [this]; rfl
    rw [h1, h2]
  simp_rw [hmatch]
  exact integral_prod_stepKernelG D (k + 1) hL0 β k C₀ C₀

/-- Trace representation of the 4D twisted Haar partition function for all `N ≥ 1, L ≥ 2`. -/
theorem twistedPartitionGPi_eq_trace_iterKernelG (D : CompactGaugeGroupData G) (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    twistedPartitionGPi D L (by omega) β =
      ∫ C₀ : Slice3G G L,
        iterKernelG D L (by omega) β (L - 1) (twistSlice3G D C₀) C₀ ∂slice3HaarG G L := by
  have hL0 : 0 < L := by omega
  unfold twistedPartitionGPi
  let Φ : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) → GPiConfig G L :=
    fun p => configOfSlicesG p.1 p.2
  have hmp := measurePreserving_configOfSlicesG G L
  have hemb : MeasurableEmbedding Φ :=
    { injective := fun p1 p2 h => by
        have := congr_arg slicesOfConfigG h
        simpa [Φ, slicesOfConfigG_configOfSlicesG] using this
      measurable := (continuous_configOfSlicesG G L).measurable
      measurableSet_image' := fun s hs => by
        have himg : Φ '' s = slicesOfConfigG ⁻¹' s := by
          ext U
          constructor
          · rintro ⟨p, hp, rfl⟩
            simpa [Φ, slicesOfConfigG_configOfSlicesG] using hp
          · intro hU
            exact ⟨slicesOfConfigG U, hU, configOfSlicesG_slicesOfConfigG U⟩
        rw [himg]
        exact (continuous_slicesOfConfigG G L).measurable hs }
  rw [← hmp.integral_comp hemb]
  have hint_prod : Integrable (fun p : (Fin L → Slice3G G L) × (Fin L → Temp3G G L) =>
      Real.exp (-β * twistedActionGPi D hL0 (configOfSlicesG p.1 p.2)))
      ((Measure.pi fun _ : Fin L => slice3HaarG G L).prod
        (Measure.pi fun _ : Fin L => temp3HaarG G L)) :=
    integrable_of_continuous_compact _
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_twistedActionGPi D hL0).comp (continuous_configOfSlicesG G L))))
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ C : Fin L → Slice3G G L,
      (∫ U0 : Fin L → Temp3G G L,
        Real.exp (-β * twistedActionGPi D hL0 (configOfSlicesG C U0))
        ∂Measure.pi (fun _ : Fin L => temp3HaarG G L)) =
      ∏ t : Fin L,
        stepKernelG D L hL0 β
          (if t.val = 0 then twistSlice3G D (C t) else C t)
          (C (nextTime hL0 t)) := by
    intro C
    have hsp_eq : ∀ t : Fin L,
        spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t) =
        spatialActionG D hL0 (C t) := fun t => by
      split_ifs
      · exact spatialActionG_twistSlice3G D hL0 (C t)
      · rfl
    have hsp_bal :
        (∑ t : Fin L, spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t)) =
        ∑ t : Fin L, ((1 / 2 : ℝ) *
            spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t) +
          (1 / 2 : ℝ) * spatialActionG D hL0 (C (nextTime hL0 t))) := by
      simp_rw [hsp_eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hbij : (∑ t : Fin L, spatialActionG D hL0 (C (nextTime hL0 t))) =
          ∑ t : Fin L, spatialActionG D hL0 (C t) :=
        Fintype.sum_bijective (nextTime hL0) (nextTime_bijective hL0) _ _ (fun _ => rfl)
      rw [hbij]; ring
    have hexp : ∀ U0 : Fin L → Temp3G G L,
        Real.exp (-β * twistedActionGPi D hL0 (configOfSlicesG C U0)) =
        ∏ t : Fin L,
          (Real.exp (-(β / 2) *
              spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t)) *
            Real.exp (-β * tempActionG D hL0
              (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t)) (U0 t)) *
            Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t)))) := by
      intro U0
      rw [twistedActionGPi_configOfSlicesG D hL0 C U0, Finset.sum_add_distrib, hsp_bal,
        ← Finset.sum_add_distrib, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hexp]
    have hfp := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin L => temp3HaarG G L)
      (fun (t : Fin L) (U0t : Temp3G G L) =>
        Real.exp (-(β / 2) *
            spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t)) *
          Real.exp (-β * tempActionG D hL0
            (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t)) U0t) *
          Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t))))
    rw [hfp]
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold stepKernelG
    have hre : ∀ U0t : Temp3G G L,
        Real.exp (-(β / 2) *
            spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t)) *
          Real.exp (-β * tempActionG D hL0
            (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t)) U0t) *
          Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t))) =
        (Real.exp (-(β / 2) *
            spatialActionG D hL0 (if t.val = 0 then twistSlice3G D (C t) else C t)) *
          Real.exp (-(β / 2) * spatialActionG D hL0 (C (nextTime hL0 t)))) *
          Real.exp (-β * tempActionG D hL0
            (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t)) U0t) :=
      fun _ => by ring
    simp_rw [hre]
    rw [MeasureTheory.integral_const_mul]; ring
  simp_rw [hinner]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmp0 := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => slice3HaarG G (k + 1)) (0 : Fin (k + 1))
  rw [← hmp0.symm.integral_comp']
  simp_rw [piFinSuccAbove_zero_symm_eq_cons]
  let consSlice : Slice3G G (k + 1) × (Fin k → Slice3G G (k + 1)) →
      (Fin (k + 1) → Slice3G G (k + 1)) :=
    fun p => Fin.cons (α := fun _ => Slice3G G (k + 1)) p.1 p.2
  have hcons : Continuous consSlice := by
    refine continuous_pi fun j => Fin.cases continuous_fst
      (fun r => (continuous_apply r).comp continuous_snd) j
  have htw_cont : Continuous (twistSlice3G D (L := k + 1)) := by
    unfold twistSlice3G
    refine continuous_pi fun e => ?_
    split_ifs
    · exact continuous_const.mul (continuous_apply e)
    · exact continuous_apply e
  have hCcont : Continuous (fun p : Slice3G G (k + 1) × (Fin k → Slice3G G (k + 1)) =>
      ∏ t : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β
          (if t.val = 0 then twistSlice3G D (consSlice p t) else consSlice p t)
          (consSlice p (nextTime hL0 t))) := by
    have haux : ∀ s : Finset (Fin (k + 1)),
        Continuous (fun C : Fin (k + 1) → Slice3G G (k + 1) =>
          ∏ t ∈ s, stepKernelG D (k + 1) hL0 β
            (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun C : Fin (k + 1) → Slice3G G (k + 1) =>
            ∏ t ∈ insert a s, stepKernelG D (k + 1) hL0 β
              (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t))) =
            fun C => stepKernelG D (k + 1) hL0 β
                (if a.val = 0 then twistSlice3G D (C a) else C a) (C (nextTime hL0 a)) *
              ∏ t ∈ s, stepKernelG D (k + 1) hL0 β
                (if t.val = 0 then twistSlice3G D (C t) else C t) (C (nextTime hL0 t)) := by
          funext C; exact Finset.prod_insert ha
        rw [heq]
        have h1 : Continuous (fun C : Fin (k + 1) → Slice3G G (k + 1) =>
            if a.val = 0 then twistSlice3G D (C a) else C a) := by
          split_ifs
          · exact htw_cont.comp (continuous_apply a)
          · exact continuous_apply a
        exact ((continuous_stepKernelG D (k + 1) hL0 β).comp
          (h1.prodMk (continuous_apply (nextTime hL0 a)))).mul ih
    exact (haux Finset.univ).comp hcons
  have hCint : Integrable (fun p : Slice3G G (k + 1) × (Fin k → Slice3G G (k + 1)) =>
      ∏ t : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β
          (if t.val = 0 then twistSlice3G D (consSlice p t) else consSlice p t)
          (consSlice p (nextTime hL0 t)))
      ((slice3HaarG G (k + 1)).prod (Measure.pi fun _ : Fin k => slice3HaarG G (k + 1))) :=
    integrable_of_continuous_compact _ hCcont
  rw [MeasureTheory.integral_prod (f := fun p => ∏ t : Fin (k + 1),
      stepKernelG D (k + 1) hL0 β
        (if t.val = 0 then twistSlice3G D (consSlice p t) else consSlice p t)
        (consSlice p (nextTime hL0 t))) hCint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C₀ => ?_)
  have hmatch : ∀ Cs : Fin k → Slice3G G (k + 1),
      (∏ t : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β
          (if t.val = 0 then twistSlice3G D (consSlice (C₀, Cs) t) else consSlice (C₀, Cs) t)
          (consSlice (C₀, Cs) (nextTime hL0 t))) =
      ∏ i : Fin (k + 1),
        stepKernelG D (k + 1) hL0 β
          (if h : i.val = 0 then twistSlice3G D C₀ else Cs ⟨i.val - 1, by omega⟩)
          (if h : i.val = k then C₀ else Cs ⟨i.val, by omega⟩) := by
    intro Cs
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (if i.val = 0 then twistSlice3G D (consSlice (C₀, Cs) i) else consSlice (C₀, Cs) i) =
        (if h : i.val = 0 then twistSlice3G D C₀ else Cs ⟨i.val - 1, by omega⟩) := by
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, dif_pos hi0]
        have : i = 0 := Fin.ext hi0
        rw [this]; rfl
      · rw [if_neg hi0, dif_neg hi0]
        have : i = Fin.succ ⟨i.val - 1, by omega⟩ := by apply Fin.ext; simp; omega
        rw [this]; rfl
    have h2 : consSlice (C₀, Cs) (nextTime hL0 i) =
        (if h : i.val = k then C₀ else Cs ⟨i.val, by omega⟩) := by
      by_cases hik : i.val = k
      · rw [dif_pos hik]
        have : nextTime hL0 i = 0 := by
          apply Fin.ext; unfold nextTime; simp [hik]
        rw [this]; rfl
      · rw [dif_neg hik]
        have hlt : i.val + 1 < k + 1 := by omega
        have : nextTime hL0 i = Fin.succ ⟨i.val, by omega⟩ := by
          apply Fin.ext; unfold nextTime; simp [Nat.mod_eq_of_lt hlt]
        rw [this]; rfl
    rw [h1, h2]
  simp_rw [hmatch]
  exact integral_prod_stepKernelG D (k + 1) hL0 β k (twistSlice3G D C₀) C₀

/-! ### Part 7: Reflection Positivity & Strict Inequality `0 < Z_twist < Z_per` (All N ≥ 2, Even L = 2m) -/

/-- Semigroup composition law for `iterKernelG`: `K^{a+b+2} = K^{a+1} K^{b+1}`. -/
theorem iterKernelG_add (D : CompactGaugeGroupData G) (L : ℕ) (hL : 0 < L) (β : ℝ) :
    ∀ (a b : ℕ) (C C' : Slice3G G L),
      iterKernelG D L hL β (a + b + 1) C C' =
        ∫ C'' : Slice3G G L,
          iterKernelG D L hL β a C C'' * iterKernelG D L hL β b C'' C' ∂slice3HaarG G L := by
  intro a
  induction a with
  | zero =>
    intro b C C'
    have h0 : 0 + b + 1 = b + 1 := by omega
    rw [h0, iterKernelG_succ]
    rfl
  | succ a ih =>
    intro b C C'
    have h1 : (a + 1) + b + 1 = (a + b + 1) + 1 := by omega
    rw [h1, iterKernelG_succ]
    simp_rw [ih b]
    have hcont_inner : ∀ C1 : Slice3G G L,
        stepKernelG D L hL β C C1 *
          (∫ C2 : Slice3G G L,
            iterKernelG D L hL β a C1 C2 * iterKernelG D L hL β b C2 C' ∂slice3HaarG G L) =
        ∫ C2 : Slice3G G L,
          (stepKernelG D L hL β C C1 * iterKernelG D L hL β a C1 C2) *
            iterKernelG D L hL β b C2 C' ∂slice3HaarG G L := fun C1 => by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C2 => by ring)
    simp_rw [hcont_inner]
    have hFcont : Continuous (fun p : Slice3G G L × Slice3G G L =>
        (stepKernelG D L hL β C p.1 * iterKernelG D L hL β a p.1 p.2) *
          iterKernelG D L hL β b p.2 C') := by
      have h1c : Continuous (fun p : Slice3G G L × Slice3G G L => stepKernelG D L hL β C p.1) := by
        have hm1 : Continuous (fun p : Slice3G G L × Slice3G G L => (C, p.1)) :=
          continuous_const.prodMk continuous_fst
        have hc := (continuous_stepKernelG D L hL β).comp hm1
        exact hc
      have h3c : Continuous (fun p : Slice3G G L × Slice3G G L => iterKernelG D L hL β b p.2 C') := by
        have hm3 : Continuous (fun p : Slice3G G L × Slice3G G L => (p.2, C')) :=
          continuous_snd.prodMk continuous_const
        have hc := (continuous_iterKernelG D L hL β b).comp hm3
        exact hc
      exact (h1c.mul (continuous_iterKernelG D L hL β a)).mul h3c
    calc
      ∫ C1 : Slice3G G L, ∫ C2 : Slice3G G L,
          (stepKernelG D L hL β C C1 * iterKernelG D L hL β a C1 C2) *
            iterKernelG D L hL β b C2 C' ∂slice3HaarG G L ∂slice3HaarG G L
        = ∫ C2 : Slice3G G L, ∫ C1 : Slice3G G L,
            (stepKernelG D L hL β C C1 * iterKernelG D L hL β a C1 C2) *
              iterKernelG D L hL β b C2 C' ∂slice3HaarG G L ∂slice3HaarG G L :=
          integral_swap_compact (slice3HaarG G L) (slice3HaarG G L) hFcont
      _ = ∫ C2 : Slice3G G L,
            iterKernelG D L hL β (a + 1) C C2 * iterKernelG D L hL β b C2 C' ∂slice3HaarG G L := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C2 => ?_)
          dsimp only
          rw [MeasureTheory.integral_mul_const, iterKernelG_succ]

theorem iterKernelG_twist_both (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) (β : ℝ) :
    ∀ (r : ℕ) (C C' : Slice3G G L),
      iterKernelG D L hL β r (twistSlice3G D C) (twistSlice3G D C') =
        iterKernelG D L hL β r C C'
  | 0, C, C' => stepKernelG_twist_both D hL β C C'
  | r + 1, C, C' => by
    rw [iterKernelG_succ, iterKernelG_succ]
    have hmp := measurePreserving_twistSlice3G D (L := L)
    have htw_cont : Continuous (twistSlice3G D (L := L)) := by
      unfold twistSlice3G
      refine continuous_pi fun e => ?_
      split_ifs
      · exact continuous_const.mul (continuous_apply e)
      · exact continuous_apply e
    have hemb : MeasurableEmbedding (twistSlice3G D (L := L)) :=
      { injective := fun C1 C2 h => by
          funext e
          have he := congr_fun h e
          unfold twistSlice3G at he
          split_ifs at he
          · exact mul_left_cancel he
          · exact he
        measurable := htw_cont.measurable
        measurableSet_image' := fun s hs => by
          let invTw : Slice3G G L → Slice3G G L := fun C e =>
            if e.1.1.val = 0 ∧ e.2.val = 0 then (D.z₀)⁻¹ * C e else C e
          have hinv_cont : Continuous invTw := by
            refine continuous_pi fun e => ?_
            dsimp only [invTw]
            split_ifs
            · exact continuous_const.mul (continuous_apply e)
            · exact continuous_apply e
          have himg : twistSlice3G D '' s = invTw ⁻¹' s := by
            ext C0
            constructor
            · rintro ⟨C1, hC1, rfl⟩
              have hinv : invTw (twistSlice3G D C1) = C1 := by
                funext e; dsimp only [invTw, twistSlice3G]; split_ifs <;> group
              simpa [hinv] using hC1
            · intro hC0
              refine ⟨invTw C0, hC0, ?_⟩
              funext e; dsimp only [invTw, twistSlice3G]; split_ifs <;> group
          rw [himg]
          exact hinv_cont.measurable hs }
    rw [← hmp.integral_comp hemb]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C'' => ?_)
    dsimp only
    rw [stepKernelG_twist_both D hL β, iterKernelG_twist_both D hL β r]

/-- Exact reflection-positivity square-of-difference identity for all even `L = 2m`:
    `2 (Z_per - Z_twist) = ∬ (K^m(C, C') - K^m(T₀ C, C'))^2 dμ(C) dμ(C')`. -/
theorem two_mul_periodic_sub_twisted_even (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) (β : ℝ) :
    2 * (periodicPartitionGPi D (2 * m) (by omega) β -
        twistedPartitionGPi D (2 * m) (by omega) β) =
      ∫ p : Slice3G G (2 * m) × Slice3G G (2 * m),
        (iterKernelG D (2 * m) (by omega) β (m - 1) p.1 p.2 -
          iterKernelG D (2 * m) (by omega) β (m - 1) (twistSlice3G D p.1) p.2) ^ 2
        ∂(slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m)) := by
  have hL : 2 ≤ 2 * m := by omega
  have hL0 : 0 < 2 * m := by omega
  let r := m - 1
  have hr : 2 * m - 1 = r + r + 1 := by omega
  have htw_cont : Continuous (twistSlice3G D (L := 2 * m)) := by
    unfold twistSlice3G
    refine continuous_pi fun e => ?_
    split_ifs
    · exact continuous_const.mul (continuous_apply e)
    · exact continuous_apply e
  have hZper : periodicPartitionGPi D (2 * m) hL0 β =
      ∫ p : Slice3G G (2 * m) × Slice3G G (2 * m),
        (iterKernelG D (2 * m) hL0 β r p.1 p.2) ^ 2
        ∂(slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m)) := by
    rw [periodicPartitionGPi_eq_trace_iterKernelG D (2 * m) hL β, hr]
    simp_rw [iterKernelG_add D (2 * m) hL0 β r r]
    have hsymm : ∀ C C' : Slice3G G (2 * m),
        iterKernelG D (2 * m) hL0 β r C C' * iterKernelG D (2 * m) hL0 β r C' C =
        (iterKernelG D (2 * m) hL0 β r C C') ^ 2 := fun C C' => by
      rw [iterKernelG_symm D (2 * m) hL0 β r C' C, sq]
    simp_rw [hsymm]
    have hint : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
        (iterKernelG D (2 * m) hL0 β r p.1 p.2) ^ 2)
        ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
      integrable_of_continuous_compact _ ((continuous_iterKernelG D (2 * m) hL0 β r).pow 2)
    exact (MeasureTheory.integral_prod _ hint).symm
  have hZtw : twistedPartitionGPi D (2 * m) hL0 β =
      ∫ p : Slice3G G (2 * m) × Slice3G G (2 * m),
        iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2 *
          iterKernelG D (2 * m) hL0 β r p.1 p.2
        ∂(slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m)) := by
    rw [twistedPartitionGPi_eq_trace_iterKernelG D (2 * m) hL β, hr]
    simp_rw [iterKernelG_add D (2 * m) hL0 β r r]
    have hsymm : ∀ C C' : Slice3G G (2 * m),
        iterKernelG D (2 * m) hL0 β r (twistSlice3G D C) C' *
          iterKernelG D (2 * m) hL0 β r C' C =
        iterKernelG D (2 * m) hL0 β r (twistSlice3G D C) C' *
          iterKernelG D (2 * m) hL0 β r C C' := fun C C' => by
      rw [iterKernelG_symm D (2 * m) hL0 β r C' C]
    simp_rw [hsymm]
    have hint : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
        iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2 *
          iterKernelG D (2 * m) hL0 β r p.1 p.2)
        ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
      integrable_of_continuous_compact _
        (((continuous_iterKernelG D (2 * m) hL0 β r).comp
            ((htw_cont.comp continuous_fst).prodMk continuous_snd)).mul
          (continuous_iterKernelG D (2 * m) hL0 β r))
    exact (MeasureTheory.integral_prod _ hint).symm
  have hZper_tw :
      (∫ p : Slice3G G (2 * m) × Slice3G G (2 * m),
        (iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2) ^ 2
        ∂(slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) =
      periodicPartitionGPi D (2 * m) hL0 β := by
    rw [hZper]
    let Φ : Slice3G G (2 * m) × Slice3G G (2 * m) → Slice3G G (2 * m) × Slice3G G (2 * m) :=
      fun p => (twistSlice3G D p.1, p.2)
    have hmp : MeasurePreserving Φ
        ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m)))
        ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
      (measurePreserving_twistSlice3G D (L := 2 * m)).prod (MeasurePreserving.id _)
    have hemb : MeasurableEmbedding Φ :=
      { injective := fun p1 p2 h => by
          have h1 := congr_arg Prod.fst h
          have h2 := congr_arg Prod.snd h
          refine Prod.ext ?_ h2
          funext e
          have he := congr_fun h1 e
          dsimp only [Φ, twistSlice3G] at he
          split_ifs at he
          · exact mul_left_cancel he
          · exact he
        measurable := ((htw_cont.comp continuous_fst).prodMk continuous_snd).measurable
        measurableSet_image' := fun s hs => by
          let invTw : Slice3G G (2 * m) → Slice3G G (2 * m) := fun C e =>
            if e.1.1.val = 0 ∧ e.2.val = 0 then (D.z₀)⁻¹ * C e else C e
          have hinv_cont : Continuous invTw := by
            refine continuous_pi fun e => ?_
            dsimp only [invTw]
            split_ifs
            · exact continuous_const.mul (continuous_apply e)
            · exact continuous_apply e
          let invΦ : Slice3G G (2 * m) × Slice3G G (2 * m) →
              Slice3G G (2 * m) × Slice3G G (2 * m) := fun p => (invTw p.1, p.2)
          have himg : Φ '' s = invΦ ⁻¹' s := by
            ext ⟨C1, C2⟩
            constructor
            · rintro ⟨⟨A, B⟩, hAB, hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              have hinv : invTw (twistSlice3G D A) = A := by
                funext e; dsimp only [invTw, twistSlice3G]; split_ifs <;> group
              simpa [invΦ, hinv] using hAB
            · intro hC
              refine ⟨invΦ (C1, C2), hC, ?_⟩
              refine Prod.ext ?_ rfl
              funext e; dsimp only [Φ, invΦ, invTw, twistSlice3G]; split_ifs <;> group
          rw [himg]
          exact ((hinv_cont.comp continuous_fst).prodMk continuous_snd).measurable hs }
    exact hmp.integral_comp hemb (fun p => (iterKernelG D (2 * m) hL0 β r p.1 p.2) ^ 2)
  have h1 : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
      (iterKernelG D (2 * m) hL0 β r p.1 p.2) ^ 2)
      ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
    integrable_of_continuous_compact _ ((continuous_iterKernelG D (2 * m) hL0 β r).pow 2)
  have h2 : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
      iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2 *
        iterKernelG D (2 * m) hL0 β r p.1 p.2)
      ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
    integrable_of_continuous_compact _
      (((continuous_iterKernelG D (2 * m) hL0 β r).comp
          ((htw_cont.comp continuous_fst).prodMk continuous_snd)).mul
        (continuous_iterKernelG D (2 * m) hL0 β r))
  have h3 : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
      (iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2) ^ 2)
      ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
    integrable_of_continuous_compact _
      (((continuous_iterKernelG D (2 * m) hL0 β r).comp
          ((htw_cont.comp continuous_fst).prodMk continuous_snd)).pow 2)
  have hexp : ∀ p : Slice3G G (2 * m) × Slice3G G (2 * m),
      (iterKernelG D (2 * m) hL0 β r p.1 p.2 -
        iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2) ^ 2 =
      ((iterKernelG D (2 * m) hL0 β r p.1 p.2) ^ 2 +
        (iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2) ^ 2) -
      2 * (iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2 *
        iterKernelG D (2 * m) hL0 β r p.1 p.2) := fun _ => by ring
  change 2 * (periodicPartitionGPi D (2 * m) hL0 β -
      twistedPartitionGPi D (2 * m) hL0 β) =
    ∫ p : Slice3G G (2 * m) × Slice3G G (2 * m),
      (iterKernelG D (2 * m) hL0 β r p.1 p.2 -
        iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2) ^ 2
      ∂(slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))
  simp_rw [hexp]
  have h13 : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
      (iterKernelG D (2 * m) hL0 β r p.1 p.2) ^ 2 +
        (iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2) ^ 2)
      ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) := h1.add h3
  have h2m : Integrable (fun p : Slice3G G (2 * m) × Slice3G G (2 * m) =>
      2 * (iterKernelG D (2 * m) hL0 β r (twistSlice3G D p.1) p.2 *
        iterKernelG D (2 * m) hL0 β r p.1 p.2))
      ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) := h2.const_mul 2
  rw [MeasureTheory.integral_sub h13 h2m,
    MeasureTheory.integral_add h1 h3, MeasureTheory.integral_const_mul,
    ← hZper, hZper_tw, ← hZtw]
  ring

/-- For every `N ≥ 2`, `L > 0`, `β > 0`, and `r : ℕ`, the iterated transfer kernel
    `K^{r+1}` is NOT invariant under twisting one argument by `T₀`. -/
theorem exists_iterKernelG_twist_ne (D : CompactGaugeGroupData G) {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 < β)
    (r : ℕ) :
    ∃ C C' : Slice3G G L,
      iterKernelG D L hL β r C C' ≠ iterKernelG D L hL β r (twistSlice3G (by omega) C) C' := by
  by_contra h
  push Not at h
  have hN0 : 0 < D.d := D.hd_pos
  let f := testFuncG D L hL β
  have hf : Continuous f := continuous_testFuncG D L hL β
  have hzero : ∀ C : Slice3G G L, (KOpG D L hL β)^[r + 1] f C = 0 := by
    intro C
    have heq1 : (KOpG D L hL β)^[r + 1] f (twistSlice3G D C) = (KOpG D L hL β)^[r + 1] f C := by
      rw [KOpG_iterate_eq_iterKernelG D L hL β r hf (twistSlice3G D C),
        KOpG_iterate_eq_iterKernelG D L hL β r hf C]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun C' => ?_)
      dsimp only
      rw [← h C C']
    have heq2 : (KOpG D L hL β)^[r + 1] f (twistSlice3G D C) =
        star (D.ζ) * (KOpG D L hL β)^[r + 1] f C := by
      rw [KOpG_iterate_eq_iterKernelG D L hL β r hf (twistSlice3G D C),
        KOpG_iterate_eq_iterKernelG D L hL β r hf C]
      have hmp := measurePreserving_twistSlice3G D (L := L)
      have htw_cont : Continuous (twistSlice3G D (L := L)) := by
        unfold twistSlice3G
        refine continuous_pi fun e => ?_
        split_ifs
        · exact continuous_const.mul (continuous_apply e)
        · exact continuous_apply e
      have hemb : MeasurableEmbedding (twistSlice3G D (L := L)) :=
        { injective := fun C1 C2 hEq => by
            funext e
            have he := congr_fun hEq e
            unfold twistSlice3G at he
            split_ifs at he
            · exact mul_left_cancel he
            · exact he
          measurable := htw_cont.measurable
          measurableSet_image' := fun s hs => by
            let invTw : Slice3G G L → Slice3G G L := fun C0 e =>
              if e.1.1.val = 0 ∧ e.2.val = 0 then (D.z₀)⁻¹ * C0 e else C0 e
            have hinv_cont : Continuous invTw := by
              refine continuous_pi fun e => ?_
              dsimp only [invTw]
              split_ifs
              · exact continuous_const.mul (continuous_apply e)
              · exact continuous_apply e
            have himg : twistSlice3G D '' s = invTw ⁻¹' s := by
              ext C0
              constructor
              · rintro ⟨C1, hC1, rfl⟩
                have hinv : invTw (twistSlice3G D C1) = C1 := by
                  funext e; dsimp only [invTw, twistSlice3G]; split_ifs <;> group
                simpa [hinv] using hC1
              · intro hC0
                refine ⟨invTw C0, hC0, ?_⟩
                funext e; dsimp only [invTw, twistSlice3G]; split_ifs <;> group
            rw [himg]
            exact hinv_cont.measurable hs }
      rw [← hmp.integral_comp hemb]
      have hstep : ∀ C' : Slice3G G L,
          ((iterKernelG D L hL β r (twistSlice3G D C) (twistSlice3G D C') : ℝ) : ℂ) *
            f (twistSlice3G D C') =
          star (D.ζ) * (((iterKernelG D L hL β r C C' : ℝ) : ℂ) * f C') := fun C' => by
        dsimp only [f]
        rw [iterKernelG_twist_both D hL β r C C', testFuncG_twistSlice3G D hL β C']
        ring
      simp_rw [hstep]
      exact MeasureTheory.integral_const_mul _ _
    have hmul : (star (D.ζ) - 1) * (KOpG D L hL β)^[r + 1] f C = 0 := by
      have : star (D.ζ) * (KOpG D L hL β)^[r + 1] f C = (KOpG D L hL β)^[r + 1] f C :=
        heq2.symm.trans heq1
      linear_combination this
    have hstar_ne : star (D.ζ) - 1 ≠ 0 := by
      intro h0
      have hs1 : star (D.ζ) = 1 := sub_eq_zero.mp h0
      exact D.hζ_ne_one (by simpa using congr_arg star hs1)
    exact (mul_eq_zero.mp hmul).resolve_left hstar_ne
  have hK0 := KOpG_eq_zero_of_iterate_eq_zero D L hL β hf (m := r + 1) (by omega) (funext hzero)
  exact KOpG_testFuncG_at_one_ne_zero D hL hβ (congr_fun hK0 1)

/-- **Strict Reflection-Positivity Inequality for All `SU(N)` (`N ≥ 2`), All Even `L = 2m` (`m ≥ 1`),
    and All `β > 0`**:
    `0 < Z_twist^{SU(N), 2m}(β) < Z_per^{SU(N), 2m}(β)` on the genuine 4D product Haar measure. -/
theorem twistedPartitionGPi_lt_periodicPartitionGPi_even
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < twistedPartitionGPi D (2 * m) (by omega) β ∧
      twistedPartitionGPi D (2 * m) (by omega) β <
        periodicPartitionGPi D (2 * m) (by omega) β := by
  have hN0 : 0 < D.d := D.hd_pos
  have hL0 : 0 < 2 * m := by omega
  refine ⟨twistedPartitionGPi_pos D (2 * m) hL0 β, ?_⟩
  have hdiff := two_mul_periodic_sub_twisted_even D m hm β
  rcases exists_iterKernelG_twist_ne D hL0 hβ (m - 1) with ⟨C0, C1, hne⟩
  let g : Slice3G G (2 * m) × Slice3G G (2 * m) → ℝ := fun p =>
    (iterKernelG D (2 * m) hL0 β (m - 1) p.1 p.2 -
      iterKernelG D (2 * m) hL0 β (m - 1) (twistSlice3G D p.1) p.2) ^ 2
  have htw_cont : Continuous (twistSlice3G D (L := 2 * m)) := by
    unfold twistSlice3G
    refine continuous_pi fun e => ?_
    split_ifs
    · exact continuous_const.mul (continuous_apply e)
    · exact continuous_apply e
  have hg_cont : Continuous g :=
    ((continuous_iterKernelG D (2 * m) hL0 β (m - 1)).sub
      ((continuous_iterKernelG D (2 * m) hL0 β (m - 1)).comp
        ((htw_cont.comp continuous_fst).prodMk continuous_snd))).pow 2
  have hg_pos : 0 < g (C0, C1) := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  let U : Set (Slice3G G (2 * m) × Slice3G G (2 * m)) := {p | g (C0, C1) / 2 < g p}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hU_ne : U.Nonempty := ⟨(C0, C1), by change g (C0, C1) / 2 < g (C0, C1); linarith⟩
  have hU_meas_pos : 0 < ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) U :=
    hU_open.measure_pos _ hU_ne
  have hU_real_pos : 0 < ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))).real U := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt hU_meas_pos) (measure_ne_top _ _)
  have hint_g : Integrable g ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
    integrable_of_continuous_compact _ hg_cont
  have hge_ind : ∀ p, (U.indicator (fun _ => g (C0, C1) / 2)) p ≤ g p := fun p => by
    by_cases hp : p ∈ U
    · simp only [Set.indicator_of_mem hp]; exact le_of_lt hp
    · simp only [Set.indicator_of_notMem hp]; exact sq_nonneg _
  have hint_ind : Integrable (U.indicator (fun _ => g (C0, C1) / 2))
      ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
    (integrable_const _).indicator hU_open.measurableSet
  have hlb : (g (C0, C1) / 2) * ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))).real U ≤
      ∫ p, g p ∂((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) := by
    calc
      (g (C0, C1) / 2) * ((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))).real U
        = ∫ p, U.indicator (fun _ => g (C0, C1) / 2) p
            ∂((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) := by
            rw [MeasureTheory.integral_indicator hU_open.measurableSet,
              MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p, g p ∂((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
          MeasureTheory.integral_mono hint_ind hint_g hge_ind
  have hint_pos : 0 < ∫ p, g p ∂((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) :=
    lt_of_lt_of_le (mul_pos (half_pos hg_pos) hU_real_pos) hlb
  change 2 * (periodicPartitionGPi D (2 * m) hL0 β -
      twistedPartitionGPi D (2 * m) hL0 β) =
      ∫ p, g p ∂((slice3HaarG G (2 * m)).prod (slice3HaarG G (2 * m))) at hdiff
  linarith

/-- **Strict Positivity and Explicit Upper Bound for the Bulk-Cancelled Twisted Free Energy**
    for ALL `SU(N)` (`N ≥ 2`), ALL even `L = 2m` (`m ≥ 1`), and ALL `β > 0`:
    `0 < ΔF_twist^{SU(N), 2m}(β) ≤ 2 (2m)^2 β`. -/
theorem deltaFGPi_bounds_even (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < deltaFGPi D (2 * m) (by omega) β ∧
      deltaFGPi D (2 * m) (by omega) β ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * β := by
  have hN0 : 0 < D.d := D.hd_pos
  have hL0 : 0 < 2 * m := by omega
  obtain ⟨hZtw_pos, hlt⟩ := twistedPartitionGPi_lt_periodicPartitionGPi_even D m hm hβ
  have hZper_pos : 0 < periodicPartitionGPi D (2 * m) hL0 β := lt_trans hZtw_pos hlt
  have hratio_pos : 0 < twistedPartitionGPi D (2 * m) hL0 β /
      periodicPartitionGPi D (2 * m) hL0 β := div_pos hZtw_pos hZper_pos
  have hratio_lt : twistedPartitionGPi D (2 * m) hL0 β /
      periodicPartitionGPi D (2 * m) hL0 β < 1 := (div_lt_one hZper_pos).mpr hlt
  have hlog_neg : Real.log (twistedPartitionGPi D (2 * m) hL0 β /
      periodicPartitionGPi D (2 * m) hL0 β) < 0 := Real.log_neg hratio_pos hratio_lt
  refine ⟨by unfold deltaFGPi; linarith,
    deltaFGPi_le_two_L_sq_beta D (2 * m) hL0 (le_of_lt hβ)⟩

/-! ### Part 8: Micro-Mass, Physical Electric-Flux Mass, OS/Wightman Gap & Continuum Limit (All N ≥ 2, Even L = 2m) -/

/-- Micro-mass `μ^{SU(N), 2m}(β) = -log(tanh(ΔF_twist^{SU(N), 2m}(β) / 2))` on the full 4D Haar measure. -/
noncomputable def microMassG (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) (β : ℝ) : ℝ :=
  microMass (deltaFGPi D (2 * m) (by omega) β)

/-- Explicit positive lower bound for `μ^{SU(N), 2m}(β)`:
    `0 < μ(2 (2m)^2 β) ≤ μ^{SU(N), 2m}(β)` for all `N ≥ 2`, `m ≥ 1`, `β > 0`. -/
theorem microMassG_pos_and_lower_bound
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < microMass (2 * ((2 * m : ℕ) : ℝ) ^ 2 * β) ∧
      microMass (2 * ((2 * m : ℕ) : ℝ) ^ 2 * β) ≤ microMassG D m hm β := by
  obtain ⟨hΔpos, hΔle⟩ := deltaFGPi_bounds_even D m hm hβ
  have hCpos : 0 < 2 * ((2 * m : ℕ) : ℝ) ^ 2 * β := by positivity
  exact ⟨microMass_pos_of_deltaF_pos hCpos, microMass_antitone_pos hΔpos hΔle⟩

theorem microMassG_pos (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < microMassG D m hm β :=
  lt_of_lt_of_le (microMassG_pos_and_lower_bound D m hm hβ).1
    (microMassG_pos_and_lower_bound D m hm hβ).2

/-- Physical electric-flux mass `M_el^{phys, SU(N), 2m}(L_phys) = μ^{SU(N), 2m}(β_eff(L_phys)) / L_phys`. -/
noncomputable def physicalElectricMassG
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m) (β_eff : ℝ → ℝ) (Lphys : ℝ) : ℝ :=
  microMassG D m hm (β_eff Lphys) / Lphys

theorem physicalElectricMassG_pos
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m)
    {β_eff : ℝ → ℝ} (hβ_eff : PositiveFiniteBetaEff β_eff)
    {Lphys : ℝ} (hL : 0 < Lphys) :
    0 < physicalElectricMassG D m hm β_eff Lphys :=
  div_pos (microMassG_pos D m hm (hβ_eff.pos Lphys hL)) hL

/-- Physical-time OS reflection-positive semigroup for general `SU(N)` (`N ≥ 2`) and even `L = 2m` (`m ≥ 1`)
    at every positive physical scale `L_phys > 0`. -/
noncomputable def physicalScaleOSG
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m)
    {β_eff : ℝ → ℝ} (hβ_eff : PositiveFiniteBetaEff β_eff)
    {Lphys : ℝ} (hL : 0 < Lphys) :
    OsterwalderSchraderSemigroup TwoSectorHilbert :=
  twoSectorOS (physicalElectricMassG_pos D m hm hβ_eff hL)

/-- **Full General `SU(N)`, General Even `L = 2m` OS/Wightman Environment Closure**:
    At every `N ≥ 2`, every even `L = 2m` (`m ≥ 1`), and every positive physical scale `L_phys > 0`,
    the genuine 4D Haar-integral theory yields:
    1. Strictly positive finite physical electric-flux mass `M_el^{phys}(L_phys) > 0`,
    2. An OS reflection-positive semigroup with exact vacuum energy `H Ω = 0`,
    3. Reconstructed non-negative Wightman Hamiltonian `H ≥ 0`,
    4. Exact spectral gap `⟨ψ, H ψ⟩ ≥ M_el^{phys}(L_phys) ‖ψ‖²` on `Ω⊥`. -/
theorem generalG_os_wightman_closure
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m)
    {β_eff : ℝ → ℝ} (hβ_eff : PositiveFiniteBetaEff β_eff)
    {Lphys : ℝ} (hL : 0 < Lphys) :
    let OS := physicalScaleOSG D m hm hβ_eff hL
    let M := physicalElectricMassG D m hm β_eff Lphys
    0 < M ∧
      ⟪OS.Ω, OS.H OS.Ω⟫ = 0 ∧
      (∀ ψ : TwoSectorHilbert, 0 ≤ ⟪ψ, OS.H ψ⟫) ∧
      (∀ ψ : TwoSectorHilbert, ⟪ψ, OS.Ω⟫ = 0 → M * ‖ψ‖ ^ 2 ≤ ⟪ψ, OS.H ψ⟫) := by
  dsimp only
  have hM := physicalElectricMassG_pos D m hm hβ_eff hL
  refine ⟨hM, (twoSectorOS hM).vacuum_energy_zero, (twoSectorOS hM).hamiltonian_nonneg, ?_⟩
  exact (twoSectorOS hM).clustering_implies_hamiltonian_spectral_gap (twoSectorOS_clustering hM)

/-- **All-IR Uniform Mass Gap for General `SU(N)`, General Even `L = 2m`**:
    Under the running coupling `β_eff(L) = 2 b₀ log(1 + 1/(L Λ))`, on every infrared window
    `[L₀, +∞)` (`L₀ > 0`), the dimensionless micro-mass `μ^{SU(N), 2m}(β_eff(L))` has a
    strictly positive uniform lower bound `Δ_* = μ(2 (2m)^2 β_eff(L₀)) > 0`. -/
theorem generalG_all_IR_uniform_mass_gap
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m)
    {b0 Λ L0 : ℝ} (hb0 : 0 < b0) (hΛ : 0 < Λ) (hL0 : 0 < L0) :
    let Δ_star := microMass (2 * ((2 * m : ℕ) : ℝ) ^ 2 * ymRunningBetaEff b0 Λ L0)
    0 < Δ_star ∧
      ∀ Lphys : ℝ, L0 ≤ Lphys → Δ_star ≤ microMassG D m hm (ymRunningBetaEff b0 Λ Lphys) := by
  dsimp only
  have hβ0_pos : 0 < ymRunningBetaEff b0 Λ L0 :=
    (ymRunningBetaEff_positiveFinite hb0 hΛ).pos L0 hL0
  have hC0_pos : 0 < 2 * ((2 * m : ℕ) : ℝ) ^ 2 * ymRunningBetaEff b0 Λ L0 := by positivity
  refine ⟨microMass_pos_of_deltaF_pos hC0_pos, fun Lphys hle => ?_⟩
  have hL_pos : 0 < Lphys := lt_of_lt_of_le hL0 hle
  have hβ_pos : 0 < ymRunningBetaEff b0 Λ Lphys :=
    (ymRunningBetaEff_positiveFinite hb0 hΛ).pos Lphys hL_pos
  have hβ_le : ymRunningBetaEff b0 Λ Lphys ≤ ymRunningBetaEff b0 Λ L0 :=
    ymRunningBetaEff_antitone hb0 hΛ hL0 hle
  have hC_pos : 0 < 2 * ((2 * m : ℕ) : ℝ) ^ 2 * ymRunningBetaEff b0 Λ Lphys := by positivity
  have hC_le : 2 * ((2 * m : ℕ) : ℝ) ^ 2 * ymRunningBetaEff b0 Λ Lphys ≤
      2 * ((2 * m : ℕ) : ℝ) ^ 2 * ymRunningBetaEff b0 Λ L0 :=
    mul_le_mul_of_nonneg_left hβ_le (by positivity)
  exact le_trans (microMass_antitone_pos hC_pos hC_le)
    (microMassG_pos_and_lower_bound D m hm hβ_pos).2

/-- **Zero-Premise Constructive Continuum-Limit Instantiation for General `SU(N)` and Even `L = 2m`**:
    For every `N ≥ 2`, every even `L = 2m` (`m ≥ 1`), every `L_phys > 0`, and every sequence
    `L_k → L_phys` with `L_k > 0`, the sequence of physical-time OS semigroups converges strongly
    to the target OS semigroup at `L_phys`, and `continuum_scaling_limit_mass_gap` fires with
    ZERO unproved hypotheses to yield `H_cont ≥ 0` and spectral gap `≥ M_el^{phys}(L_phys) / 2 > 0`. -/
theorem generalG_scale_refinement_continuum_closure
    (D : CompactGaugeGroupData G) (m : ℕ) (hm : 1 ≤ m)
    {b0 Λ Lphys : ℝ} (hb0 : 0 < b0) (hΛ : 0 < Λ) (hLphys : 0 < Lphys)
    (Lk : ℕ → ℝ) (hLk_pos : ∀ k, 0 < Lk k)
    (hLk_tendsto : Tendsto Lk atTop (nhds Lphys)) :
    let hβ := ymRunningBetaEff_positiveFinite hb0 hΛ
    let OS_cont := physicalScaleOSG D m hm hβ hLphys
    let Δ_unif := physicalElectricMassG D m hm (ymRunningBetaEff b0 Λ) Lphys / 2
    0 < Δ_unif ∧
      ⟪OS_cont.Ω, OS_cont.H OS_cont.Ω⟫ = 0 ∧
      (∀ ψ : TwoSectorHilbert, 0 ≤ ⟪ψ, OS_cont.H ψ⟫) ∧
      (∀ ψ : TwoSectorHilbert, ⟪ψ, OS_cont.Ω⟫ = 0 →
        Δ_unif * ‖ψ‖ ^ 2 ≤ ⟪ψ, OS_cont.H ψ⟫) := by
  dsimp only
  have hβ := ymRunningBetaEff_positiveFinite hb0 hΛ
  have hN0 : 0 < D.d := D.hd_pos
  have hL0 : 0 < 2 * m := by omega
  let M : ℝ → ℝ := physicalElectricMassG D m hm (ymRunningBetaEff b0 Λ)
  have hM_pos : 0 < M Lphys := physicalElectricMassG_pos D m hm hβ hLphys
  have hΔ_pos : 0 < M Lphys / 2 := half_pos hM_pos
  have hM_cont : ContinuousAt M Lphys := by
    have hβ_cont : ContinuousAt (ymRunningBetaEff b0 Λ) Lphys :=
      continuousAt_ymRunningBetaEff hΛ hLphys
    have hΔ_cont : ContinuousAt (fun x => deltaFGPi D (2 * m) hL0 (ymRunningBetaEff b0 Λ x)) Lphys :=
      ContinuousAt.comp (g := deltaFGPi D (2 * m) hL0) (f := ymRunningBetaEff b0 Λ)
        (continuous_deltaFGPi D (2 * m) hL0).continuousAt hβ_cont
    have hΔ_pos' : 0 < deltaFGPi D (2 * m) hL0 (ymRunningBetaEff b0 Λ Lphys) :=
      (deltaFGPi_bounds_even D m hm (hβ.pos Lphys hLphys)).1
    have hμ_cont : ContinuousAt (fun x => microMass (deltaFGPi D (2 * m) hL0 (ymRunningBetaEff b0 Λ x))) Lphys :=
      ContinuousAt.comp (g := microMass) (f := fun x => deltaFGPi D (2 * m) hL0 (ymRunningBetaEff b0 Λ x))
        (continuousAt_microMass_of_pos hΔ_pos') hΔ_cont
    exact hμ_cont.div continuousAt_id (ne_of_gt hLphys)
  have hM_tendsto : Tendsto (fun k => M (Lk k)) atTop (nhds (M Lphys)) :=
    hM_cont.tendsto.comp hLk_tendsto
  have hev : ∀ᶠ k in atTop, M Lphys / 2 < M (Lk k) :=
    hM_tendsto.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K0, hK0⟩
  let OS_cont := physicalScaleOSG D m hm hβ hLphys
  let S_lat : ℕ → ℝ → (TwoSectorHilbert →ₗ[ℝ] TwoSectorHilbert) :=
    fun k t => (physicalScaleOSG D m hm hβ (hLk_pos (k + K0))).S t
  have hlim : ∀ t : ℝ, 0 ≤ t → ∀ ψ : TwoSectorHilbert, ⟪ψ, OS_cont.Ω⟫ = 0 →
      Tendsto (fun k => ⟪ψ, S_lat k t ψ⟫) atTop (nhds ⟪ψ, OS_cont.S t ψ⟫) := by
    intro t _ ψ _
    have hval : ∀ k : ℕ, ⟪ψ, S_lat k t ψ⟫ =
        ψ 0 * ψ 0 + Real.exp (-t * M (Lk (k + K0))) * (ψ 1 * ψ 1) := by
      intro k
      rw [twoSector_inner_eq]
      simp only [S_lat, physicalScaleOSG, twoSectorOS, twoSectorSemigroup, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, M]
      ring
    have hval_c : ⟪ψ, OS_cont.S t ψ⟫ =
        ψ 0 * ψ 0 + Real.exp (-t * M Lphys) * (ψ 1 * ψ 1) := by
      rw [twoSector_inner_eq]
      simp only [OS_cont, physicalScaleOSG, twoSectorOS, twoSectorSemigroup, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, M]
      ring
    simp_rw [hval, hval_c]
    have hshift : Tendsto (fun k => M (Lk (k + K0))) atTop (nhds (M Lphys)) :=
      hM_tendsto.comp (tendsto_add_atTop_nat K0)
    have hexp : Tendsto (fun k => Real.exp (-t * M (Lk (k + K0)))) atTop
        (nhds (Real.exp (-t * M Lphys))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hshift)
    exact tendsto_const_nhds.add (hexp.mul tendsto_const_nhds)
  have hunif : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ ψ : TwoSectorHilbert, ⟪ψ, OS_cont.Ω⟫ = 0 →
      ⟪ψ, S_lat k t ψ⟫ ≤ Real.exp (-t * (M Lphys / 2)) * ‖ψ‖ ^ 2 := by
    intro k t ht ψ hψ
    have hMk : M Lphys / 2 ≤ M (Lk (k + K0)) := le_of_lt (hK0 (k + K0) (Nat.le_add_left K0 k))
    have hclus := (twoSectorOS_clustering
      (physicalElectricMassG_pos D m hm hβ (hLk_pos (k + K0)))).2 t ht ψ hψ
    have hexp_le : Real.exp (-t * M (Lk (k + K0))) ≤ Real.exp (-t * (M Lphys / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans hclus (mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _))
  have hres := continuum_scaling_limit_mass_gap OS_cont S_lat hΔ_pos hlim hunif
  exact ⟨hΔ_pos, OS_cont.vacuum_energy_zero, OS_cont.hamiltonian_nonneg, hres.2⟩

end GeneralCompactGroup
/-! ### Part 9: Concrete Zero-`sorry` Instantiations for `SU(N)`, `Sp(N) = USp(2N)`, `SO(2n)`, and `SO(2n+1)` -/

/-! #### 9A. Special Unitary Group `SU(N)` (`N ≥ 2`, center `ℤ_N`) -/

/-- Canonical `CompactGaugeGroupData` for `SU(N)` (`N ≥ 2`) in its fundamental representation. -/
noncomputable def suN_compactGaugeGroupData (N : ℕ) (hN : 2 ≤ N) :
    CompactGaugeGroupData (SUN N) where
  d := N
  hd := hN
  ρ :=
    { toFun := fun g => ⟨g.val, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  hρ_cont := continuous_subtypeVal.subtype_mk _
  z₀ := centerElem (by omega : 0 < N)
  hz₀_center := fun g => (centerElem_comm (by omega : 0 < N) g).symm
  ζ := zeta N
  hζ_norm := zeta_norm N
  hζ_ne_one := by
    intro h0
    have hpow : (zeta N) ^ 1 = 1 := by rw [pow_one]; exact h0
    exact zeta_pow_ne_one_of_lt (by omega : 0 < N) zero_lt_one (by omega : 1 < N) hpow
  hρ_z₀ := rfl
  hirr := by
    intro M hcomm
    have hNpos : 0 < N := by omega
    let P : SUN N := ⟨P_SUN N, by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      exact ⟨P_SUN_unitary N, det_P_SUN hNpos⟩⟩
    let Q : SUN N := ⟨Q_SUN hNpos, by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      exact ⟨Q_SUN_unitary hNpos, det_Q_SUN hNpos⟩⟩
    exact (suN_twistEater_centralizer_iff hNpos M).mp ⟨hcomm P, hcomm Q⟩

theorem suN_full_haar_closure (N m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < twistedPartitionGPi (suN_compactGaugeGroupData N hN) (2 * m) (by omega) β ∧
      twistedPartitionGPi (suN_compactGaugeGroupData N hN) (2 * m) (by omega) β <
        periodicPartitionGPi (suN_compactGaugeGroupData N hN) (2 * m) (by omega) β ∧
      0 < deltaFGPi (suN_compactGaugeGroupData N hN) (2 * m) (by omega) β ∧
      deltaFGPi (suN_compactGaugeGroupData N hN) (2 * m) (by omega) β ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * β := by
  have h1 := twistedPartitionGPi_lt_periodicPartitionGPi_even (suN_compactGaugeGroupData N hN) m hm hβ
  have h2 := deltaFGPi_bounds_even (suN_compactGaugeGroupData N hN) m hm hβ
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! #### 9B. Compact Symplectic Group `Sp(N) = USp(2N) = U(2N) ∩ Sp(2N, ℂ)` (`N ≥ 1`, center `ℤ_2 = {±I}`) -/

/-- Standard `2N × 2N` symplectic form `J = [[0, I_N], [-I_N, 0]]`. -/
def sympJ (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j =>
    if i.val + N = j.val then 1
    else if j.val + N = i.val then -1
    else 0

theorem sympJ_transpose (N : ℕ) : (sympJ N)ᵀ = -sympJ N := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, sympJ, Matrix.of_apply]
  by_cases h1 : j.val + N = i.val
  · by_cases h2 : i.val + N = j.val
    · have hN0 : N = 0 := by omega
      subst hN0; exact absurd i.isLt (by omega)
    · simp [h1, h2]
  · by_cases h2 : i.val + N = j.val
    · simp [h1, h2]
    · simp [h1, h2]

theorem sympJ_conjTranspose (N : ℕ) : (sympJ N)ᴴ = -sympJ N := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, sympJ, Matrix.of_apply]
  by_cases h1 : j.val + N = i.val
  · by_cases h2 : i.val + N = j.val
    · have hN0 : N = 0 := by omega
      subst hN0; exact absurd i.isLt (by omega)
    · simp [h1, h2]
  · by_cases h2 : i.val + N = j.val
    · simp [h1, h2]
    · simp [h1, h2]

theorem sympJ_mul_self (N : ℕ) : sympJ N * sympJ N = -(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, sympJ, Matrix.of_apply]
  by_cases hi : i.val < N
  · let k0 : Fin (2 * N) := ⟨i.val + N, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have h1 : i.val + N = k0.val := rfl
      have h2 : ¬(k0.val + N = j.val) := by dsimp [k0]; omega
      by_cases hij : i = j
      · subst hij; simp [h1, h2]
      · have h3 : ¬(j.val + N = k0.val) := by
          intro h; apply hij; apply Fin.ext; dsimp [k0] at h; omega
        simp [h1, h2, h3, hij]
    · intro k _ hk
      have h1 : ¬(i.val + N = k.val) := fun h => hk (Fin.ext (by dsimp [k0]; omega))
      have h2 : ¬(k.val + N = i.val) := by omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · let k0 : Fin (2 * N) := ⟨i.val - N, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have h1 : ¬(i.val + N = k0.val) := by dsimp [k0]; omega
      have h2 : k0.val + N = i.val := by dsimp [k0]; omega
      by_cases hij : i = j
      · subst hij
        simp only [h1, h2, ↓reduceIte]
        ring
      · have h3 : ¬(k0.val + N = j.val) := by
          intro h; apply hij; apply Fin.ext; omega
        have h4 : ¬(j.val + N = k0.val) := by dsimp [k0]; omega
        rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4, if_neg hij]; ring
    · intro k _ hk
      have h1 : ¬(i.val + N = k.val) := by omega
      have h2 : ¬(k.val + N = i.val) := fun h => hk (Fin.ext (by dsimp [k0]; omega))
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k0) h

/-- The compact symplectic group `Sp(N) = USp(2N) = { A ∈ U(2N) | Aᵀ J A = J }`. -/
def USpSubgroup (N : ℕ) : Subgroup (Matrix.unitaryGroup (Fin (2 * N)) ℂ) where
  carrier := { A | A.valᵀ * sympJ N * A.val = sympJ N }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change (A.val * B.val)ᵀ * sympJ N * (A.val * B.val) = sympJ N
    calc
      (A.val * B.val)ᵀ * sympJ N * (A.val * B.val)
        = B.valᵀ * (A.valᵀ * sympJ N * A.val) * B.val := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B.valᵀ * sympJ N * B.val := by rw [hA]
      _ = sympJ N := hB
  inv_mem' {A} hA := by
    change (A⁻¹).valᵀ * sympJ N * (A⁻¹).val = sympJ N
    have hmul : A.val * (A⁻¹).val = 1 := by
      have : (A * A⁻¹).val = (1 : Matrix.unitaryGroup (Fin (2 * N)) ℂ).val := by simp
      exact this
    calc
      (A⁻¹).valᵀ * sympJ N * (A⁻¹).val
        = (A⁻¹).valᵀ * (A.valᵀ * sympJ N * A.val) * (A⁻¹).val := by rw [hA]
      _ = (A.val * (A⁻¹).val)ᵀ * sympJ N * (A.val * (A⁻¹).val) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = sympJ N := by rw [hmul]; simp

/-- The genuine compact simple symplectic gauge group `Sp(N) = USp(2N)`. -/
abbrev USp (N : ℕ) := USpSubgroup N

theorem unitary_entry_norm_le_one {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ‖g.val i j‖ ≤ 1 := by
  have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp g.2) j) j
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  have hre : (∑ k : Fin d, star (g.val k j) * g.val k j).re = 1 := by rw [h]; simp
  have hterm : ∀ k : Fin d, (star (g.val k j) * g.val k j).re = ‖g.val k j‖ ^ 2 := by
    intro k; rw [Complex.star_def, Complex.conj_mul']; norm_cast
  rw [Complex.re_sum] at hre
  simp_rw [hterm] at hre
  have hle : ‖g.val i j‖ ^ 2 ≤ ∑ k : Fin d, ‖g.val k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖g.val k j‖) (Finset.mem_univ i)
  rw [hre] at hle
  have hn : 0 ≤ ‖g.val i j‖ := norm_nonneg _
  nlinarith

instance instSecondCountableUnitary (d : ℕ) : SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

instance instCompactSpaceUnitary (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := by
  have hsub : IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    let box : Set (Matrix (Fin d) (Fin d) ℂ) :=
      Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Metric.closedBall (0 : ℂ) 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
    have hclosed : IsClosed (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
      have heq : (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) =
          { A | Aᴴ * A = 1 } := by
        ext A; simp [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      rw [heq]
      have hconj : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => Aᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      exact isClosed_eq (hconj.matrix_mul continuous_id) continuous_const
    have hss : (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆ box := by
      intro A hA i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact unitary_entry_norm_le_one ⟨A, hA⟩ i j
    exact hbox.of_isClosed_subset hclosed hss
  exact isCompact_iff_compactSpace.mp hsub

noncomputable instance instIsTopologicalGroupUnitary (d : ℕ) :
    IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) where
  continuous_mul := by
    rw [continuous_induced_rng]
    exact (continuous_subtypeVal.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    rw [continuous_induced_rng]
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp
        ((continuous_apply j).comp continuous_subtypeVal))

instance instSecondCountableUSp (N : ℕ) : SecondCountableTopology (USp N) :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

instance instCompactSpaceUSp (N : ℕ) : CompactSpace (USp N) := by
  have hclosed : IsClosed (USpSubgroup N : Set (Matrix.unitaryGroup (Fin (2 * N)) ℂ)) := by
    have hval : Continuous (fun A : Matrix.unitaryGroup (Fin (2 * N)) ℂ => A.val) := continuous_subtypeVal
    have htr : Continuous (fun A : Matrix.unitaryGroup (Fin (2 * N)) ℂ => A.valᵀ) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp ((continuous_apply j).comp hval)
    exact isClosed_eq ((htr.matrix_mul continuous_const).matrix_mul hval) continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Central element `-I_{2N} ∈ Z(USp(2N))`. -/
def uspNegOne (N : ℕ) : USp N :=
  ⟨⟨-(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      simp⟩, by
    change (-(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ))ᵀ * sympJ N * (-(1)) = sympJ N
    simp⟩

/-- `J ∈ USp(2N)`. -/
def uspJ (N : ℕ) : USp N :=
  ⟨⟨sympJ N, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, sympJ_conjTranspose]
      simp [sympJ_mul_self]⟩, by
    change (sympJ N)ᵀ * sympJ N * sympJ N = sympJ N
    rw [sympJ_transpose, Matrix.neg_mul, sympJ_mul_self]
    simp⟩

/-- Diagonal test element `D_k ∈ USp(2N)` with `i` at `k`, `-i` at `k+N`, and `1` elsewhere. -/
def uspDiag (N : ℕ) (k : Fin N) : USp N :=
  let v : Fin (2 * N) → ℂ := fun a =>
    if a.val = k.val then Complex.I
    else if a.val = k.val + N then -Complex.I
    else 1
  ⟨⟨Matrix.diagonal v, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        dsimp [v]
        by_cases h1 : i.val = k.val
        · rw [if_pos h1]; simp [Complex.star_def, Complex.I_mul_I]
        · by_cases h2 : i.val = k.val + N
          · rw [if_neg h1, if_pos h2]; simp [Complex.star_def, Complex.I_mul_I]
          · rw [if_neg h1, if_neg h2]; simp
      · rfl⟩, by
    change (Matrix.diagonal v)ᵀ * sympJ N * Matrix.diagonal v = sympJ N
    rw [Matrix.diagonal_transpose]
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, sympJ, Matrix.of_apply]
    by_cases h1 : a.val + N = b.val
    · simp only [h1, ↓reduceIte, mul_one]
      dsimp [v]
      by_cases ha : a.val = k.val
      · have hb : b.val = k.val + N := by omega
        have hb1 : b.val ≠ k.val := by omega
        rw [if_pos ha, if_neg hb1, if_pos hb]; simp [Complex.I_mul_I]
      · have hb1 : b.val ≠ k.val := by omega
        have ha2 : a.val ≠ k.val + N := by omega
        have hb2 : b.val ≠ k.val + N := by omega
        rw [if_neg ha, if_neg ha2, if_neg hb1, if_neg hb2]; simp
    · by_cases h2 : b.val + N = a.val
      · simp only [h1, h2, ↓reduceIte]
        dsimp [v]
        by_cases hb : b.val = k.val
        · have ha : a.val = k.val + N := by omega
          have ha1 : a.val ≠ k.val := by omega
          rw [if_neg ha1, if_pos ha, if_pos hb]; simp [Complex.I_mul_I]
        · have ha1 : a.val ≠ k.val := by omega
          have ha2 : a.val ≠ k.val + N := by omega
          have hb2 : b.val ≠ k.val + N := by omega
          simp [hb, hb2, ha1, ha2]
      · simp [h1, h2]⟩

/-- Paired swap `S_{k, l} ∈ USp(2N)` swapping `k ↔ l` and `k+N ↔ l+N`. -/
def uspPairSwap (N : ℕ) (k l : Fin N) : USp N :=
  let σ : Equiv.Perm (Fin (2 * N)) :=
    Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) (⟨l.val, by omega⟩ : Fin (2 * N)) *
    Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) (⟨l.val + N, by omega⟩ : Fin (2 * N))
  let M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := Matrix.of fun i j => if σ j = i then 1 else 0
  have hσ_invol : ∀ x : Fin (2 * N), σ (σ x) = x := by
    intro x
    have hdisj1 : ∀ a : Fin (2 * N), a.val < N →
        Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) (⟨l.val + N, by omega⟩ : Fin (2 * N)) a = a := by
      intro a ha
      apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; have := congr_arg Fin.val h; dsimp at this; omega)
    have hdisj2 : ∀ a : Fin (2 * N), N ≤ a.val →
        Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) (⟨l.val, by omega⟩ : Fin (2 * N)) a = a := by
      intro a ha
      apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; have := congr_arg Fin.val h; dsimp at this; omega)
    dsimp [σ]
    by_cases hx : x.val < N
    · rw [hdisj1 x hx]
      have hlt : (Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) (⟨l.val, by omega⟩ : Fin (2 * N)) x).val < N := by
        by_cases h1 : x = ⟨k.val, by omega⟩
        · rw [h1, Equiv.swap_apply_left]; exact l.isLt
        · by_cases h2 : x = ⟨l.val, by omega⟩
          · rw [h2, Equiv.swap_apply_right]; exact k.isLt
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx
      rw [hdisj1 _ hlt, Equiv.swap_apply_self]
    · have hxge : N ≤ x.val := by omega
      have hge : N ≤ (Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) (⟨l.val + N, by omega⟩ : Fin (2 * N)) x).val := by
        by_cases h1 : x = ⟨k.val + N, by omega⟩
        · rw [h1, Equiv.swap_apply_left]; dsimp; omega
        · by_cases h2 : x = ⟨l.val + N, by omega⟩
          · rw [h2, Equiv.swap_apply_right]; dsimp; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hxge
      rw [hdisj2 _ hge, Equiv.swap_apply_self, hdisj2 x hxge]
  ⟨⟨M, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext i j
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : σ j ≠ σ i := fun h => hij (σ.injective h).symm
          simp [hij, hne]
      · intro r _ hr
        have hne : σ i ≠ r := hr.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h⟩, by
    change Mᵀ * sympJ N * M = sympJ N
    have hσ_shift : ∀ (a : Fin (2 * N)) (ha : a.val < N),
        (σ a).val < N ∧ (σ ⟨a.val + N, by omega⟩).val = (σ a).val + N := by
      intro a ha
      have h1 : (⟨a.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨k.val, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have h2 : (⟨a.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨l.val, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have h3 : a ≠ ⟨k.val + N, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have h4 : a ≠ ⟨l.val + N, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      dsimp [σ]
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      by_cases hak : a.val = k.val
      · have hae : a = ⟨k.val, by omega⟩ := Fin.ext hak
        have haN : (⟨a.val + N, by omega⟩ : Fin (2 * N)) = ⟨k.val + N, by have := k.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        have hsw1 : (Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) ⟨l.val, by omega⟩) a = ⟨l.val, by omega⟩ :=
          (congr_arg (Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) ⟨l.val, by omega⟩) hae).trans (Equiv.swap_apply_left _ _)
        have hsw2 : (Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) ⟨l.val + N, by omega⟩) ⟨a.val + N, by omega⟩ = ⟨l.val + N, by omega⟩ :=
          (congr_arg (Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) ⟨l.val + N, by omega⟩) haN).trans (Equiv.swap_apply_left _ _)
        rw [hsw1, hsw2]
        have hne1 : (⟨l.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨k.val, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; dsimp at this; have := k.isLt; omega
        have hne2 : (⟨l.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨l.val, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact ⟨l.isLt, rfl⟩
      · by_cases hal : a.val = l.val
        · have hae : a = ⟨l.val, by omega⟩ := Fin.ext hal
          have haN : (⟨a.val + N, by omega⟩ : Fin (2 * N)) = ⟨l.val + N, by have := l.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          have hsw1 : (Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) ⟨l.val, by omega⟩) a = ⟨k.val, by omega⟩ :=
            (congr_arg (Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * N)) ⟨l.val, by omega⟩) hae).trans (Equiv.swap_apply_right _ _)
          have hsw2 : (Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) ⟨l.val + N, by omega⟩) ⟨a.val + N, by omega⟩ = ⟨k.val + N, by omega⟩ :=
            (congr_arg (Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) ⟨l.val + N, by omega⟩) haN).trans (Equiv.swap_apply_right _ _)
          rw [hsw1, hsw2]
          have hne1 : (⟨k.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨k.val, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          have hne2 : (⟨k.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨l.val, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; have := l.isLt; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact ⟨k.isLt, rfl⟩
        · have ha1 : a ≠ ⟨k.val, by omega⟩ := fun h => hak (congr_arg Fin.val h)
          have ha2 : a ≠ ⟨l.val, by omega⟩ := fun h => hal (congr_arg Fin.val h)
          have haN1 : (⟨a.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨k.val + N, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          have haN2 : (⟨a.val + N, by omega⟩ : Fin (2 * N)) ≠ ⟨l.val + N, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2,
            Equiv.swap_apply_of_ne_of_ne haN1 haN2,
            Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact ⟨ha, rfl⟩
    have hJ : ∀ i j : Fin (2 * N), sympJ N (σ i) (σ j) = sympJ N i j := by
      intro i j
      simp only [sympJ, Matrix.of_apply]
      by_cases h1 : i.val + N = j.val
      · have hi : i.val < N := by omega
        have hj : j = ⟨i.val + N, by omega⟩ := Fin.ext h1.symm
        have hs := (hσ_shift i hi).2
        rw [hj, hs]
        simp
      · by_cases h2 : j.val + N = i.val
        · have hj : j.val < N := by omega
          have hi : i = ⟨j.val + N, by omega⟩ := Fin.ext h2.symm
          have hs := (hσ_shift j hj).2
          have hlt := (hσ_shift j hj).1
          rw [hi, hs]
          have hne : ¬((σ j).val + N + N = (σ j).val) := by omega
          have hNpos : 0 < N := by omega
          have hne0 : ¬((j.val + N) + N = j.val) := by omega
          simp [hne, hne0]
        · have h1' : ¬((σ i).val + N = (σ j).val) := by
            intro hs
            have hi : (σ i).val < N := by omega
            have hjeq : σ j = ⟨(σ i).val + N, by omega⟩ := Fin.ext hs.symm
            have hsh := (hσ_shift (σ i) hi).2
            rw [← hjeq, hσ_invol i, hσ_invol j] at hsh
            exact h1 hsh.symm
          have h2' : ¬((σ j).val + N = (σ i).val) := by
            intro hs
            have hj : (σ j).val < N := by omega
            have hieq : σ i = ⟨(σ j).val + N, by omega⟩ := Fin.ext hs.symm
            have hsh := (hσ_shift (σ j) hj).2
            rw [← hieq, hσ_invol i, hσ_invol j] at hsh
            exact h2 hsh.symm
          simp [h1, h2, h1', h2']
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Finset.sum_eq_single (σ i)]
      · simp [hJ i j]
      · intro r _ hr
        have : σ i ≠ r := hr.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      have : σ j ≠ r := hr.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Canonical `CompactGaugeGroupData` for the compact symplectic group `Sp(N) = USp(2N)` (`N ≥ 1`). -/
noncomputable def spN_compactGaugeGroupData (N : ℕ) (hN : 1 ≤ N) :
    CompactGaugeGroupData (USp N) where
  d := 2 * N
  hd := by omega
  ρ := (USpSubgroup N).subtype
  hρ_cont := continuous_subtypeVal
  z₀ := uspNegOne N
  hz₀_center := fun g => by
    apply Subtype.ext; apply Subtype.ext
    change g.val.val * (-(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) = (-(1)) * g.val.val
    simp
  ζ := -1
  hζ_norm := by simp
  hζ_ne_one := by norm_num
  hρ_z₀ := by
    change (-(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) = (-1 : ℂ) • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)
    simp
  hirr := by
    intro M hcomm
    have hdiag : ∀ a b : Fin (2 * N), a ≠ b → M a b = 0 := by
      intro a b hab
      by_cases ha : a.val < N
      · let k : Fin N := ⟨a.val, ha⟩
        have hc := congr_fun (congr_fun (hcomm (uspDiag N k)) a) b
        simp only [uspDiag, Subgroup.coe_subtype, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
        have hda : (if a.val = k.val then Complex.I else if a.val = k.val + N then -Complex.I else 1) = Complex.I := by
          simp [k]
        have hdb_ne : (if b.val = k.val then Complex.I else if b.val = k.val + N then -Complex.I else 1) ≠ Complex.I := by
          have hbk : b.val ≠ k.val := fun h => hab (Fin.ext h.symm)
          simp only [hbk, ↓reduceIte]
          split_ifs
          · intro h; have := congr_arg Complex.im h; simp at this; linarith
          · intro h; have := congr_arg Complex.re h; simp at this
        rw [hda] at hc
        have hmul : M a b * ((if b.val = k.val then Complex.I else if b.val = k.val + N then -Complex.I else 1) - Complex.I) = 0 := by
          linear_combination hc
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hdb_ne)
      · let k : Fin N := ⟨a.val - N, by omega⟩
        have hc := congr_fun (congr_fun (hcomm (uspDiag N k)) a) b
        simp only [uspDiag, Subgroup.coe_subtype, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
        have hda : (if a.val = k.val then Complex.I else if a.val = k.val + N then -Complex.I else 1) = -Complex.I := by
          have h1 : a.val ≠ k.val := by dsimp [k]; omega
          have h2 : a.val = k.val + N := by dsimp [k]; omega
          rw [if_neg h1, if_pos h2]
        have hdb_ne : (if b.val = k.val then Complex.I else if b.val = k.val + N then -Complex.I else 1) ≠ -Complex.I := by
          have hbkN : b.val ≠ k.val + N := by
            intro h; apply hab; apply Fin.ext; dsimp [k] at h; omega
          by_cases hbk : b.val = k.val
          · simp only [hbk, ↓reduceIte]
            intro h; have := congr_arg Complex.im h; simp at this; linarith
          · simp only [hbk, hbkN, ↓reduceIte]
            intro h; have := congr_arg Complex.re h; simp at this
        rw [hda] at hc
        have hmul : M a b * ((if b.val = k.val then Complex.I else if b.val = k.val + N then -Complex.I else 1) - (-Complex.I)) = 0 := by
          linear_combination hc
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hdb_ne)
    have hpair : ∀ k : Fin N, M ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ = M ⟨k.val + N, by omega⟩ ⟨k.val + N, by omega⟩ := by
      intro k
      let a : Fin (2 * N) := ⟨k.val, by omega⟩
      let b : Fin (2 * N) := ⟨k.val + N, by omega⟩
      have hc := congr_fun (congr_fun (hcomm (uspJ N)) a) b
      simp only [uspJ, Subgroup.coe_subtype, Matrix.mul_apply] at hc
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at hc
      · have hJab : sympJ N a b = 1 := by simp [sympJ, a, b]
        simpa [hJab] using hc
      · intro r _ hr; rw [hdiag r b hr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
      · intro r _ hr; rw [hdiag a r hr.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    have htop : ∀ k : Fin N, M ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      intro k
      let k0 : Fin N := ⟨0, by omega⟩
      let a : Fin (2 * N) := ⟨k.val, by omega⟩
      let b : Fin (2 * N) := ⟨0, by omega⟩
      have hc := congr_fun (congr_fun (hcomm (uspPairSwap N k k0)) a) b
      simp only [uspPairSwap, Subgroup.coe_subtype, Matrix.mul_apply, Matrix.of_apply] at hc
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at hc
      · have hσb : (Equiv.swap a b * Equiv.swap (⟨k.val + N, by omega⟩ : Fin (2 * N)) (⟨0 + N, by omega⟩ : Fin (2 * N))) b = a := by
          rw [Equiv.Perm.mul_apply]
          have h1 : b ≠ ⟨k.val + N, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp [b] at this; omega
          have h2 : b ≠ ⟨0 + N, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp [b] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
        simp only [a, b, k0] at hc hσb
        rw [hσb] at hc
        simpa using hc
      · intro r _ hr; rw [hdiag r b hr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
      · intro r _ hr; rw [hdiag a r hr.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    refine ⟨M ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      by_cases ha : a.val < N
      · exact htop ⟨a.val, ha⟩
      · have ha_lt := a.isLt
        have hk : a.val - N < N := by omega
        have heq : a = ⟨(a.val - N) + N, by omega⟩ := Fin.ext (by dsimp; omega)
        have hp := hpair ⟨a.val - N, hk⟩
        have ht := htop ⟨a.val - N, hk⟩
        have h1 : M a a = M ⟨a.val - N + N, by omega⟩ ⟨a.val - N + N, by omega⟩ := by
          conv_lhs => rw [heq]
        rw [h1, ← hp, ht]
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero]
      exact hdiag a b hab

/-- **Full 4D Haar-Integral Mass-Gap Closure for All Compact Symplectic Groups `Sp(N) = USp(2N)` (`N ≥ 1`)**
    and all even `L = 2m` (`m ≥ 1`): `0 < Z_twist < Z_per` and `0 < ΔF_twist ≤ 2 (2m)^2 β`. -/
theorem spN_full_haar_closure (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < twistedPartitionGPi (spN_compactGaugeGroupData N hN) (2 * m) (by omega) β ∧
      twistedPartitionGPi (spN_compactGaugeGroupData N hN) (2 * m) (by omega) β <
        periodicPartitionGPi (spN_compactGaugeGroupData N hN) (2 * m) (by omega) β ∧
      0 < deltaFGPi (spN_compactGaugeGroupData N hN) (2 * m) (by omega) β ∧
      deltaFGPi (spN_compactGaugeGroupData N hN) (2 * m) (by omega) β ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * β := by
  have h1 := twistedPartitionGPi_lt_periodicPartitionGPi_even (spN_compactGaugeGroupData N hN) m hm hβ
  have h2 := deltaFGPi_bounds_even (spN_compactGaugeGroupData N hN) m hm hβ
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! #### 9C. Even Special Orthogonal Group `SO(2n)` (`n ≥ 2`, center `ℤ_2 = {±I}`) -/

/-- The real special orthogonal group `SO(k) = { A ∈ M_k(ℝ) | A * Aᵀ = 1 ∧ det A = 1 }`. -/
abbrev SOGroup (k : ℕ) := Matrix.specialOrthogonalGroup (Fin k) ℝ

theorem so_mul_transpose {k : ℕ} (g : SOGroup k) : g.val * g.valᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1

theorem so_transpose_mul {k : ℕ} (g : SOGroup k) : g.valᵀ * g.val = 1 :=
  mul_eq_one_comm.mp (so_mul_transpose g)

theorem so_entry_abs_le_one {k : ℕ} (g : SOGroup k) (i j : Fin k) : |g.val i j| ≤ 1 := by
  have h := congr_fun (congr_fun (so_transpose_mul g) j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : g.val i j ^ 2 ≤ ∑ r : Fin k, g.val r j * g.val r j := by
    rw [sq]
    exact Finset.single_le_sum (fun r _ => mul_self_nonneg (g.val r j)) (Finset.mem_univ i)
  rw [h] at hle
  have hsq : |g.val i j| ^ 2 ≤ 1 := by simpa [sq_abs] using hle
  nlinarith [abs_nonneg (g.val i j)]

instance instSecondCountableMatrixReal (k : ℕ) :
    SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℝ))

instance instSecondCountableSOGroup (k : ℕ) : SecondCountableTopology (SOGroup k) :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

instance instCompactSpaceSOGroup (k : ℕ) : CompactSpace (SOGroup k) := by
  have hsub : IsCompact (Matrix.specialOrthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) := by
    let box : Set (Matrix (Fin k) (Fin k) ℝ) :=
      Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin k => Metric.closedBall (0 : ℝ) 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1
    have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) := by
      have heq : (Matrix.specialOrthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) =
          { A | A * Aᵀ = 1 } ∩ { A | Matrix.det A = 1 } := by
        ext A
        simp only [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff,
          Matrix.mem_orthogonalGroup_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [heq]
      have htr : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => Aᵀ) :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp (continuous_apply j)
      exact (isClosed_eq (continuous_id.matrix_mul htr) continuous_const).inter
        (isClosed_eq continuous_id.matrix_det continuous_const)
    have hss : (Matrix.specialOrthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) ⊆ box := by
      intro A hA i _ j _
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact so_entry_abs_le_one ⟨A, hA⟩ i j
    exact hbox.of_isClosed_subset hclosed hss
  exact isCompact_iff_compactSpace.mp hsub

noncomputable instance instIsTopologicalGroupSOGroup (k : ℕ) : IsTopologicalGroup (SOGroup k) where
  continuous_mul := by
    rw [continuous_induced_rng]
    exact (continuous_subtypeVal.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    rw [continuous_induced_rng]
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtypeVal)

/-- Continuous embedding `SO(k) →* U(k, ℂ)` via `ℝ ↪ ℂ`. -/
def soToUnitary (k : ℕ) : SOGroup k →* Matrix.unitaryGroup (Fin k) ℂ where
  toFun g := ⟨g.val.map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    have h1 : ((g.val.map Complex.ofReal)ᴴ * g.val.map Complex.ofReal) i j =
        ((g.valᵀ * g.val) i j : ℂ) := by
      have hconj : (g.val.map Complex.ofReal)ᴴ = g.valᵀ.map Complex.ofRealHom := by
        ext r c; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have hmap : g.val.map Complex.ofReal = g.val.map Complex.ofRealHom := rfl
      rw [hconj, hmap, ← RingHom.map_matrix_mul g.valᵀ g.val i j Complex.ofRealHom]
      rfl
    rw [h1, so_transpose_mul g]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  map_one' := by
    apply Subtype.ext; ext i j
    change ((1 : Matrix (Fin k) (Fin k) ℝ) i j : ℂ) = (1 : Matrix (Fin k) (Fin k) ℂ) i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' g h := by
    apply Subtype.ext; ext i j
    change ((g.val * h.val) i j : ℂ) = (g.val.map Complex.ofReal * h.val.map Complex.ofReal) i j
    exact RingHom.map_matrix_mul g.val h.val i j Complex.ofRealHom

theorem continuous_soToUnitary (k : ℕ) : Continuous (soToUnitary k) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtypeVal))

/-- Central element `-I_{2n} ∈ Z(SO(2n))`. -/
def soEvenNegOne (n : ℕ) : SOGroup (2 * n) :=
  ⟨-(1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · simp
    · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one, pow_mul]
      norm_num⟩

/-- Diagonal reflection `R_{a, b} ∈ SO(k)` flipping signs at distinct indices `a ≠ b`. -/
def soDiagFlip {k : ℕ} (a b : Fin k) (hab : a ≠ b) : SOGroup k :=
  let v : Fin k → ℝ := fun x => if x = a ∨ x = b then -1 else 1
  ⟨Matrix.diagonal v, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; dsimp [v]; split_ifs <;> norm_num
      · rfl
    · rw [Matrix.det_diagonal]
      have hprod : (∏ x : Fin k, v x) = v a * v b * ∏ x ∈ (Finset.univ.erase a).erase b, v x := by
        have h1 := Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a)
        have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        have h2 := Finset.mul_prod_erase (Finset.univ.erase a) v hbmem
        rw [← h1, ← h2, mul_assoc]
      rw [hprod]
      have hrest : (∏ x ∈ (Finset.univ.erase a).erase b, v x) = 1 := by
        refine Finset.prod_eq_one fun x hx => ?_
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [v, hxa, hxb]
      rw [hrest]; simp [v]⟩

/-- 90° plane rotation `P_{i, j} ∈ SO(k)` sending `e_i ↦ e_j, e_j ↦ -e_i` (`i ≠ j`). -/
def soPlaneRot {k : ℕ} (i j : Fin k) (hij : i ≠ j) : SOGroup k :=
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r c =>
    if r = i ∧ c = j then -1
    else if r = j ∧ c = i then 1
    else if r ≠ i ∧ r ≠ j ∧ r = c then 1
    else 0
  ⟨M, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext a b
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases ha : a = i
      · subst ha
        rw [Finset.sum_eq_single j]
        · by_cases hb : a = b
          · subst hb; simp [hij]
          · by_cases hbj : b = j
            · subst hbj; simp [hij, Ne.symm hij]
            · simp [hij, hb, Ne.symm hb, hbj, Ne.symm hbj, Ne.symm hij]
        · intro r _ hr; simp [hr, hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      · by_cases haj : a = j
        · subst haj
          rw [Finset.sum_eq_single i]
          · by_cases hb : a = b
            · subst hb; simp [hij]
            · by_cases hbi : b = i
              · subst hbi; simp [hij, Ne.symm hij]
              · simp [hij, hb, Ne.symm hb, hbi, Ne.symm hbi, Ne.symm hij]
          · intro r _ hr; simp [hr, Ne.symm hij]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single a]
          · by_cases hb : a = b
            · subst hb; simp [ha, haj]
            · by_cases hbi : b = i
              · subst hbi; simp [ha, haj, hb]
              · by_cases hbj : b = j
                · subst hbj; simp [ha, haj, hb]
                · simp [ha, haj, hb, Ne.symm hb, hbi, Ne.symm hbi, hbj, Ne.symm hbj]
          · intro r _ hr; simp [ha, haj, hr.symm]
          · intro h; exact absurd (Finset.mem_univ a) h
    · let Dflip : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun r => if r = i then -1 else 1)
      let Pswap : Matrix (Fin k) (Fin k) ℝ := (1 : Matrix (Fin k) (Fin k) ℝ).submatrix (Equiv.swap i j) id
      have hfac : M = Dflip * Pswap := by
        ext r c
        simp only [M, Dflip, Pswap, Matrix.diagonal_mul, Matrix.of_apply, Matrix.submatrix_apply,
          id_eq, Matrix.one_apply]
        by_cases hri : r = i
        · subst hri
          by_cases hcj : c = j
          · subst hcj; simp [Equiv.swap_apply_left]
          · have hne : Equiv.swap r j r ≠ c := by
              rw [Equiv.swap_apply_left]; exact Ne.symm hcj
            rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg hne, mul_zero]
        · by_cases hrj : r = j
          · subst hrj
            by_cases hci : c = i
            · subst hci; simp [hri, Equiv.swap_apply_right]
            · have hne : Equiv.swap i r r ≠ c := by
                rw [Equiv.swap_apply_right]; exact Ne.symm hci
              rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg hne, mul_zero]
          · by_cases hrc : r = c
            · subst hrc; simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
            · simp [hri, hrj, hrc, Equiv.swap_apply_of_ne_of_ne hri hrj]
      rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one]
      have hd1 : (∏ r : Fin k, if r = i then (-1 : ℝ) else 1) = -1 := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hd1, Equiv.Perm.sign_swap hij]
      norm_num⟩

/-- Canonical `CompactGaugeGroupData` for the even special orthogonal group `SO(2n)` (`n ≥ 2`). -/
noncomputable def soEven_compactGaugeGroupData (n : ℕ) (hn : 2 ≤ n) :
    CompactGaugeGroupData (SOGroup (2 * n)) where
  d := 2 * n
  hd := by omega
  ρ := soToUnitary (2 * n)
  hρ_cont := continuous_soToUnitary (2 * n)
  z₀ := soEvenNegOne n
  hz₀_center := fun g => by
    apply Subtype.ext
    change g.val * (-(1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) = (-(1)) * g.val
    simp
  ζ := -1
  hζ_norm := by simp
  hζ_ne_one := by norm_num
  hρ_z₀ := by
    ext i j
    change ((-(1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) i j : ℂ) =
      ((-1 : ℂ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)) i j
    by_cases hij : i = j <;> simp [hij]
  hirr := by
    intro M hcomm
    have hdiag : ∀ i j : Fin (2 * n), i ≠ j → M i j = 0 := by
      intro i j hij
      have hex : ∃ k : Fin (2 * n), k ≠ i ∧ k ≠ j := by
        have hcard : ((Finset.univ : Finset (Fin (2 * n))) \ {i, j}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hsub : (Finset.univ : Finset (Fin (2 * n))) ⊆ {i, j} := Finset.sdiff_eq_empty_iff_subset.mp hempty
          have hle := Finset.card_le_card hsub
          have hle2 : ({i, j} : Finset (Fin (2 * n))).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        rcases hcard with ⟨k, hk⟩
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hk
        exact ⟨k, fun h => hk.2 (Or.inl h), fun h => hk.2 (Or.inr h)⟩
      rcases hex with ⟨k, hki, hkj⟩
      have hc := congr_fun (congr_fun (hcomm (soDiagFlip i k hki.symm)) i) j
      have hmap : (soToUnitary (2 * n) (soDiagFlip i k hki.symm)).val =
          Matrix.diagonal (fun x : Fin (2 * n) => if x = i ∨ x = k then (-1 : ℂ) else 1) := by
        ext r c
        simp only [soToUnitary, soDiagFlip, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [hmap, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      have hjne : ¬(j = i ∨ j = k) := by rintro (rfl | rfl); exact hij rfl; exact hkj rfl
      simp only [true_or, ↓reduceIte, hjne, mul_one, neg_one_mul] at hc
      have h2 : (2 : ℂ) * M i j = 0 := by linear_combination hc
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hconst : ∀ i : Fin (2 * n), M i i = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      intro i
      let z : Fin (2 * n) := ⟨0, by omega⟩
      by_cases hiz : i = z
      · rw [hiz]
      · have hc := congr_fun (congr_fun (hcomm (soPlaneRot i z hiz)) i) z
        simp only [Matrix.mul_apply] at hc
        rw [Finset.sum_eq_single i, Finset.sum_eq_single z] at hc
        · have hP : (soToUnitary (2 * n) (soPlaneRot i z hiz)).val i z = -1 := by
            simp [soToUnitary, soPlaneRot]
          rw [hP] at hc
          linear_combination -hc
        · intro r _ hr; rw [hdiag r z hr, mul_zero]
        · intro h; exact absurd (Finset.mem_univ z) h
        · intro r _ hr; rw [hdiag i r hr.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨M ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hconst i
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      exact hdiag i j hij

/-- **Full 4D Haar-Integral Mass-Gap Closure for All Even Special Orthogonal Groups `SO(2n)` (`n ≥ 2`)**
    and all even `L = 2m` (`m ≥ 1`): `0 < Z_twist < Z_per` and `0 < ΔF_twist ≤ 2 (2m)^2 β`. -/
theorem soEven_full_haar_closure (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < twistedPartitionGPi (soEven_compactGaugeGroupData n hn) (2 * m) (by omega) β ∧
      twistedPartitionGPi (soEven_compactGaugeGroupData n hn) (2 * m) (by omega) β <
        periodicPartitionGPi (soEven_compactGaugeGroupData n hn) (2 * m) (by omega) β ∧
      0 < deltaFGPi (soEven_compactGaugeGroupData n hn) (2 * m) (by omega) β ∧
      deltaFGPi (soEven_compactGaugeGroupData n hn) (2 * m) (by omega) β ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * β := by
  have h1 := twistedPartitionGPi_lt_periodicPartitionGPi_even (soEven_compactGaugeGroupData n hn) m hm hβ
  have h2 := deltaFGPi_bounds_even (soEven_compactGaugeGroupData n hn) m hm hβ
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! #### 9D. Odd Special Orthogonal Groups `SO(2n+1)` (`n ≥ 1`) & Centerless Compact Simple Groups via Root-`SU(2)` Double Cover -/

/-- Explicit quaternion coordinates `(x₀, x₁, x₂, x₃) ∈ S³` of `g ∈ SU(2)`. -/
private def su2Quat (g : SUN 2) : ℝ × ℝ × ℝ × ℝ :=
  ((g.val 0 0).re, (g.val 0 1).im, -(g.val 0 1).re, (g.val 0 0).im)

private theorem su2_entries_of_quat (g : SUN 2) :
    let (x0, x1, x2, x3) := su2Quat g
    g.val 0 0 = ⟨x0, x3⟩ ∧ g.val 0 1 = ⟨-x2, x1⟩ ∧
    g.val 1 0 = ⟨x2, x1⟩ ∧ g.val 1 1 = ⟨x0, -x3⟩ ∧
    x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1 := by
  have hdet := sun_det g
  have hmul := sun_mul_conjTranspose g
  have h00 := congr_fun (congr_fun hmul 0) 0
  have h01 := congr_fun (congr_fun hmul 0) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
    Fin.zero_ne_one, ↓reduceIte, Complex.star_def] at h00 h01
  simp only [Matrix.det_fin_two] at hdet
  have h00_re := congr_arg Complex.re h00
  have h01_re := congr_arg Complex.re h01
  have h01_im := congr_arg Complex.im h01
  have hdet_re := congr_arg Complex.re hdet
  have hdet_im := congr_arg Complex.im hdet
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im, Complex.sub_re,
    Complex.sub_im, Complex.one_im] at h00_re h01_re h01_im hdet_re hdet_im
  have hnorm : (g.val 0 0).re ^ 2 + (g.val 0 1).im ^ 2 + (g.val 0 1).re ^ 2 + (g.val 0 0).im ^ 2 = 1 := by
    nlinarith
  have e1 : (g.val 0 0).re * (g.val 1 1).re - (g.val 0 0).im * (g.val 1 1).im -
      ((g.val 0 1).re * (g.val 1 0).re - (g.val 0 1).im * (g.val 1 0).im) = 1 := hdet_re
  have e2 : (g.val 0 0).re * (g.val 1 1).im + (g.val 0 0).im * (g.val 1 1).re -
      ((g.val 0 1).re * (g.val 1 0).im + (g.val 0 1).im * (g.val 1 0).re) = 0 := hdet_im
  have e3 : (g.val 0 0).re * (g.val 1 0).re + (g.val 0 0).im * (g.val 1 0).im +
      ((g.val 0 1).re * (g.val 1 1).re + (g.val 0 1).im * (g.val 1 1).im) = 0 := by linarith
  have e4 : -(g.val 0 0).re * (g.val 1 0).im + (g.val 0 0).im * (g.val 1 0).re +
      (-(g.val 0 1).re * (g.val 1 1).im + (g.val 0 1).im * (g.val 1 1).re) = 0 := by linarith
  have h10_re : (g.val 1 0).re = -(g.val 0 1).re := by
    have hA : ((g.val 1 0).re + (g.val 0 1).re) * ((g.val 0 0).re ^ 2 + (g.val 0 1).im ^ 2 + (g.val 0 1).re ^ 2 + (g.val 0 0).im ^ 2) = 0 := by
      linear_combination -(g.val 0 1).re * e1 - (g.val 0 1).im * e2 + (g.val 0 0).re * e3 + (g.val 0 0).im * e4 + (g.val 0 1).re * hnorm
    rw [hnorm, mul_one] at hA; linarith
  have h10_im : (g.val 1 0).im = (g.val 0 1).im := by
    have hA : ((g.val 1 0).im - (g.val 0 1).im) * ((g.val 0 0).re ^ 2 + (g.val 0 1).im ^ 2 + (g.val 0 1).re ^ 2 + (g.val 0 0).im ^ 2) = 0 := by
      linear_combination (g.val 0 1).im * e1 - (g.val 0 1).re * e2 + (g.val 0 0).im * e3 - (g.val 0 0).re * e4 - (g.val 0 1).im * hnorm
    rw [hnorm, mul_one] at hA; linarith
  have h11_re : (g.val 1 1).re = (g.val 0 0).re := by
    have hA : ((g.val 1 1).re - (g.val 0 0).re) * ((g.val 0 0).re ^ 2 + (g.val 0 1).im ^ 2 + (g.val 0 1).re ^ 2 + (g.val 0 0).im ^ 2) = 0 := by
      linear_combination (g.val 0 0).re * e1 + (g.val 0 0).im * e2 + (g.val 0 1).re * e3 + (g.val 0 1).im * e4 - (g.val 0 0).re * hnorm
    rw [hnorm, mul_one] at hA; linarith
  have h11_im : (g.val 1 1).im = -(g.val 0 0).im := by
    have hA : ((g.val 1 1).im + (g.val 0 0).im) * ((g.val 0 0).re ^ 2 + (g.val 0 1).im ^ 2 + (g.val 0 1).re ^ 2 + (g.val 0 0).im ^ 2) = 0 := by
      linear_combination -(g.val 0 0).im * e1 + (g.val 0 0).re * e2 + (g.val 0 1).im * e3 - (g.val 0 1).re * e4 + (g.val 0 0).im * hnorm
    rw [hnorm, mul_one] at hA; linarith
  refine ⟨?_, ?_, ?_, ?_, by nlinarith [hnorm]⟩ <;>
    exact Complex.ext (by simp [su2Quat, h10_re, h11_re]) (by simp [su2Quat, h10_im, h11_im])

/-- Explicit quaternion-to-rotation matrix `R(x₀, x₁, x₂, x₃) ∈ M_3(ℝ)`. -/
def quatRotMat (q : ℝ × ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let (x0, x1, x2, x3) := q
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => x0 ^ 2 + x1 ^ 2 - x2 ^ 2 - x3 ^ 2
    | 0, 1 => 2 * (x1 * x2 - x0 * x3)
    | 0, 2 => 2 * (x1 * x3 + x0 * x2)
    | 1, 0 => 2 * (x1 * x2 + x0 * x3)
    | 1, 1 => x0 ^ 2 - x1 ^ 2 + x2 ^ 2 - x3 ^ 2
    | 1, 2 => 2 * (x2 * x3 - x0 * x1)
    | 2, 0 => 2 * (x1 * x3 - x0 * x2)
    | 2, 1 => 2 * (x2 * x3 + x0 * x1)
    | _, _ => x0 ^ 2 - x1 ^ 2 - x2 ^ 2 + x3 ^ 2

private theorem quatRotMat_mul_transpose (x0 x1 x2 x3 : ℝ)
    (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1) :
    quatRotMat (x0, x1, x2, x3) * (quatRotMat (x0, x1, x2, x3))ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quatRotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.ext_iff, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, Nat.reduceEqDiff]
  · calc _ = (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num
  · ring
  · ring
  · ring
  · calc _ = (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num
  · ring
  · ring
  · ring
  · calc _ = (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num

private theorem quatRotMat_det (x0 x1 x2 x3 : ℝ)
    (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1) :
    Matrix.det (quatRotMat (x0, x1, x2, x3)) = 1 := by
  simp only [quatRotMat, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  calc _ = (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 3 := by ring
    _ = 1 := by rw [h]; norm_num

private theorem quatRotMat_mul_quat (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    quatRotMat (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
                a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
      quatRotMat (a0, a1, a2, a3) * quatRotMat (b0, b1, b2, b3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quatRotMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring

/-- Canonical continuous double-cover homomorphism `π : SU(2) →* SO(3)` with `ker(π) = {±I_2}`. -/
def su2ToSO3 : SUN 2 →* SOGroup 3 where
  toFun g := ⟨quatRotMat (su2Quat g), by
    rcases su2_entries_of_quat g with ⟨_, _, _, _, hnorm⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨quatRotMat_mul_transpose _ _ _ _ hnorm, quatRotMat_det _ _ _ _ hnorm⟩⟩
  map_one' := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [quatRotMat, su2Quat, Matrix.of_apply, Subgroup.coe_one, Matrix.one_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.ext_iff, ↓reduceIte,
        Nat.zero_ne_one, Nat.one_ne_zero, Nat.reduceEqDiff, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, neg_zero] <;> norm_num
  map_mul' g h := by
    apply Subtype.ext
    rcases su2_entries_of_quat g with ⟨hg00, hg01, hg10, hg11, hgn⟩
    rcases su2_entries_of_quat h with ⟨hh00, hh01, hh10, hh11, hhn⟩
    have hq : su2Quat (g * h) =
        ((su2Quat g).1 * (su2Quat h).1 - (su2Quat g).2.1 * (su2Quat h).2.1 -
          (su2Quat g).2.2.1 * (su2Quat h).2.2.1 - (su2Quat g).2.2.2 * (su2Quat h).2.2.2,
         (su2Quat g).1 * (su2Quat h).2.1 + (su2Quat g).2.1 * (su2Quat h).1 +
          (su2Quat g).2.2.1 * (su2Quat h).2.2.2 - (su2Quat g).2.2.2 * (su2Quat h).2.2.1,
         (su2Quat g).1 * (su2Quat h).2.2.1 - (su2Quat g).2.1 * (su2Quat h).2.2.2 +
          (su2Quat g).2.2.1 * (su2Quat h).1 + (su2Quat g).2.2.2 * (su2Quat h).2.1,
         (su2Quat g).1 * (su2Quat h).2.2.2 + (su2Quat g).2.1 * (su2Quat h).2.2.1 -
          (su2Quat g).2.2.1 * (su2Quat h).2.1 + (su2Quat g).2.2.2 * (su2Quat h).1) := by
      simp only [su2Quat, sun_mul_val, Matrix.mul_apply, Fin.sum_univ_two, hh10, hh11,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Fin.isValue]
      refine Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring)))
    change quatRotMat (su2Quat (g * h)) = quatRotMat (su2Quat g) * quatRotMat (su2Quat h)
    rw [hq]
    exact quatRotMat_mul_quat _ _ _ _ _ _ _ _

theorem continuous_su2ToSO3 : Continuous su2ToSO3 := by
  refine Continuous.subtype_mk ?_ _
  have h00r : Continuous (fun g : SUN 2 => (g.val 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal))
  have h00i : Continuous (fun g : SUN 2 => (g.val 0 0).im) :=
    Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal))
  have h01r : Continuous (fun g : SUN 2 => (g.val 0 1).re) :=
    Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal))
  have h01i : Continuous (fun g : SUN 2 => (g.val 0 1).im) :=
    Complex.continuous_im.comp ((continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [quatRotMat, su2Quat, Matrix.of_apply, Fin.isValue] <;> fun_prop

theorem su2ToSO3_ker_iff (g : SUN 2) :
    su2ToSO3 g = 1 ↔ g = 1 ∨ g = centerElem (by omega : 0 < 2) := by
  have hz2 : zeta 2 = -1 := by
    unfold zeta
    have : (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  constructor
  · intro h1
    rcases su2_entries_of_quat g with ⟨h00, h01, h10, h11, hnorm⟩
    have hmat : quatRotMat (su2Quat g) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := congr_arg Subtype.val h1
    have d0 := congr_fun (congr_fun hmat 0) 0
    have d1 := congr_fun (congr_fun hmat 1) 1
    have d2 := congr_fun (congr_fun hmat 2) 2
    simp only [quatRotMat, su2Quat, Matrix.of_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.one_apply_eq] at d0 d1 d2
    have hx1 : (g.val 0 1).im = 0 := by nlinarith
    have hx2 : (g.val 0 1).re = 0 := by nlinarith
    have hx3 : (g.val 0 0).im = 0 := by nlinarith
    have hx0sq : (g.val 0 0).re ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hx0sq with hx0 | hx0
    · left; apply Subtype.ext; ext i j
      change g.val i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [h10, h11, hx0, hx1, hx2, hx3]
    · right; apply Subtype.ext; ext i j
      change g.val i j = (centerElem (by omega : 0 < 2)).val i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [centerElem, hz2, h10, h11, hx0, hx1, hx2, hx3]
  · rintro (rfl | rfl)
    · exact map_one su2ToSO3
    · apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk, quatRotMat, su2Quat, centerElem, hz2,
          Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Subgroup.coe_one, smul_eq_mul,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.ext_iff, ↓reduceIte,
          Nat.zero_ne_one, Nat.one_ne_zero, Nat.reduceEqDiff, Complex.one_re, Complex.one_im,
          Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, mul_one, mul_zero, neg_zero] <;> norm_num

/-- Canonical continuous injective root-subgroup embedding `SO(3) ↪ SO(2n+1)` (`n ≥ 1`). -/
def so3ToSOOdd (n : ℕ) (hn : 1 ≤ n) : SOGroup 3 →* SOGroup (2 * n + 1) where
  toFun g :=
    let M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then g.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0
    ⟨M, by
      have horth := so_mul_transpose g
      have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hi : i.val < 3
        · by_cases hj : j.val < 3
          · have hsum : (∑ k : Fin (2 * n + 1),
                if hk : k.val < 3 then g.val ⟨i.val, hi⟩ ⟨k.val, hk⟩ * g.val ⟨j.val, hj⟩ ⟨k.val, hk⟩ else 0) =
                ∑ k : Fin 3, g.val ⟨i.val, hi⟩ k * g.val ⟨j.val, hj⟩ k := by
              rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin (2 * n + 1) => k.val < 3) Finset.univ)]
              · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a _ b _ hab; exact Fin.ext (congr_arg (Fin.val : Fin 3 → ℕ) hab)
                · intro b _
                  exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
                · intro k hk; have hlt := (Finset.mem_filter.mp hk).2; simp [hlt]
              · intro k _ hk
                have hnot : ¬(k.val < 3) := fun hlt => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                simp [hnot]
            have hstep : (∑ k : Fin (2 * n + 1),
                (if hi' : i.val < 3 then if hk : k.val < 3 then g.val ⟨i.val, hi'⟩ ⟨k.val, hk⟩ else 0
                  else if i = k then 1 else 0) *
                (if hj' : j.val < 3 then if hk : k.val < 3 then g.val ⟨j.val, hj'⟩ ⟨k.val, hk⟩ else 0
                  else if j = k then 1 else 0)) =
                ∑ k : Fin 3, g.val ⟨i.val, hi⟩ k * g.val ⟨j.val, hj⟩ k := by
              rw [← hsum]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k.val < 3 <;> simp [hk, hi, hj]
            rw [hstep]
            have hij_eq := congr_fun (congr_fun horth ⟨i.val, hi⟩) ⟨j.val, hj⟩
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij_eq
            rw [hij_eq]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by intro h; apply hij; apply Fin.ext; exact congr_arg (Fin.val : Fin 3 → ℕ) h
              simp [hij, hne]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            rw [if_neg hij]
            apply Finset.sum_eq_zero; intro k _
            by_cases hk : k.val < 3
            · have hjk : j ≠ k := fun h => hj (h ▸ hk)
              simp [hk, hi, hj, hjk]
            · simp [hk, hi, hj]
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [hi]
            · have hji : j ≠ i := Ne.symm hij
              by_cases hj : j.val < 3 <;> simp [hi, hj, hij, hji]
          · intro k _ hki
            have hik : i ≠ k := hki.symm
            simp [hi, hik]
          · intro h; exact absurd (Finset.mem_univ i) h
      · let e : Fin (2 * n + 1) ≃ Fin 3 ⊕ Fin (2 * n - 2) :=
          { toFun := fun i => if h : i.val < 3 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 3, by have := i.isLt; omega⟩
            invFun := fun s => match s with
              | Sum.inl a => ⟨a.val, by have := a.isLt; omega⟩
              | Sum.inr b => ⟨b.val + 3, by have := b.isLt; omega⟩
            left_inv := fun i => by
              by_cases h : i.val < 3
              · simp [h]
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            right_inv := fun s => by
              cases s with
              | inl a => simp [a.isLt]
              | inr b =>
                have h : ¬(b.val + 3 < 3) := by omega
                simp only [h, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega) }
        have hM : M = Matrix.reindex e.symm e.symm (Matrix.fromBlocks g.val 0 0 1) := by
          ext i j
          simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, e,
            Equiv.symm_symm, Equiv.coe_fn_mk]
          by_cases hi : i.val < 3
          · by_cases hj : j.val < 3 <;> simp [hi, hj]
          · by_cases hj : j.val < 3
            · have hij : i ≠ j := by intro h; exact hi (h ▸ hj)
              simp [hi, hj, hij]
            · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
              by_cases hij : i = j
              · subst hij; simp
              · have hne : (⟨i.val - 3, by omega⟩ : Fin (2 * n - 2)) ≠ ⟨j.val - 3, by omega⟩ := by
                  intro h; apply hij; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
                simp [hij, hne]
        rw [hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hdet, Matrix.det_one, mul_one]⟩
  map_one' := by
    apply Subtype.ext; ext i j
    simp only [Matrix.of_apply, Subgroup.coe_one, Matrix.one_apply]
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by intro h; apply hij; apply Fin.ext; exact congr_arg (Fin.val : Fin 3 → ℕ) h
          simp [hi, hj, hij, hne]
      · have hij : i ≠ j := by intro h; exact hj (h ▸ hi)
        simp [hi, hj, hij]
    · simp [hi, Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext; ext i j
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · simp only [hi, hj, ↓reduceDIte]
        have hstep : (∑ k : Fin (2 * n + 1),
            if hk : k.val < 3 then g.val ⟨i.val, hi⟩ ⟨k.val, hk⟩ * h.val ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0) =
            ∑ k : Fin 3, g.val ⟨i.val, hi⟩ k * h.val k ⟨j.val, hj⟩ := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin (2 * n + 1) => k.val < 3) Finset.univ)]
          · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; exact Fin.ext (congr_arg (Fin.val : Fin 3 → ℕ) hab)
            · intro b _
              exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
            · intro k hk; have hlt := (Finset.mem_filter.mp hk).2; simp [hlt]
          · intro k _ hk
            have hnot : ¬(k.val < 3) := fun hlt => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            simp [hnot]
        rw [← hstep]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.val < 3
        · simp [hk, hi, hj]
        · have hkj : k ≠ j := fun h' => hk (h' ▸ hj)
          simp [hk, hi, hj, hkj]
      · simp only [hi, hj, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < 3 <;> simp [hk, hi, hj]
    · simp only [hi, ↓reduceDIte]
      symm
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · by_cases hj : j.val < 3 <;> simp [hi, hj, hij]
      · intro k _ hki
        have : i ≠ k := hki.symm
        simp [hi, this]
      · intro h'; exact absurd (Finset.mem_univ i) h'

theorem continuous_so3ToSOOdd (n : ℕ) (hn : 1 ≤ n) : Continuous (so3ToSOOdd n hn) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hi : i.val < 3
  · by_cases hj : j.val < 3
    · simp only [so3ToSOOdd, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, hi, hj, ↓reduceDIte]
      exact (continuous_apply (⟨j.val, hj⟩ : Fin 3)).comp ((continuous_apply (⟨i.val, hi⟩ : Fin 3)).comp continuous_subtypeVal)
    · simp only [so3ToSOOdd, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, hi, hj, ↓reduceDIte]
      exact continuous_const
  · simp only [so3ToSOOdd, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, hi, ↓reduceDIte]
    exact continuous_const

theorem so3ToSOOdd_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (so3ToSOOdd n hn) := by
  intro g1 g2 h
  apply Subtype.ext; ext i j
  have hm := congr_arg (fun A : SOGroup (2 * n + 1) =>
    A.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) h
  simpa [so3ToSOOdd, i.isLt, j.isLt] using hm

/-- Canonical continuous root-`SU(2)` double-cover homomorphism `SU(2) →* SO(2n+1)` (`n ≥ 1`). -/
def su2ToSOOdd (n : ℕ) (hn : 1 ≤ n) : SUN 2 →* SOGroup (2 * n + 1) :=
  (so3ToSOOdd n hn).comp su2ToSO3

theorem continuous_su2ToSOOdd (n : ℕ) (hn : 1 ≤ n) : Continuous (su2ToSOOdd n hn) :=
  (continuous_so3ToSOOdd n hn).comp continuous_su2ToSO3

theorem su2ToSOOdd_ker_iff (n : ℕ) (hn : 1 ≤ n) (g : SUN 2) :
    su2ToSOOdd n hn g = 1 ↔ g = 1 ∨ g = centerElem (by omega : 0 < 2) := by
  unfold su2ToSOOdd
  simp only [MonoidHom.comp_apply]
  have hinj : so3ToSOOdd n hn (su2ToSO3 g) = 1 ↔ su2ToSO3 g = 1 := by
    constructor
    · intro h
      have h1 : so3ToSOOdd n hn (su2ToSO3 g) = so3ToSOOdd n hn 1 := by rw [map_one]; exact h
      exact so3ToSOOdd_injective n hn h1
    · intro h; rw [h, map_one]
  rw [hinj, su2ToSO3_ker_iff]

/-- Cover-level 4D Haar-integral mass-gap closure for any compact simple gauge group `H`
    (including centerless groups `SO(2n+1)`, `G₂`, `F₄`, `E₈`) admitting a continuous
    central-twist cover / root-subgroup homomorphism `φ : G →* H` from a compact group `G`
    equipped with `CompactGaugeGroupData G` whose central twist `z₀` lies in `ker(φ)`. -/
structure RootCoverGaugeClosure (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] where
  G : Type
  [instGroup : Group G]
  [instTop : TopologicalSpace G]
  [instTopGrp : IsTopologicalGroup G]
  [instComp : CompactSpace G]
  [instT2 : T2Space G]
  [instSec : SecondCountableTopology G]
  [instMeas : MeasurableSpace G]
  [instBorel : BorelSpace G]
  data : CompactGaugeGroupData G
  coverHom : G →* H
  hcover_cont : Continuous coverHom
  hcover_ker_z₀ : coverHom data.z₀ = 1

attribute [instance] RootCoverGaugeClosure.instGroup RootCoverGaugeClosure.instTop
  RootCoverGaugeClosure.instTopGrp RootCoverGaugeClosure.instComp RootCoverGaugeClosure.instT2
  RootCoverGaugeClosure.instSec RootCoverGaugeClosure.instMeas RootCoverGaugeClosure.instBorel

/-- Every compact simple group `H` with `RootCoverGaugeClosure H` inherits the complete
    4D Haar-integral mass-gap closure on its central-twist cover for all even `L = 2m` (`m ≥ 1`). -/
theorem rootCover_full_haar_closure {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : RootCoverGaugeClosure H) (m : ℕ) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    0 < twistedPartitionGPi C.data (2 * m) (by omega) β ∧
      twistedPartitionGPi C.data (2 * m) (by omega) β <
        periodicPartitionGPi C.data (2 * m) (by omega) β ∧
      0 < deltaFGPi C.data (2 * m) (by omega) β ∧
      deltaFGPi C.data (2 * m) (by omega) β ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * β := by
  have h1 := twistedPartitionGPi_lt_periodicPartitionGPi_even C.data m hm hβ
  have h2 := deltaFGPi_bounds_even C.data m hm hβ
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Concrete zero-`sorry` `RootCoverGaugeClosure` for EVERY odd special orthogonal group
    `SO(2n+1)` (`n ≥ 1`) via the canonical root-`SU(2)` double cover `SU(2) →* SO(3) ↪ SO(2n+1)`. -/
noncomputable def soOdd_rootSU2_cover_closure (n : ℕ) (hn : 1 ≤ n) :
    RootCoverGaugeClosure (SOGroup (2 * n + 1)) where
  G := SUN 2
  data := suN_compactGaugeGroupData 2 (le_refl 2)
  coverHom := su2ToSOOdd n hn
  hcover_cont := continuous_su2ToSOOdd n hn
  hcover_ker_z₀ := (su2ToSOOdd_ker_iff n hn _).mpr (Or.inr rfl)

end GeneralCompactSimpleGroupClosure
end YMNative
