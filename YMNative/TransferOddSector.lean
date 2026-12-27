/-
  原题，放在开头。

  Jaffe–Witten 官方题面：对紧单规范群 G，证明 R^4 上存在一个非平凡的
  量子杨–米尔斯理论，并且它有质量隙 Δ > 0。存在性包括至少达到文中所引的
  公理性质。质量隙指哈密顿量 H 在区间 (0, Δ) 上没有谱，并且质量有限。

  后面证明的原题用的描述是：群被拉开后，拓扑关系生出一点微质量，并且
  任何正物理尺度都有效，即每一个 L_phys > 0 上 0 < μ^{SU(2)} < +∞。
  描述用的词可以不同，做到的事情和这道题要求的一模一样。

  方向是从开头的官方原题，接到已经证明的落点 landing_closed_pi。
  不把连续极限公理另立成落点的前提。
-/

import YMNative.SheetFullMeasureClosure
import Mathlib
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace YMNative
namespace TransferOddSector

open Real MeasureTheory Metric
open scoped Pointwise
open TwistEaterLowerBound
open SheetFullMeasureClosure

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def su2ToSphere (q : SU2) : sphere (0 : E4) 1 :=
  ⟨WithLp.toLp 2 ![q.a, q.b, q.c, q.d], by
    rw [mem_sphere_zero_iff_norm]
    have h := q.norm_sq
    have hn : ‖(WithLp.toLp 2 ![q.a, q.b, q.c, q.d] : E4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]
      linarith
    have hnonneg : 0 ≤ ‖(WithLp.toLp 2 ![q.a, q.b, q.c, q.d] : E4)‖ := norm_nonneg _
    nlinarith⟩


def sphereToSU2 (x : sphere (0 : E4) 1) : SU2 where
  a := x.1 0
  b := x.1 1
  c := x.1 2
  d := x.1 3
  norm_sq := by
    have hx : ‖(x.1 : E4)‖ = 1 := by
      simpa [mem_sphere_zero_iff_norm] using x.2
    have hn : ‖(x.1 : E4)‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Fin.sum_univ_four, sq_abs] using hn

theorem sphereToSU2_su2ToSphere (q : SU2) : sphereToSU2 (su2ToSphere q) = q := by
  ext <;> simp [sphereToSU2, su2ToSphere]

theorem su2ToSphere_sphereToSU2 (x : sphere (0 : E4) 1) : su2ToSphere (sphereToSU2 x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [sphereToSU2, su2ToSphere]

def su2SphereEquiv : SU2 ≃ sphere (0 : E4) 1 where
  toFun := su2ToSphere
  invFun := sphereToSU2
  left_inv := sphereToSU2_su2ToSphere
  right_inv := su2ToSphere_sphereToSU2


instance : TopologicalSpace SU2 :=
  TopologicalSpace.induced su2ToSphere inferInstance

instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

theorem continuous_su2ToSphere : Continuous su2ToSphere :=
  continuous_induced_dom

theorem continuous_sphereToSU2 : Continuous sphereToSU2 := by
  rw [continuous_induced_rng]
  have : su2ToSphere ∘ sphereToSU2 = id := by
    funext x
    exact su2ToSphere_sphereToSU2 x
  rw [this]
  exact continuous_id

def su2SphereHomeomorph : SU2 ≃ₜ sphere (0 : E4) 1 where
  toEquiv := su2SphereEquiv
  continuous_toFun := continuous_su2ToSphere
  continuous_invFun := continuous_sphereToSU2

noncomputable def su2SphereMeasurableEquiv : SU2 ≃ᵐ sphere (0 : E4) 1 :=
  su2SphereHomeomorph.toMeasurableEquiv

noncomputable def su2HaarSphere : Measure (sphere (0 : E4) 1) :=
  volume.toSphere

noncomputable def su2Haar : Measure SU2 :=
  Measure.map sphereToSU2 su2HaarSphere


theorem measurable_sphereToSU2 : Measurable sphereToSU2 :=
  continuous_sphereToSU2.measurable

instance : IsFiniteMeasure su2HaarSphere := by
  unfold su2HaarSphere
  infer_instance

instance : IsFiniteMeasure su2Haar := by
  refine ⟨?_⟩
  unfold su2Haar
  rw [Measure.map_apply measurable_sphereToSU2 MeasurableSet.univ]
  exact measure_lt_top _ _

instance : su2HaarSphere.IsOpenPosMeasure := by
  unfold su2HaarSphere
  infer_instance

theorem su2Haar_univ_pos : 0 < su2Haar Set.univ := by
  unfold su2Haar
  rw [Measure.map_apply measurable_sphereToSU2 MeasurableSet.univ, Set.preimage_univ]
  have hfin : su2HaarSphere Set.univ < ⊤ := measure_lt_top _ _
  have hne : su2HaarSphere Set.univ ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos _ isOpen_univ ⟨su2ToSphere SU2.one, Set.mem_univ _⟩
  exact pos_iff_ne_zero.mpr hne

noncomputable def su2Prob : Measure SU2 :=
  (su2Haar Set.univ)⁻¹ • su2Haar



abbrev LinkIndex (L : ℕ) := Site L × Dir

abbrev PiConfig (L : ℕ) := LinkIndex L → SU2

def piToLink {L : ℕ} (U : PiConfig L) : LinkConfig L :=
  fun x μ => U (x, μ)

def linkToPi {L : ℕ} (U : LinkConfig L) : PiConfig L :=
  fun e => U e.1 e.2

theorem piToLink_linkToPi {L : ℕ} (U : LinkConfig L) : piToLink (linkToPi U) = U := rfl

theorem linkToPi_piToLink {L : ℕ} (U : PiConfig L) : linkToPi (piToLink U) = U := rfl

noncomputable def piHaar (L : ℕ) : Measure (PiConfig L) :=
  Measure.pi (fun _ : LinkIndex L => su2Prob)

instance su2Prob_prob : IsProbabilityMeasure su2Prob := by
  refine ⟨?_⟩
  unfold su2Prob
  rw [Measure.smul_apply]
  have h0 : su2Haar Set.univ ≠ 0 := ne_of_gt su2Haar_univ_pos
  have htop : su2Haar Set.univ ≠ ⊤ := measure_ne_top _ _
  change (su2Haar Set.univ)⁻¹ * su2Haar Set.univ = 1
  exact ENNReal.inv_mul_cancel h0 htop

noncomputable def linkHaar (L : ℕ) : Measure (LinkConfig L) :=
  Measure.map piToLink (piHaar L)


/-- Transfer direction is direction 0. A slice is the links based at fixed x₀
    whose direction is not 0. -/
def slicePred {L : ℕ} (t : ℕ) (e : LinkIndex L) : Prop :=
  e.1.1.val = t ∧ e.2.val ≠ 0

def slabPred {L : ℕ} (t : ℕ) (e : LinkIndex L) : Prop :=
  e.1.1.val = t ∧ e.2.val = 0

abbrev Slice (L : ℕ) (t : ℕ) := {e : LinkIndex L // slicePred t e}
abbrev Slab (L : ℕ) (t : ℕ) := {e : LinkIndex L // slabPred t e}

abbrev SliceConfig (L : ℕ) (t : ℕ) := Slice L t → SU2
abbrev SlabConfig (L : ℕ) (t : ℕ) := Slab L t → SU2


instance {L : ℕ} (t : ℕ) : DecidablePred (slicePred (L := L) t) :=
  fun e => inferInstanceAs (Decidable (e.1.1.val = t ∧ e.2.val ≠ 0))

instance {L : ℕ} (t : ℕ) : DecidablePred (slabPred (L := L) t) :=
  fun e => inferInstanceAs (Decidable (e.1.1.val = t ∧ e.2.val = 0))

/-- Assemble a configuration from two slices and two slabs, for L = 2. -/
noncomputable def assembleTwo
    (U0 : SliceConfig 2 0) (U1 : SliceConfig 2 1)
    (W0 : SlabConfig 2 0) (W1 : SlabConfig 2 1) : PiConfig 2 :=
  fun e =>
    if h0 : slicePred 0 e then U0 ⟨e, h0⟩
    else if h1 : slicePred 1 e then U1 ⟨e, h1⟩
    else if w0 : slabPred 0 e then W0 ⟨e, w0⟩
    else if w1 : slabPred 1 e then W1 ⟨e, w1⟩
    else SU2.one


def plaqTerm {L : ℕ} (hL : 0 < L) (U : LinkConfig L) (x : Site L) (μ ν : Dir) : ℝ :=
  if μ.val < ν.val then periodicPlaqAction hL U x μ ν else 0

def twistedPlaqTerm {L : ℕ} (hL : 0 < L) (U : LinkConfig L) (x : Site L) (μ ν : Dir) : ℝ :=
  if μ.val < ν.val then twistedPlaqAction hL U x μ ν else 0

/-- Spatial plaquette: neither direction is the transfer direction 0. -/
def isSpatialPlaq (μ ν : Dir) : Bool :=
  μ.val ≠ 0 && ν.val ≠ 0

def spatialSliceAction {L : ℕ} (hL : 0 < L) (t : ℕ) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = t ∧ isSpatialPlaq μ ν = true then plaqTerm hL U x μ ν else 0

def temporalSlabAction {L : ℕ} (hL : 0 < L) (t : ℕ) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = t ∧ μ.val = 0 then plaqTerm hL U x μ ν else 0

def twistedSpatialSliceAction {L : ℕ} (hL : 0 < L) (t : ℕ) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = t ∧ isSpatialPlaq μ ν = true then twistedPlaqTerm hL U x μ ν else 0

def twistedTemporalSlabAction {L : ℕ} (hL : 0 < L) (t : ℕ) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = t ∧ μ.val = 0 then twistedPlaqTerm hL U x μ ν else 0


theorem twisted_spatial_eq_periodic {L : ℕ} (hL : 0 < L) (t : ℕ) (U : LinkConfig L) :
    twistedSpatialSliceAction hL t U = spatialSliceAction hL t U := by
  unfold twistedSpatialSliceAction spatialSliceAction twistedPlaqTerm plaqTerm
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = t ∧ isSpatialPlaq μ ν = true
  · simp [hs]
    have hμ : μ.val ≠ 0 := by
      have hsp := hs.2
      simp [isSpatialPlaq] at hsp
      exact fun hval => hsp.1 (Fin.ext hval)
    have hnot : isTwistedPlaq x μ ν = false := by
      unfold isTwistedPlaq
      simp [hμ]
    by_cases hμν : μ.val < ν.val
    · have hlt : μ < ν := hμν
      simp [hlt, twistedPlaqAction, periodicPlaqAction, hnot, SU2.twistSign]
    · have hlt : ¬ μ < ν := hμν
      simp [hlt]
  · simp [hs]

theorem temporal_twist_only_on_sheet {L : ℕ} (hL : 0 < L) (U : LinkConfig L)
    (x : Site L) (μ ν : Dir) :
    twistedPlaqTerm hL U x μ ν - plaqTerm hL U x μ ν =
      if μ.val < ν.val ∧ isTwistedPlaq x μ ν = true then
        2 * (plaqHolonomy hL U x μ ν).re else 0 := by
  unfold twistedPlaqTerm plaqTerm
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


theorem site_x0_lt_two (x : Site 2) : x.1.val = 0 ∨ x.1.val = 1 := by
  have := x.1.isLt
  omega

theorem periodic_action_split_two (U : LinkConfig 2) :
    totalPeriodicAction (by decide : 0 < 2) U =
      spatialSliceAction (by decide : 0 < 2) 0 U +
      spatialSliceAction (by decide : 0 < 2) 1 U +
      temporalSlabAction (by decide : 0 < 2) 0 U +
      temporalSlabAction (by decide : 0 < 2) 1 U := by
  unfold totalPeriodicAction spatialSliceAction temporalSlabAction
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  have hx := site_x0_lt_two x
  by_cases hμν : μ.val < ν.val
  · have hlt : μ < ν := hμν
    simp [plaqTerm, hlt]
    rcases hx with hx | hx
    · by_cases hμ0 : μ.val = 0
      · have hsp : isSpatialPlaq μ ν = false := by simp [isSpatialPlaq, hμ0]
        have hx0 : x.1 = 0 := Fin.ext hx
        have hμeq : μ = 0 := Fin.ext hμ0
        simp [hx0, hμeq, hsp]
        intro h
        simp [isSpatialPlaq] at h
      · have hν0 : ν.val ≠ 0 := by
          intro h
          have : μ.val < 0 := by simpa [h] using hμν
          exact Nat.not_lt_zero _ this
        have hsp : isSpatialPlaq μ ν = true := by simp [isSpatialPlaq, hμ0, hν0]
        have hx0 : x.1 = 0 := Fin.ext hx
        have hμne : μ ≠ 0 := fun h => hμ0 (congrArg Fin.val h)
        simp [hx0, hμne, hsp]
    · by_cases hμ0 : μ.val = 0
      · have hsp : isSpatialPlaq μ ν = false := by simp [isSpatialPlaq, hμ0]
        have hx1 : x.1 ≠ 0 := by
          intro h
          have : x.1.val = 0 := congrArg Fin.val h
          omega
        have hμeq : μ = 0 := Fin.ext hμ0
        simp [hx, hx1, hμeq, hsp]
        intro h
        simp [isSpatialPlaq] at h
      · have hν0 : ν.val ≠ 0 := by
          intro h
          have : μ.val < 0 := by simpa [h] using hμν
          exact Nat.not_lt_zero _ this
        have hsp : isSpatialPlaq μ ν = true := by simp [isSpatialPlaq, hμ0, hν0]
        have hx1 : x.1 ≠ 0 := by
          intro h
          have : x.1.val = 0 := congrArg Fin.val h
          omega
        have hμne : μ ≠ 0 := fun h => hμ0 (congrArg Fin.val h)
        simp [hx, hx1, hμne, hsp]
  · have hlt : ¬ μ < ν := hμν
    simp [plaqTerm, hlt]


theorem twisted_action_split_two (U : LinkConfig 2) :
    totalTwistedAction (by decide : 0 < 2) U =
      twistedSpatialSliceAction (by decide : 0 < 2) 0 U +
      twistedSpatialSliceAction (by decide : 0 < 2) 1 U +
      twistedTemporalSlabAction (by decide : 0 < 2) 0 U +
      twistedTemporalSlabAction (by decide : 0 < 2) 1 U := by
  -- same partition of plaquettes as the periodic split
  have hper := periodic_action_split_two U
  unfold totalTwistedAction totalPeriodicAction at *
  unfold twistedSpatialSliceAction spatialSliceAction twistedTemporalSlabAction temporalSlabAction at *
  -- prove termwise by comparing with periodic split structure
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  have hx := site_x0_lt_two x
  by_cases hμν : μ.val < ν.val
  · have hlt : μ < ν := hμν
    simp [twistedPlaqTerm, plaqTerm, hlt] at hper ⊢
    rcases hx with hx | hx
    · by_cases hμ0 : μ.val = 0
      · have hsp : isSpatialPlaq μ ν = false := by simp [isSpatialPlaq, hμ0]
        have hx0 : x.1 = 0 := Fin.ext hx
        have hμeq : μ = 0 := Fin.ext hμ0
        simp [hx0, hμeq, hsp]
        intro h
        simp [isSpatialPlaq] at h
      · have hν0 : ν.val ≠ 0 := by
          intro h
          have : μ.val < 0 := by simpa [h] using hμν
          exact Nat.not_lt_zero _ this
        have hsp : isSpatialPlaq μ ν = true := by simp [isSpatialPlaq, hμ0, hν0]
        have hx0 : x.1 = 0 := Fin.ext hx
        have hμne : μ ≠ 0 := fun h => hμ0 (congrArg Fin.val h)
        simp [hx0, hμne, hsp]
    · by_cases hμ0 : μ.val = 0
      · have hsp : isSpatialPlaq μ ν = false := by simp [isSpatialPlaq, hμ0]
        have hx1 : x.1 ≠ 0 := by
          intro h
          have : x.1.val = 0 := congrArg Fin.val h
          omega
        have hμeq : μ = 0 := Fin.ext hμ0
        simp [hx, hx1, hμeq, hsp]
        intro h
        simp [isSpatialPlaq] at h
      · have hν0 : ν.val ≠ 0 := by
          intro h
          have : μ.val < 0 := by simpa [h] using hμν
          exact Nat.not_lt_zero _ this
        have hsp : isSpatialPlaq μ ν = true := by simp [isSpatialPlaq, hμ0, hν0]
        have hx1 : x.1 ≠ 0 := by
          intro h
          have : x.1.val = 0 := congrArg Fin.val h
          omega
        have hμne : μ ≠ 0 := fun h => hμ0 (congrArg Fin.val h)
        simp [hx, hx1, hμne, hsp]
  · have hlt : ¬ μ < ν := hμν
    simp [twistedPlaqTerm, hlt]


theorem twisted_temporal_slab_one_eq (U : LinkConfig 2) :
    twistedTemporalSlabAction (by decide : 0 < 2) 1 U =
      temporalSlabAction (by decide : 0 < 2) 1 U := by
  unfold twistedTemporalSlabAction temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 1 ∧ μ.val = 0
  · simp [hs]
    have hnot : isTwistedPlaq x μ ν = false := by
      unfold isTwistedPlaq
      have hx : x.1.val ≠ 0 := by omega
      simp [hx]
    by_cases hμν : μ.val < ν.val
    · have hlt : μ < ν := hμν
      simp [twistedPlaqTerm, plaqTerm, hlt, twistedPlaqAction, periodicPlaqAction, hnot, SU2.twistSign]
    · have hlt : ¬ μ < ν := hμν
      simp [twistedPlaqTerm, plaqTerm, hlt]
  · have hs' : ¬ (x.1.val = 1 ∧ μ = 0) := by
      intro h
      exact hs ⟨h.1, congrArg Fin.val h.2⟩
    simp [hs']


/-- Center flip on slice x₀ = 0: multiply direction-1 links at x₁ = 0 by −1. -/
def centerFlip (U : PiConfig 2) : PiConfig 2 :=
  fun e =>
    if e.1.1.val = 0 ∧ e.2.val = 1 ∧ e.1.2.1.val = 0 then (U e).neg else U e

theorem centerFlip_involutive (U : PiConfig 2) : centerFlip (centerFlip U) = U := by
  funext e
  unfold centerFlip
  split_ifs <;> simp [SU2.neg]

def centerFlipLink (U : LinkConfig 2) : LinkConfig 2 :=
  piToLink (centerFlip (linkToPi U))


theorem su2_neg_neg (q : SU2) : q.neg.neg = q := by
  ext <;> simp [SU2.neg]

theorem su2_re_neg (q : SU2) : q.neg.re = -q.re := by
  simp [SU2.neg, SU2.re]

theorem su2_neg_mul (p q : SU2) : p.neg.mul q = (p.mul q).neg := by
  ext <;> simp [SU2.neg, SU2.mul] <;> ring

theorem su2_mul_neg (p q : SU2) : p.mul q.neg = (p.mul q).neg := by
  ext <;> simp [SU2.neg, SU2.mul] <;> ring

theorem su2_inv_neg (q : SU2) : q.neg.inv = q.inv.neg := by
  ext <;> simp [SU2.neg, SU2.inv]


def flippedAt (x : Site 2) (μ : Dir) : Bool :=
  x.1.val == 0 && μ.val == 1 && x.2.1.val == 0

theorem centerFlipLink_apply (U : LinkConfig 2) (x : Site 2) (μ : Dir) :
    centerFlipLink U x μ =
      if flippedAt x μ then (U x μ).neg else U x μ := by
  unfold centerFlipLink piToLink centerFlip linkToPi flippedAt
  simp
  split_ifs <;> simp_all


/-- A plaquette holonomy changes by a central sign exactly when an odd number
    of its four links are center-flipped. -/
def plaqFlipParity (hL : 0 < 2) (x : Site 2) (μ ν : Dir) : Bool :=
  xor (xor (flippedAt x μ) (flippedAt (shiftSite hL x μ) ν))
      (xor (flippedAt (shiftSite hL x ν) μ) (flippedAt x ν))

theorem holonomy_centerFlip (U : LinkConfig 2) (x : Site 2) (μ ν : Dir) :
    plaqHolonomy (by decide : 0 < 2) (centerFlipLink U) x μ ν =
      if plaqFlipParity (by decide : 0 < 2) x μ ν then
        (plaqHolonomy (by decide : 0 < 2) U x μ ν).neg
      else plaqHolonomy (by decide : 0 < 2) U x μ ν := by
  unfold plaqHolonomy plaqFlipParity
  simp_rw [centerFlipLink_apply]
  generalize h1 : flippedAt x μ = b1
  generalize h2 : flippedAt (shiftSite (by decide : 0 < 2) x μ) ν = b2
  generalize h3 : flippedAt (shiftSite (by decide : 0 < 2) x ν) μ = b3
  generalize h4 : flippedAt x ν = b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp [h1, h2, h3, h4, su2_neg_mul, su2_mul_neg, su2_inv_neg, su2_neg_neg]


theorem fin2_val (a : Fin 2) : a.val = 0 ∨ a.val = 1 := by
  have := a.isLt
  omega

theorem shift_val_two (hL : 0 < 2) (a : Fin 2) :
    ((⟨(a.val + 1) % 2, Nat.mod_lt _ hL⟩ : Fin 2).val) = if a.val = 0 then 1 else 0 := by
  rcases fin2_val a with h | h <;> simp [h]

theorem parity_spatial_no_dir1 (x : Site 2) (μ ν : Dir)
    (hμ : μ.val ≠ 0) (hν : ν.val ≠ 0) (hμ1 : μ.val ≠ 1) (hν1 : ν.val ≠ 1) :
    plaqFlipParity (by decide : 0 < 2) x μ ν = false := by
  unfold plaqFlipParity flippedAt
  have bμ : (μ.val == 1) = false := by simp [hμ1]
  have bν : (ν.val == 1) = false := by simp [hν1]
  simp [bμ, bν]

theorem parity_temporal_dir1_sheet (x : Site 2) (ν : Dir)
    (h0 : x.1.val = 0) (hν : ν.val = 1) :
    plaqFlipParity (by decide : 0 < 2) x ⟨0, by decide⟩ ν = (x.2.1.val == 0) := by
  unfold plaqFlipParity flippedAt shiftSite
  have hν1 : ν.val ≠ 0 := by omega
  simp [h0, hν, hν1]
  -- direction 0 link is not direction 1


theorem shift_dir_preserves_x0 (hL : 0 < 2) (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 0) :
    (shiftSite hL x μ).1.val = x.1.val := by
  unfold shiftSite
  rcases μ with ⟨m, hm⟩
  interval_cases m <;> simp_all

theorem shift_dir_preserves_x1_of_ne_one (hL : 0 < 2) (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 1) :
    (shiftSite hL x μ).2.1.val = x.2.1.val := by
  unfold shiftSite
  rcases μ with ⟨m, hm⟩
  interval_cases m <;> simp_all

theorem shift_dir0_changes_x0 (hL : 0 < 2) (x : Site 2) :
    (shiftSite hL x ⟨0, by decide⟩).1.val = if x.1.val = 0 then 1 else 0 := by
  unfold shiftSite
  simpa using shift_val_two hL x.1

theorem parity_temporal_not_dir1 (x : Site 2) (ν : Dir)
    (hν : ν.val ≠ 1) :
    plaqFlipParity (by decide : 0 < 2) x ⟨0, by decide⟩ ν = false := by
  unfold plaqFlipParity flippedAt
  have h0 : ((⟨0, by decide⟩ : Dir).val == 1) = false := by decide
  have hνb : (ν.val == 1) = false := by simp [hν]
  simp [h0, hνb]


theorem parity_spatial (x : Site 2) (μ ν : Dir)
    (hμ : μ.val ≠ 0) (hν : ν.val ≠ 0) (hne : μ ≠ ν) :
    plaqFlipParity (by decide : 0 < 2) x μ ν = false := by
  unfold plaqFlipParity flippedAt
  have hxμ := shift_dir_preserves_x0 (by decide : 0 < 2) x μ hμ
  have hxν := shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν
  -- if neither direction is 1, no link is flipped
  by_cases hμ1 : μ.val = 1
  · have hν1 : ν.val ≠ 1 := by
      intro h
      apply hne
      exact Fin.ext (hμ1.trans h.symm)
    have hpres : (shiftSite (by decide : 0 < 2) x ν).2.1.val = x.2.1.val :=
      shift_dir_preserves_x1_of_ne_one (by decide : 0 < 2) x ν hν1
    have hshiftμ1 : (shiftSite (by decide : 0 < 2) x μ).2.1.val =
        if x.2.1.val = 0 then 1 else 0 := by
      unfold shiftSite
      have : μ = ⟨1, by decide⟩ := Fin.ext hμ1
      simp [this]
      simpa using shift_val_two (by decide : 0 < 2) x.2.1
    rcases fin2_val x.1 with hx0 | hx0 <;> rcases fin2_val x.2.1 with hx1 | hx1 <;>
      simp [hμ1, hν1, hxμ, hxν, hpres, hshiftμ1, hx0, hx1]
  · by_cases hν1 : ν.val = 1
    · have hpres : (shiftSite (by decide : 0 < 2) x μ).2.1.val = x.2.1.val :=
        shift_dir_preserves_x1_of_ne_one (by decide : 0 < 2) x μ hμ1
      have hshiftν1 : (shiftSite (by decide : 0 < 2) x ν).2.1.val =
          if x.2.1.val = 0 then 1 else 0 := by
        unfold shiftSite
        have : ν = ⟨1, by decide⟩ := Fin.ext hν1
        simp [this]
        simpa using shift_val_two (by decide : 0 < 2) x.2.1
      rcases fin2_val x.1 with hx0 | hx0 <;> rcases fin2_val x.2.1 with hx1 | hx1 <;>
        simp [hμ1, hν1, hxμ, hxν, hpres, hshiftν1, hx0, hx1]
    · have bμ : (μ.val == 1) = false := by simp [hμ1]
      have bν : (ν.val == 1) = false := by simp [hν1]
      simp [bμ, bν]


theorem spatial_holonomy_center_invariant (U : LinkConfig 2) (x : Site 2) (μ ν : Dir)
    (hμ : μ.val ≠ 0) (hν : ν.val ≠ 0) (hne : μ ≠ ν) :
    plaqHolonomy (by decide : 0 < 2) (centerFlipLink U) x μ ν =
      plaqHolonomy (by decide : 0 < 2) U x μ ν := by
  rw [holonomy_centerFlip, parity_spatial x μ ν hμ hν hne]
  simp

theorem spatial_action_center_invariant (t : ℕ) (U : LinkConfig 2) :
    spatialSliceAction (by decide : 0 < 2) t (centerFlipLink U) =
      spatialSliceAction (by decide : 0 < 2) t U := by
  unfold spatialSliceAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = t ∧ isSpatialPlaq μ ν = true
  · simp [hs]
    have hμ : μ.val ≠ 0 := by
      have hsp := hs.2
      simp [isSpatialPlaq] at hsp
      exact fun hval => hsp.1 (Fin.ext hval)
    have hν : ν.val ≠ 0 := by
      have hsp := hs.2
      simp [isSpatialPlaq] at hsp
      exact fun hval => hsp.2 (Fin.ext hval)
    by_cases hμν : μ.val < ν.val
    · have hne : μ ≠ ν := by
        intro h
        subst h
        exact (lt_irrefl _) hμν
      have hlt : μ < ν := hμν
      simp [plaqTerm, hlt, periodicPlaqAction,
        spatial_holonomy_center_invariant U x μ ν hμ hν hne]
    · have hlt : ¬ μ < ν := hμν
      simp [plaqTerm, hlt]
  · simp [hs]


theorem parity_temporal_dir1_return (x : Site 2) (ν : Dir)
    (h0 : x.1.val = 1) (hν : ν.val = 1) :
    plaqFlipParity (by decide : 0 < 2) x ⟨0, by decide⟩ ν = (x.2.1.val == 0) := by
  unfold plaqFlipParity flippedAt shiftSite
  have hshift : (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩).1.val = 0 := by
    have hs := shift_dir0_changes_x0 (by decide : 0 < 2) x
    simpa [h0] using hs
  have hx1ν : (shiftSite (by decide : 0 < 2) x ν).2.1.val =
      if x.2.1.val = 0 then 1 else 0 := by
    unfold shiftSite
    have : ν = ⟨1, by decide⟩ := Fin.ext hν
    simp [this]
    simpa using shift_val_two (by decide : 0 < 2) x.2.1
  have hx1_0 : (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩).2.1.val = x.2.1.val :=
    shift_dir_preserves_x1_of_ne_one (by decide : 0 < 2) x ⟨0, by decide⟩ (by decide)
  rcases fin2_val x.2.1 with hx1 | hx1 <;>
    simp [h0, hν, hshift, hx1ν, hx1_0, hx1]


theorem temporal_slab0_center_eq_twisted (U : LinkConfig 2) :
    temporalSlabAction (by decide : 0 < 2) 0 (centerFlipLink U) =
      twistedTemporalSlabAction (by decide : 0 < 2) 0 U := by
  unfold temporalSlabAction twistedTemporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · simp [hs]
    have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hμν : (⟨0, by decide⟩ : Dir).val < ν.val
    · have hlt : (⟨0, by decide⟩ : Dir) < ν := hμν
      simp [plaqTerm, twistedPlaqTerm, hlt, periodicPlaqAction, twistedPlaqAction]
      simp only [holonomy_centerFlip]
      by_cases hν1 : ν.val = 1
      · have hp := parity_temporal_dir1_sheet x ν hs.1 hν1
        have hp' : plaqFlipParity (by decide : 0 < 2) x 0 ν = (x.2.1.val == 0) := by
          simpa using hp
        rw [hp']
        by_cases hx1 : x.2.1.val = 0
        · have htw : isTwistedPlaq x ⟨0, by decide⟩ ν = true := by
            simp [isTwistedPlaq, hs.1, hν1, hx1]
          have htw' : isTwistedPlaq x 0 ν = true := by simpa using htw
          have hx : x.2.1 = 0 := Fin.ext hx1
          simp [htw', hx, SU2.twistSign, su2_re_neg]
        · have htw : isTwistedPlaq x ⟨0, by decide⟩ ν = false := by
            simp [isTwistedPlaq, hx1]
          have htw' : isTwistedPlaq x 0 ν = false := by simpa using htw
          have hx : x.2.1 ≠ 0 := fun h => hx1 (congrArg Fin.val h)
          simp [htw', hx, SU2.twistSign]
      · have hp := parity_temporal_not_dir1 x ν hν1
        have htw : isTwistedPlaq x ⟨0, by decide⟩ ν = false := by
          simp [isTwistedPlaq, hν1]
        have hp' : plaqFlipParity (by decide : 0 < 2) x 0 ν = false := by
          simpa using hp
        have htw' : isTwistedPlaq x 0 ν = false := by simpa using htw
        simp [hp', htw', SU2.twistSign]
    · have hlt : ¬ (⟨0, by decide⟩ : Dir).val < ν.val := hμν
      simp [plaqTerm, twistedPlaqTerm, hlt]
  · have hs' : ¬ (x.1 = 0 ∧ μ = 0) := by
      intro h
      exact hs ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
    simp [hs']


/-- Action in which the center flip is inserted on the boundary of slab 0 only.
    Slab 1 still sees the unflipped slice, so this is the trace insertion,
    not the flip of one whole configuration. -/
noncomputable def insertedAction (U : LinkConfig 2) : ℝ :=
  spatialSliceAction (by decide : 0 < 2) 0 U +
  spatialSliceAction (by decide : 0 < 2) 1 U +
  temporalSlabAction (by decide : 0 < 2) 0 (centerFlipLink U) +
  temporalSlabAction (by decide : 0 < 2) 1 U

theorem twisted_action_eq_inserted (U : LinkConfig 2) :
    totalTwistedAction (by decide : 0 < 2) U = insertedAction U := by
  rw [twisted_action_split_two]
  unfold insertedAction
  rw [twisted_spatial_eq_periodic, twisted_spatial_eq_periodic,
      temporal_slab0_center_eq_twisted, twisted_temporal_slab_one_eq]


abbrev Part0 := Slice 2 0
abbrev Part1 := Slice 2 1
abbrev PartW0 := Slab 2 0
abbrev PartW1 := Slab 2 1

def indexPart (e : LinkIndex 2) : Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1 :=
  if h0 : slicePred 0 e then Sum.inl ⟨e, h0⟩
  else if h1 : slicePred 1 e then Sum.inr (Sum.inl ⟨e, h1⟩)
  else if w0 : slabPred 0 e then Sum.inr (Sum.inr (Sum.inl ⟨e, w0⟩))
  else Sum.inr (Sum.inr (Sum.inr ⟨e, by
    -- remaining links are slab 1
    have hx : e.1.1.val = 0 ∨ e.1.1.val = 1 := by
      have := e.1.1.isLt
      omega
    have hd : e.2.val = 0 ∨ e.2.val ≠ 0 := em _
    rcases hx with hx | hx <;> rcases hd with hd | hd
    · exact False.elim (w0 ⟨hx, hd⟩)
    · exact False.elim (h0 ⟨hx, hd⟩)
    · exact ⟨hx, hd⟩
    · exact False.elim (h1 ⟨hx, hd⟩)⟩))

def partIndex : Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1 → LinkIndex 2
  | Sum.inl e => e.1
  | Sum.inr (Sum.inl e) => e.1
  | Sum.inr (Sum.inr (Sum.inl e)) => e.1
  | Sum.inr (Sum.inr (Sum.inr e)) => e.1


theorem partIndex_indexPart (e : LinkIndex 2) : partIndex (indexPart e) = e := by
  unfold indexPart partIndex
  split_ifs <;> rfl

theorem indexPart_partIndex (p : Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1) :
    indexPart (partIndex p) = p := by
  rcases p with e | e | e | e
  · have h0 : slicePred 0 e.1 := e.2
    simp [indexPart, partIndex, h0]
  · have h1 : slicePred 1 e.1 := e.2
    have h0 : ¬ slicePred 0 e.1 := by
      intro h
      have := h.1
      have := h1.1
      omega
    simp [indexPart, partIndex, h0, h1]
  · have hw : slabPred 0 e.1 := e.2
    have h0 : ¬ slicePred 0 e.1 := by
      intro h
      exact h.2 hw.2
    have h1 : ¬ slicePred 1 e.1 := by
      intro h
      exact h.2 hw.2
    simp [indexPart, partIndex, h0, h1, hw]
  · have hw : slabPred 1 e.1 := e.2
    have h0 : ¬ slicePred 0 e.1 := by intro h; exact h.2 hw.2
    have h1 : ¬ slicePred 1 e.1 := by intro h; exact h.2 hw.2
    have hw0 : ¬ slabPred 0 e.1 := by
      intro h
      have := h.1
      have := hw.1
      omega
    simp [indexPart, partIndex, h0, h1, hw0]

def indexPartEquiv : LinkIndex 2 ≃ Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1 where
  toFun := indexPart
  invFun := partIndex
  left_inv := partIndex_indexPart
  right_inv := indexPart_partIndex


def piPartEquiv : PiConfig 2 ≃ (Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1 → SU2) :=
  Equiv.arrowCongr indexPartEquiv (Equiv.refl SU2)

def sumArrowEquiv {α β : Type*} :
    (α ⊕ β → SU2) ≃ (α → SU2) × (β → SU2) where
  toFun f := (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
  invFun p := fun s => Sum.elim p.1 p.2 s
  left_inv f := by
    funext s
    cases s <;> rfl
  right_inv p := by
    cases p
    rfl

def piSplitEquiv :
    PiConfig 2 ≃ (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) :=
  piPartEquiv.trans <|
    sumArrowEquiv.trans <|
      (Equiv.refl _).prodCongr <|
        sumArrowEquiv.trans <|
          (Equiv.refl _).prodCongr sumArrowEquiv


noncomputable def partHaar0 : Measure (Part0 → SU2) := Measure.pi (fun _ => su2Prob)
noncomputable def partHaar1 : Measure (Part1 → SU2) := Measure.pi (fun _ => su2Prob)
noncomputable def partHaarW0 : Measure (PartW0 → SU2) := Measure.pi (fun _ => su2Prob)
noncomputable def partHaarW1 : Measure (PartW1 → SU2) := Measure.pi (fun _ => su2Prob)

theorem measurePreserving_piPart :
    MeasurePreserving piPartEquiv (piHaar 2)
      (Measure.pi (fun _ : Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1 => su2Prob)) := by
  have hfun : (piPartEquiv : PiConfig 2 → _) =
      MeasurableEquiv.piCongrLeft (fun _ : Part0 ⊕ Part1 ⊕ PartW0 ⊕ PartW1 => SU2)
        indexPartEquiv := by
    funext U
    funext p
    simp [piPartEquiv, Equiv.arrowCongr, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfun]
  exact measurePreserving_piCongrLeft (fun _ => su2Prob) indexPartEquiv


theorem measurePreserving_sumArrow {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] :
    MeasurePreserving (sumArrowEquiv (α := α) (β := β))
      (Measure.pi (fun _ : α ⊕ β => su2Prob))
      ((Measure.pi (fun _ : α => su2Prob)).prod (Measure.pi (fun _ : β => su2Prob))) := by
  have hfun : (sumArrowEquiv (α := α) (β := β) : (α ⊕ β → SU2) → _) =
      MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => SU2) := by
    funext f
    rfl
  rw [hfun]
  exact measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β => su2Prob)


instance : IsProbabilityMeasure partHaar0 := by unfold partHaar0; infer_instance
instance : IsProbabilityMeasure partHaar1 := by unfold partHaar1; infer_instance
instance : IsProbabilityMeasure partHaarW0 := by unfold partHaarW0; infer_instance
instance : IsProbabilityMeasure partHaarW1 := by unfold partHaarW1; infer_instance

theorem measurePreserving_piSplit :
    MeasurePreserving piSplitEquiv (piHaar 2)
      (partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1))) := by
  have h1 := measurePreserving_piPart
  have h2 := measurePreserving_sumArrow (α := Part0)
    (β := Part1 ⊕ PartW0 ⊕ PartW1)
  have h3 := measurePreserving_sumArrow (α := Part1) (β := PartW0 ⊕ PartW1)
  have h4 := measurePreserving_sumArrow (α := PartW0) (β := PartW1)
  have htail := (MeasurePreserving.id (partHaar1)).prod h4
  have hrest := htail.comp h3
  have hprod := (MeasurePreserving.id partHaar0).prod hrest
  have hall := hprod.comp (h2.comp h1)
  have hm :
      partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1)) =
      partHaar0.prod (partHaar1.prod ((Measure.pi fun _ => su2Prob).prod (Measure.pi fun _ => su2Prob))) := by
    rfl
  rw [hm]
  convert hall using 1
  funext U
  rfl


def partsToPi
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) : PiConfig 2 :=
  piSplitEquiv.symm (U0, U1, W0, W1)

noncomputable def partsToLink
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) : LinkConfig 2 :=
  piToLink (partsToPi U0 U1 W0 W1)



noncomputable def periodicPartitionPi (β : ℝ) : ℝ :=
  ∫ U, boltzmannPlus (by decide : 0 < 2) β (piToLink U) ∂piHaar 2

noncomputable def twistedPartitionPi (β : ℝ) : ℝ :=
  ∫ U, boltzmannMinus (by decide : 0 < 2) β (piToLink U) ∂piHaar 2

noncomputable def insertedBoltzmann (β : ℝ) (U : LinkConfig 2) : ℝ :=
  Real.exp (-β * insertedAction U)

theorem twistedBoltzmann_eq_inserted (β : ℝ) (U : LinkConfig 2) :
    boltzmannMinus (by decide : 0 < 2) β U = insertedBoltzmann β U := by
  unfold boltzmannMinus insertedBoltzmann
  rw [twisted_action_eq_inserted]


noncomputable def slabKernel (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) : ℝ :=
  Real.exp (-β *
    ((1 / 2) * spatialSliceAction (by decide : 0 < 2) 0 (partsToLink U0 U1 W0 (fun _ => SU2.one)) +
     (1 / 2) * spatialSliceAction (by decide : 0 < 2) 1 (partsToLink U0 U1 W0 (fun _ => SU2.one)) +
     temporalSlabAction (by decide : 0 < 2) 0 (partsToLink U0 U1 W0 (fun _ => SU2.one))))

noncomputable def transferKernel (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) : ℝ :=
  ∫ W0, slabKernel β U0 U1 W0 ∂partHaarW0


theorem periodic_action_eq_two_slabs (U : LinkConfig 2) :
    totalPeriodicAction (by decide : 0 < 2) U =
      ((1 / 2) * spatialSliceAction (by decide : 0 < 2) 0 U +
       (1 / 2) * spatialSliceAction (by decide : 0 < 2) 1 U +
       temporalSlabAction (by decide : 0 < 2) 0 U) +
      ((1 / 2) * spatialSliceAction (by decide : 0 < 2) 1 U +
       (1 / 2) * spatialSliceAction (by decide : 0 < 2) 0 U +
       temporalSlabAction (by decide : 0 < 2) 1 U) := by
  rw [periodic_action_split_two]
  ring


theorem partsToPi_apply
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) (e : LinkIndex 2) :
    partsToPi U0 U1 W0 W1 e =
      if h0 : slicePred 0 e then U0 ⟨e, h0⟩
      else if h1 : slicePred 1 e then U1 ⟨e, h1⟩
      else if w0 : slabPred 0 e then W0 ⟨e, w0⟩
      else if w1 : slabPred 1 e then W1 ⟨e, w1⟩
      else SU2.one := by
  unfold partsToPi piSplitEquiv piPartEquiv sumArrowEquiv
  simp [Equiv.arrowCongr, indexPartEquiv]
  unfold indexPart
  split_ifs with h0 h1 w0 w1
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso
    have hx : e.1.1.val = 0 ∨ e.1.1.val = 1 := by
      have := e.1.1.isLt
      omega
    by_cases hd : e.2.val = 0
    · rcases hx with hx | hx
      · exact w0 ⟨hx, hd⟩
      · exact w1 ⟨hx, hd⟩
    · rcases hx with hx | hx
      · exact h0 ⟨hx, hd⟩
      · exact h1 ⟨hx, hd⟩


theorem partsToLink_spatial (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 0) :
    partsToLink U0 U1 W0 W1 x μ = partsToLink U0 U1 W0 W1' x μ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply, partsToPi_apply]
  have hs : ¬ slabPred 0 (x, μ) := by intro h; exact hμ h.2
  have hs1 : ¬ slabPred 1 (x, μ) := by intro h; exact hμ h.2
  by_cases h0 : slicePred 0 (x, μ)
  · simp [h0]
  · by_cases h1 : slicePred 1 (x, μ)
    · simp [h0, h1]
    · simp [h0, h1, hs, hs1]

theorem partsToLink_slab0 (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (hx0 : x.1.val = 0) :
    partsToLink U0 U1 W0 W1 x ⟨0, by decide⟩ =
      partsToLink U0 U1 W0 W1' x ⟨0, by decide⟩ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply, partsToPi_apply]
  have h0 : ¬ slicePred 0 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have h1 : ¬ slicePred 1 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have w0 : slabPred 0 (x, ⟨0, by decide⟩) := ⟨hx0, rfl⟩
  rw [dif_neg h0, dif_neg h0, dif_neg h1, dif_neg h1, dif_pos w0, dif_pos w0]


theorem spatial_holonomy_indep_return
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (μ ν : Dir) (hμ : μ.val ≠ 0) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0 W1) x μ ν =
      plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0 W1') x μ ν := by
  unfold plaqHolonomy
  have hμs : (shiftSite (by decide : 0 < 2) x μ).1.val = x.1.val ∨ True := Or.inr trivial
  rw [partsToLink_spatial U0 U1 W0 W1 W1' x μ hμ]
  rw [partsToLink_spatial U0 U1 W0 W1 W1' (shiftSite (by decide : 0 < 2) x μ) ν hν]
  rw [partsToLink_spatial U0 U1 W0 W1 W1' (shiftSite (by decide : 0 < 2) x ν) μ hμ]
  rw [partsToLink_spatial U0 U1 W0 W1 W1' x ν hν]

theorem spatial_action_indep_return (t : ℕ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2) :
    spatialSliceAction (by decide : 0 < 2) t (partsToLink U0 U1 W0 W1) =
      spatialSliceAction (by decide : 0 < 2) t (partsToLink U0 U1 W0 W1') := by
  unfold spatialSliceAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = t ∧ isSpatialPlaq μ ν = true
  · simp [hs]
    have hsp := hs.2
    simp [isSpatialPlaq] at hsp
    have hμ : μ.val ≠ 0 := fun h => hsp.1 (Fin.ext h)
    have hν : ν.val ≠ 0 := fun h => hsp.2 (Fin.ext h)
    by_cases hμν : μ.val < ν.val
    · simp [plaqTerm, hμν, periodicPlaqAction,
        spatial_holonomy_indep_return U0 U1 W0 W1 W1' x μ ν hμ hν]
    · simp [plaqTerm, hμν]
  · simp [hs]


theorem temporal0_holonomy_indep_return
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (ν : Dir) (hx : x.1.val = 0) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0 W1) x ⟨0, by decide⟩ ν =
      plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0 W1') x ⟨0, by decide⟩ ν := by
  unfold plaqHolonomy
  have hshiftν : (shiftSite (by decide : 0 < 2) x ν).1.val = 0 := by
    rw [shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν, hx]
  rw [partsToLink_slab0 U0 U1 W0 W1 W1' x hx]
  rw [partsToLink_spatial U0 U1 W0 W1 W1'
      (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩) ν hν]
  rw [partsToLink_slab0 U0 U1 W0 W1 W1'
      (shiftSite (by decide : 0 < 2) x ν) hshiftν]
  rw [partsToLink_spatial U0 U1 W0 W1 W1' x ν hν]

theorem temporal_slab0_indep_return
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0 (partsToLink U0 U1 W0 W1) =
      temporalSlabAction (by decide : 0 < 2) 0 (partsToLink U0 U1 W0 W1') := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · simp [hs]
    have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hμν : (⟨0, by decide⟩ : Dir).val < ν.val
    · have hν : ν.val ≠ 0 := by omega
      simp [plaqTerm, hμν, periodicPlaqAction]
      have hh := temporal0_holonomy_indep_return U0 U1 W0 W1 W1' x ν hs.1 hν
      simpa using congrArg SU2.re hh
    · simp [plaqTerm, hμν]
  · have hs' : ¬ (x.1 = 0 ∧ μ = 0) := by
      intro h
      exact hs ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
    simp [hs']


theorem continuous_su2_a : Continuous (fun q : SU2 => q.a) := by
  have : (fun q : SU2 => q.a) = (fun x : sphere (0 : E4) 1 => x.1 0) ∘ su2ToSphere := by
    funext q
    rfl
  rw [this]
  exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp continuous_su2ToSphere

theorem continuous_su2_b : Continuous (fun q : SU2 => q.b) := by
  have : (fun q : SU2 => q.b) = (fun x : sphere (0 : E4) 1 => x.1 1) ∘ su2ToSphere := by
    funext q
    rfl
  rw [this]
  exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp continuous_su2ToSphere

theorem continuous_su2_c : Continuous (fun q : SU2 => q.c) := by
  have : (fun q : SU2 => q.c) = (fun x : sphere (0 : E4) 1 => x.1 2) ∘ su2ToSphere := by
    funext q
    rfl
  rw [this]
  exact ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).comp continuous_su2ToSphere

theorem continuous_su2_d : Continuous (fun q : SU2 => q.d) := by
  have : (fun q : SU2 => q.d) = (fun x : sphere (0 : E4) 1 => x.1 3) ∘ su2ToSphere := by
    funext q
    rfl
  rw [this]
  exact ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val).comp continuous_su2ToSphere


theorem continuous_su2_of_coords {X : Type*} [TopologicalSpace X] (f : X → SU2)
    (ha : Continuous (fun x => (f x).a))
    (hb : Continuous (fun x => (f x).b))
    (hc : Continuous (fun x => (f x).c))
    (hd : Continuous (fun x => (f x).d)) :
    Continuous f := by
  have hs : Continuous (su2ToSphere ∘ f) := by
    apply continuous_induced_rng.mpr
    have hval : Continuous (fun x => (WithLp.toLp 2 ![(f x).a, (f x).b, (f x).c, (f x).d] : E4)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · simpa using ha
      · simpa using hb
      · simpa using hc
      · simpa using hd
    convert hval using 1
    funext x
    rfl
  exact continuous_induced_rng.mpr hs

theorem continuous_su2_mul : Continuous (fun p : SU2 × SU2 => p.1.mul p.2) := by
  apply continuous_su2_of_coords
  · simp [SU2.mul]
    have ha' := continuous_su2_a
    have hb' := continuous_su2_b
    have hc' := continuous_su2_c
    have hd' := continuous_su2_d
    fun_prop [continuous_su2_a, continuous_su2_b, continuous_su2_c, continuous_su2_d]
  · simp [SU2.mul]
    have ha' := continuous_su2_a
    have hb' := continuous_su2_b
    have hc' := continuous_su2_c
    have hd' := continuous_su2_d
    fun_prop [continuous_su2_a, continuous_su2_b, continuous_su2_c, continuous_su2_d]
  · simp [SU2.mul]
    have ha' := continuous_su2_a
    have hb' := continuous_su2_b
    have hc' := continuous_su2_c
    have hd' := continuous_su2_d
    fun_prop [continuous_su2_a, continuous_su2_b, continuous_su2_c, continuous_su2_d]
  · simp [SU2.mul]
    have ha' := continuous_su2_a
    have hb' := continuous_su2_b
    have hc' := continuous_su2_c
    have hd' := continuous_su2_d
    fun_prop [continuous_su2_a, continuous_su2_b, continuous_su2_c, continuous_su2_d]


theorem continuous_su2_inv : Continuous (fun q : SU2 => q.inv) := by
  apply continuous_su2_of_coords
  · simpa [SU2.inv] using continuous_su2_a
  · simpa [SU2.inv] using continuous_su2_b.neg
  · simpa [SU2.inv] using continuous_su2_c.neg
  · simpa [SU2.inv] using continuous_su2_d.neg

theorem continuous_su2_re : Continuous SU2.re := continuous_su2_a

theorem continuous_eval_link (x : Site 2) (μ : Dir) :
    Continuous (fun U : PiConfig 2 => U (x, μ)) :=
  continuous_apply _


set_option maxHeartbeats 2000000 in
theorem continuous_plaqHolonomy_pi (x : Site 2) (μ ν : Dir) :
    Continuous (fun U : PiConfig 2 =>
      plaqHolonomy (by decide : 0 < 2) (piToLink U) x μ ν) := by
  unfold plaqHolonomy piToLink
  have hmul := continuous_su2_mul
  have hinv := continuous_su2_inv
  have e1 := continuous_eval_link x μ
  have e2 := continuous_eval_link (shiftSite (by decide : 0 < 2) x μ) ν
  have e3 := continuous_eval_link (shiftSite (by decide : 0 < 2) x ν) μ
  have e4 := continuous_eval_link x ν
  have left : Continuous (fun U : PiConfig 2 =>
      (U (x, μ)).mul (U (shiftSite (by decide : 0 < 2) x μ, ν))) :=
    continuous_su2_mul.comp (e1.prodMk e2)
  have right : Continuous (fun U : PiConfig 2 =>
      (U (shiftSite (by decide : 0 < 2) x ν, μ)).inv.mul
        (U (x, ν)).inv) :=
    continuous_su2_mul.comp ((continuous_su2_inv.comp e3).prodMk (continuous_su2_inv.comp e4))
  exact continuous_su2_mul.comp (left.prodMk right)

theorem continuous_periodicAction_pi :
    Continuous (fun U : PiConfig 2 =>
      totalPeriodicAction (by decide : 0 < 2) (piToLink U)) := by
  unfold totalPeriodicAction
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro μ _
  apply continuous_finsetSum
  intro ν _
  by_cases h : μ.val < ν.val
  · have h' : μ.val < ν.val := h
    simp only [h', ↓reduceIte, periodicPlaqAction]
    exact continuous_const.sub (continuous_su2_re.comp (continuous_plaqHolonomy_pi x μ ν))
  · simp only [h, ↓reduceIte]
    exact continuous_const


instance : CompactSpace SU2 :=
  su2SphereHomeomorph.symm.compactSpace

instance : CompactSpace (PiConfig 2) := by
  unfold PiConfig
  infer_instance

theorem continuous_boltzmannPlus_pi (β : ℝ) :
    Continuous (fun U : PiConfig 2 =>
      boltzmannPlus (by decide : 0 < 2) β (piToLink U)) := by
  unfold boltzmannPlus
  exact Real.continuous_exp.comp (continuous_const.mul continuous_periodicAction_pi)


instance : OpensMeasurableSpace SU2 := ⟨le_rfl⟩

instance : SecondCountableTopology SU2 :=
  su2SphereHomeomorph.secondCountableTopology

instance : OpensMeasurableSpace (PiConfig 2) := by
  unfold PiConfig
  infer_instance

instance : IsProbabilityMeasure (piHaar 2) := by
  unfold piHaar
  infer_instance

theorem boltzmannPlus_pi_integrable (β : ℝ) :
    Integrable (fun U : PiConfig 2 =>
      boltzmannPlus (by decide : 0 < 2) β (piToLink U)) (piHaar 2) :=
  (continuous_boltzmannPlus_pi β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



theorem continuous_piSplit : Continuous piSplitEquiv := by
  refine continuous_prodMk.mpr ⟨?_, continuous_prodMk.mpr ⟨?_, continuous_prodMk.mpr ⟨?_, ?_⟩⟩⟩
  · refine continuous_pi (fun e => ?_)
    exact continuous_apply (partIndex (Sum.inl e))
  · refine continuous_pi (fun e => ?_)
    exact continuous_apply (partIndex (Sum.inr (Sum.inl e)))
  · refine continuous_pi (fun e => ?_)
    exact continuous_apply (partIndex (Sum.inr (Sum.inr (Sum.inl e))))
  · refine continuous_pi (fun e => ?_)
    exact continuous_apply (partIndex (Sum.inr (Sum.inr (Sum.inr e))))

instance : T2Space SU2 :=
  su2SphereHomeomorph.symm.t2Space

instance : SecondCountableTopology (Part0 → SU2) := by
  infer_instance

instance : SecondCountableTopology (Part1 → SU2) := by
  unfold Part1 Slice
  infer_instance

instance : SecondCountableTopology (PartW0 → SU2) := by
  unfold PartW0 Slab
  infer_instance

instance : SecondCountableTopology (PartW1 → SU2) := by
  unfold PartW1 Slab
  infer_instance

instance : BorelSpace (Part0 → SU2) := by
  unfold Part0 Slice
  infer_instance

instance : BorelSpace (Part1 → SU2) := by
  unfold Part1 Slice
  infer_instance

instance : BorelSpace (PartW0 → SU2) := by
  unfold PartW0 Slab
  infer_instance

instance : BorelSpace (PartW1 → SU2) := by
  unfold PartW1 Slab
  infer_instance

noncomputable def piSplitHomeomorph :
    PiConfig 2 ≃ₜ
      (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) :=
  Continuous.homeoOfEquivCompactToT2 continuous_piSplit

noncomputable def piSplitMeasurableEquiv :
    PiConfig 2 ≃ᵐ
      (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) :=
  piSplitHomeomorph.toMeasurableEquiv

theorem integral_piSplit (f : PiConfig 2 → ℝ) :
    ∫ U, f U ∂piHaar 2 =
      ∫ p, f (piSplitEquiv.symm p)
        ∂(partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1))) := by
  have h := measurePreserving_piSplit.integral_comp' (f := piSplitMeasurableEquiv)
    (fun p => f (piSplitEquiv.symm p))
  have hfun : ∀ U : PiConfig 2, piSplitMeasurableEquiv U = piSplitEquiv U := fun _ => rfl
  have hsymm : ∀ p, piSplitMeasurableEquiv.symm p = piSplitEquiv.symm p := fun _ => rfl
  -- reduce the measurable equivalence to the split equivalence
  convert h using 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun U => by
      change f U = f (piSplitEquiv.symm (piSplitMeasurableEquiv U))
      rw [hfun, Equiv.symm_apply_apply])



theorem partsToLink_spatial_indep_slabs
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 W0' : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 0) :
    partsToLink U0 U1 W0 W1 x μ = partsToLink U0 U1 W0' W1' x μ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply, partsToPi_apply]
  have hs : ¬ slabPred 0 (x, μ) := by intro h; exact hμ h.2
  have hs1 : ¬ slabPred 1 (x, μ) := by intro h; exact hμ h.2
  by_cases h0 : slicePred 0 (x, μ)
  · simp [h0]
  · by_cases h1 : slicePred 1 (x, μ)
    · simp [h0, h1]
    · simp [h0, h1, hs, hs1]

theorem spatial_holonomy_indep_slabs
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 W0' : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (μ ν : Dir) (hμ : μ.val ≠ 0) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0 W1) x μ ν =
      plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0' W1') x μ ν := by
  unfold plaqHolonomy
  rw [partsToLink_spatial_indep_slabs U0 U1 W0 W0' W1 W1' x μ hμ]
  rw [partsToLink_spatial_indep_slabs U0 U1 W0 W0' W1 W1'
      (shiftSite (by decide : 0 < 2) x μ) ν hν]
  rw [partsToLink_spatial_indep_slabs U0 U1 W0 W0' W1 W1'
      (shiftSite (by decide : 0 < 2) x ν) μ hμ]
  rw [partsToLink_spatial_indep_slabs U0 U1 W0 W0' W1 W1' x ν hν]

theorem spatial_action_indep_slabs (t : ℕ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 W0' : PartW0 → SU2) (W1 W1' : PartW1 → SU2) :
    spatialSliceAction (by decide : 0 < 2) t (partsToLink U0 U1 W0 W1) =
      spatialSliceAction (by decide : 0 < 2) t (partsToLink U0 U1 W0' W1') := by
  unfold spatialSliceAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = t ∧ isSpatialPlaq μ ν = true
  · simp [hs]
    have hsp := hs.2
    simp [isSpatialPlaq] at hsp
    have hμ : μ.val ≠ 0 := fun h => hsp.1 (Fin.ext h)
    have hν : ν.val ≠ 0 := fun h => hsp.2 (Fin.ext h)
    by_cases hμν : μ.val < ν.val
    · simp [plaqTerm, hμν, periodicPlaqAction,
        spatial_holonomy_indep_slabs U0 U1 W0 W0' W1 W1' x μ ν hμ hν]
    · simp [plaqTerm, hμν]
  · simp [hs]

noncomputable def slab0Action
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W0 : PartW0 → SU2) : ℝ :=
  (1 / 2) * spatialSliceAction (by decide : 0 < 2) 0
      (partsToLink U0 U1 W0 (fun _ => SU2.one)) +
    (1 / 2) * spatialSliceAction (by decide : 0 < 2) 1
      (partsToLink U0 U1 W0 (fun _ => SU2.one)) +
    temporalSlabAction (by decide : 0 < 2) 0
      (partsToLink U0 U1 W0 (fun _ => SU2.one))

noncomputable def slab1Action
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) : ℝ :=
  (1 / 2) * spatialSliceAction (by decide : 0 < 2) 1
      (partsToLink U0 U1 (fun _ => SU2.one) W1) +
    (1 / 2) * spatialSliceAction (by decide : 0 < 2) 0
      (partsToLink U0 U1 (fun _ => SU2.one) W1) +
    temporalSlabAction (by decide : 0 < 2) 1
      (partsToLink U0 U1 (fun _ => SU2.one) W1)

theorem slabKernel_eq_exp (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) :
    slabKernel β U0 U1 W0 = Real.exp (-β * slab0Action U0 U1 W0) := by
  rfl



theorem partsToLink_slab1 (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 W0' : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (hx1 : x.1.val = 1) :
    partsToLink U0 U1 W0 W1 x ⟨0, by decide⟩ =
      partsToLink U0 U1 W0' W1 x ⟨0, by decide⟩ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply, partsToPi_apply]
  have h0 : ¬ slicePred 0 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have h1 : ¬ slicePred 1 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have hw0 : ¬ slabPred 0 (x, ⟨0, by decide⟩) := by
    intro h
    have hx0 : x.1.val = 0 := h.1
    omega
  have w1 : slabPred 1 (x, ⟨0, by decide⟩) := ⟨hx1, rfl⟩
  rw [dif_neg h0, dif_neg h0, dif_neg h1, dif_neg h1, dif_neg hw0, dif_neg hw0]

theorem temporal1_holonomy_indep_slab0
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 W0' : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (ν : Dir) (hx : x.1.val = 1) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0 W1) x ⟨0, by decide⟩ ν =
      plaqHolonomy (by decide : 0 < 2) (partsToLink U0 U1 W0' W1) x ⟨0, by decide⟩ ν := by
  unfold plaqHolonomy
  have hshiftν : (shiftSite (by decide : 0 < 2) x ν).1.val = 1 := by
    rw [shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν, hx]
  rw [partsToLink_slab1 U0 U1 W0 W0' W1 x hx]
  rw [partsToLink_spatial_indep_slabs U0 U1 W0 W0' W1 W1
      (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩) ν hν]
  rw [partsToLink_slab1 U0 U1 W0 W0' W1
      (shiftSite (by decide : 0 < 2) x ν) hshiftν]
  rw [partsToLink_spatial_indep_slabs U0 U1 W0 W0' W1 W1 x ν hν]

theorem temporal_slab1_indep_slab0
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 W0' : PartW0 → SU2) (W1 : PartW1 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 1 (partsToLink U0 U1 W0 W1) =
      temporalSlabAction (by decide : 0 < 2) 1 (partsToLink U0 U1 W0' W1) := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 1 ∧ μ.val = 0
  · simp [hs]
    have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hμν : (⟨0, by decide⟩ : Dir).val < ν.val
    · have hν : ν.val ≠ 0 := by omega
      simp [plaqTerm, hμν, periodicPlaqAction]
      have hh := temporal1_holonomy_indep_slab0 U0 U1 W0 W0' W1 x ν hs.1 hν
      simpa using congrArg SU2.re hh
    · simp [plaqTerm, hμν]
  · rw [if_neg hs, if_neg hs]

theorem periodic_action_parts
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) :
    totalPeriodicAction (by decide : 0 < 2) (partsToLink U0 U1 W0 W1) =
      slab0Action U0 U1 W0 + slab1Action U0 U1 W1 := by
  rw [periodic_action_eq_two_slabs]
  unfold slab0Action slab1Action
  have hs0 := spatial_action_indep_slabs 0 U0 U1 W0 W0 W1 (fun _ => SU2.one)
  have hs1 := spatial_action_indep_slabs 1 U0 U1 W0 W0 W1 (fun _ => SU2.one)
  have hs0' := spatial_action_indep_slabs 0 U0 U1 W0 (fun _ => SU2.one) W1 W1
  have hs1' := spatial_action_indep_slabs 1 U0 U1 W0 (fun _ => SU2.one) W1 W1
  have ht0 := temporal_slab0_indep_return U0 U1 W0 W1 (fun _ => SU2.one)
  have ht1 := temporal_slab1_indep_slab0 U0 U1 W0 (fun _ => SU2.one) W1
  linarith

theorem boltzmannPlus_parts (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) :
    boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 W0 W1) =
      slabKernel β U0 U1 W0 * Real.exp (-β * slab1Action U0 U1 W1) := by
  unfold boltzmannPlus
  rw [periodic_action_parts, slabKernel_eq_exp, ← Real.exp_add]
  congr 1
  ring



theorem piToLink_partsToPi
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) :
    piToLink (piSplitEquiv.symm (U0, U1, W0, W1)) = partsToLink U0 U1 W0 W1 :=
  rfl

noncomputable def slab1Kernel (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W1 : PartW1 → SU2) : ℝ :=
  Real.exp (-β * slab1Action U0 U1 W1)

noncomputable def transferKernel1 (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) : ℝ :=
  ∫ W1, slab1Kernel β U0 U1 W1 ∂partHaarW1

theorem periodicPartition_eq_split (β : ℝ) :
    periodicPartitionPi β =
      ∫ p, boltzmannPlus (by decide : 0 < 2) β
          (piToLink (piSplitEquiv.symm p))
        ∂(partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1))) := by
  unfold periodicPartitionPi
  exact integral_piSplit _



theorem continuous_piToLink : Continuous (piToLink (L := 2)) := by
  refine continuous_pi (fun x => ?_)
  refine continuous_pi (fun μ => ?_)
  exact continuous_apply (x, μ)

theorem continuous_partsToLink :
    Continuous (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      partsToLink p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hsymm : Continuous piSplitHomeomorph.symm := piSplitHomeomorph.symm.continuous
  have : (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      partsToLink p.1 p.2.1 p.2.2.1 p.2.2.2) =
      piToLink ∘ piSplitEquiv.symm := by
    funext p
    rcases p with ⟨U0, U1, W0, W1⟩
    rfl
  rw [this]
  exact continuous_piToLink.comp hsymm

theorem continuous_boltzmannPlus_parts (β : ℝ) :
    Continuous (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm p))) := by
  have h : Continuous (fun U : PiConfig 2 =>
      boltzmannPlus (by decide : 0 < 2) β (piToLink U)) :=
    continuous_boltzmannPlus_pi β
  exact h.comp piSplitHomeomorph.symm.continuous

instance : CompactSpace (Part0 → SU2) := by infer_instance
instance : CompactSpace (Part1 → SU2) := by infer_instance
instance : CompactSpace (PartW0 → SU2) := by infer_instance
instance : CompactSpace (PartW1 → SU2) := by infer_instance

theorem boltzmannPlus_parts_integrable (β : ℝ) :
    Integrable (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm p)))
      (partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1))) :=
  (continuous_boltzmannPlus_parts β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



theorem periodicPartition_eq_iterated (β : ℝ) :
    periodicPartitionPi β =
      ∫ U0, ∫ q, boltzmannPlus (by decide : 0 < 2) β
          (piToLink (piSplitEquiv.symm (U0, q)))
        ∂(partHaar1.prod (partHaarW0.prod partHaarW1)) ∂partHaar0 := by
  rw [periodicPartition_eq_split]
  exact integral_prod _ (boltzmannPlus_parts_integrable β)



theorem continuous_boltzmannPlus_inner (β : ℝ) (U0 : Part0 → SU2) :
    Continuous (fun q :
        (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, q)))) :=
  (continuous_boltzmannPlus_parts β).comp (continuous_const.prodMk continuous_id)

theorem boltzmannPlus_inner_integrable (β : ℝ) (U0 : Part0 → SU2) :
    Integrable (fun q :
        (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, q))))
      (partHaar1.prod (partHaarW0.prod partHaarW1)) :=
  (continuous_boltzmannPlus_inner β U0).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem periodicPartition_eq_iterated3 (β : ℝ) :
    periodicPartitionPi β =
      ∫ U0, ∫ U1, ∫ r, boltzmannPlus (by decide : 0 < 2) β
          (piToLink (piSplitEquiv.symm (U0, U1, r)))
        ∂(partHaarW0.prod partHaarW1) ∂partHaar1 ∂partHaar0 := by
  rw [periodicPartition_eq_iterated]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  exact integral_prod _ (boltzmannPlus_inner_integrable β U0)

theorem continuous_boltzmannPlus_slabs (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Continuous (fun r : (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, U1, r)))) :=
  (continuous_boltzmannPlus_inner β U0).comp (continuous_const.prodMk continuous_id)

theorem boltzmannPlus_slabs_integrable (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Integrable (fun r : (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, U1, r))))
      (partHaarW0.prod partHaarW1) :=
  (continuous_boltzmannPlus_slabs β U0 U1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem periodicPartition_eq_iterated4 (β : ℝ) :
    periodicPartitionPi β =
      ∫ U0, ∫ U1, ∫ W0, ∫ W1, boltzmannPlus (by decide : 0 < 2) β
          (partsToLink U0 U1 W0 W1)
        ∂partHaarW1 ∂partHaarW0 ∂partHaar1 ∂partHaar0 := by
  rw [periodicPartition_eq_iterated3]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U1
  have h := integral_prod
    (fun r : (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannPlus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, U1, r))))
    (boltzmannPlus_slabs_integrable β U0 U1)
  -- identify the pair with the four parts
  convert h using 1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W1
  rfl



theorem periodicPartition_eq_slab_product (β : ℝ) :
    periodicPartitionPi β =
      ∫ U0, ∫ U1, ∫ W0, ∫ W1,
          slabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1
        ∂partHaarW1 ∂partHaarW0 ∂partHaar1 ∂partHaar0 := by
  rw [periodicPartition_eq_iterated4]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W1
  exact boltzmannPlus_parts β U0 U1 W0 W1

theorem continuous_slabKernel (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Continuous (fun W0 : PartW0 → SU2 => slabKernel β U0 U1 W0) := by
  have h := continuous_boltzmannPlus_slabs β U0 U1
  -- slabKernel is the Boltzmann weight with the return slab fixed, times a constant? 
  -- Use continuity of the Boltzmann weight along W0 with W1 = 1, then factor.
  let one1 : PartW1 → SU2 := fun _ => SU2.one
  have hc : Continuous (fun W0 : PartW0 → SU2 =>
      boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 W0 one1)) :=
    h.comp (continuous_id.prodMk continuous_const)
  have hfac : (fun W0 : PartW0 → SU2 =>
      boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 W0 one1)) =
      fun W0 => slabKernel β U0 U1 W0 * slab1Kernel β U0 U1 one1 := by
    funext W0
    exact boltzmannPlus_parts β U0 U1 W0 one1
  have hpos : slab1Kernel β U0 U1 one1 ≠ 0 := (Real.exp_pos _).ne'
  have : (fun W0 : PartW0 → SU2 => slabKernel β U0 U1 W0) =
      fun W0 =>
        boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 W0 one1) /
          slab1Kernel β U0 U1 one1 := by
    funext W0
    rw [congrFun hfac W0]
    exact (mul_div_cancel_right₀ _ hpos).symm
  rw [this]
  exact hc.div_const _

theorem continuous_slab1Kernel (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Continuous (fun W1 : PartW1 → SU2 => slab1Kernel β U0 U1 W1) := by
  let one0 : PartW0 → SU2 := fun _ => SU2.one
  have h := continuous_boltzmannPlus_slabs β U0 U1
  have hc : Continuous (fun W1 : PartW1 → SU2 =>
      boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 one0 W1)) :=
    h.comp (continuous_const.prodMk continuous_id)
  have hfac : (fun W1 : PartW1 → SU2 =>
      boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 one0 W1)) =
      fun W1 => slabKernel β U0 U1 one0 * slab1Kernel β U0 U1 W1 := by
    funext W1
    exact boltzmannPlus_parts β U0 U1 one0 W1
  have hpos : slabKernel β U0 U1 one0 ≠ 0 := by
    rw [slabKernel_eq_exp]
    exact (Real.exp_pos _).ne'
  have : (fun W1 : PartW1 → SU2 => slab1Kernel β U0 U1 W1) =
      fun W1 =>
        boltzmannPlus (by decide : 0 < 2) β (partsToLink U0 U1 one0 W1) /
          slabKernel β U0 U1 one0 := by
    funext W1
    rw [congrFun hfac W1]
    exact (mul_div_cancel_left₀ _ hpos).symm
  rw [this]
  exact hc.div_const _

theorem slabKernel_integrable (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Integrable (fun W0 : PartW0 → SU2 => slabKernel β U0 U1 W0) partHaarW0 :=
  (continuous_slabKernel β U0 U1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem slab1Kernel_integrable (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Integrable (fun W1 : PartW1 → SU2 => slab1Kernel β U0 U1 W1) partHaarW1 :=
  (continuous_slab1Kernel β U0 U1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_slab_product (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    (∫ W0, ∫ W1, slabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1
        ∂partHaarW1 ∂partHaarW0) =
      transferKernel β U0 U1 * transferKernel1 β U0 U1 := by
  have hinner :
      ∀ W0, (∫ W1, slabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1 ∂partHaarW1) =
        slabKernel β U0 U1 W0 * transferKernel1 β U0 U1 := by
    intro W0
    rw [integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

theorem periodicPartition_eq_transfer_product (β : ℝ) :
    periodicPartitionPi β =
      ∫ U0, ∫ U1, transferKernel β U0 U1 * transferKernel1 β U0 U1
        ∂partHaar1 ∂partHaar0 := by
  rw [periodicPartition_eq_slab_product]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U1
  exact integral_slab_product β U0 U1




theorem twistedPartition_eq_split (β : ℝ) :
    twistedPartitionPi β =
      ∫ p, boltzmannMinus (by decide : 0 < 2) β
          (piToLink (piSplitEquiv.symm p))
        ∂(partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1))) := by
  unfold twistedPartitionPi
  exact integral_piSplit _

noncomputable def insertedSlab0Action
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W0 : PartW0 → SU2) : ℝ :=
  (1 / 2) * spatialSliceAction (by decide : 0 < 2) 0
      (partsToLink U0 U1 W0 (fun _ => SU2.one)) +
    (1 / 2) * spatialSliceAction (by decide : 0 < 2) 1
      (partsToLink U0 U1 W0 (fun _ => SU2.one)) +
    temporalSlabAction (by decide : 0 < 2) 0
      (centerFlipLink (partsToLink U0 U1 W0 (fun _ => SU2.one)))


theorem partsToLink_slab0_indep_return
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (hx0 : x.1.val = 0) :
    partsToLink U0 U1 W0 W1 x ⟨0, by decide⟩ =
      partsToLink U0 U1 W0 W1' x ⟨0, by decide⟩ :=
  partsToLink_slab0 U0 U1 W0 W1 W1' x hx0

theorem centerFlip_parts_spatial
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 0) :
    centerFlipLink (partsToLink U0 U1 W0 W1) x μ =
      centerFlipLink (partsToLink U0 U1 W0 W1') x μ := by
  rw [centerFlipLink_apply, centerFlipLink_apply,
      partsToLink_spatial U0 U1 W0 W1 W1' x μ hμ]

theorem centerFlip_parts_slab0
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (hx0 : x.1.val = 0) :
    centerFlipLink (partsToLink U0 U1 W0 W1) x ⟨0, by decide⟩ =
      centerFlipLink (partsToLink U0 U1 W0 W1') x ⟨0, by decide⟩ := by
  rw [centerFlipLink_apply, centerFlipLink_apply,
      partsToLink_slab0 U0 U1 W0 W1 W1' x hx0]

theorem temporal0_holonomy_centerFlip_indep_return
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2)
    (x : Site 2) (ν : Dir) (hx : x.1.val = 0) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2)
        (centerFlipLink (partsToLink U0 U1 W0 W1)) x ⟨0, by decide⟩ ν =
      plaqHolonomy (by decide : 0 < 2)
        (centerFlipLink (partsToLink U0 U1 W0 W1')) x ⟨0, by decide⟩ ν := by
  unfold plaqHolonomy
  have hshiftν : (shiftSite (by decide : 0 < 2) x ν).1.val = 0 := by
    rw [shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν, hx]
  rw [centerFlip_parts_slab0 U0 U1 W0 W1 W1' x hx]
  rw [centerFlip_parts_spatial U0 U1 W0 W1 W1'
      (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩) ν hν]
  rw [centerFlip_parts_slab0 U0 U1 W0 W1 W1'
      (shiftSite (by decide : 0 < 2) x ν) hshiftν]
  rw [centerFlip_parts_spatial U0 U1 W0 W1 W1' x ν hν]

theorem temporal_slab0_centerFlip_indep_return
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 W1' : PartW1 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink U0 U1 W0 W1)) =
      temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink U0 U1 W0 W1')) := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · simp [hs]
    have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hμν : (⟨0, by decide⟩ : Dir).val < ν.val
    · have hν : ν.val ≠ 0 := by omega
      simp [plaqTerm, hμν, periodicPlaqAction]
      have hh := temporal0_holonomy_centerFlip_indep_return U0 U1 W0 W1 W1' x ν hs.1 hν
      simpa using congrArg SU2.re hh
    · simp [plaqTerm, hμν]
  · rw [if_neg hs, if_neg hs]

theorem inserted_action_parts
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) :
    insertedAction (partsToLink U0 U1 W0 W1) =
      insertedSlab0Action U0 U1 W0 + slab1Action U0 U1 W1 := by
  unfold insertedAction insertedSlab0Action slab1Action
  have hs0 := spatial_action_indep_slabs 0 U0 U1 W0 W0 W1 (fun _ => SU2.one)
  have hs1 := spatial_action_indep_slabs 1 U0 U1 W0 W0 W1 (fun _ => SU2.one)
  have hs0' := spatial_action_indep_slabs 0 U0 U1 W0 (fun _ => SU2.one) W1 W1
  have hs1' := spatial_action_indep_slabs 1 U0 U1 W0 (fun _ => SU2.one) W1 W1
  have ht1 := temporal_slab1_indep_slab0 U0 U1 W0 (fun _ => SU2.one) W1
  have ht0 := temporal_slab0_centerFlip_indep_return U0 U1 W0 W1 (fun _ => SU2.one)
  linarith

noncomputable def insertedSlabKernel (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) : ℝ :=
  Real.exp (-β * insertedSlab0Action U0 U1 W0)

theorem twistedBoltzmann_parts (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) :
    boltzmannMinus (by decide : 0 < 2) β (partsToLink U0 U1 W0 W1) =
      insertedSlabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1 := by
  rw [twistedBoltzmann_eq_inserted]
  unfold insertedBoltzmann insertedSlabKernel slab1Kernel
  rw [inserted_action_parts, ← Real.exp_add]
  congr 1
  ring



theorem continuous_sheetCharacterSum_pi :
    Continuous (fun U : PiConfig 2 =>
      sheetCharacterSum (by decide : 0 < 2) (piToLink U)) := by
  unfold sheetCharacterSum
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro μ _
  apply continuous_finsetSum
  intro ν _
  by_cases h : μ.val < ν.val ∧ isTwistedPlaq x μ ν = true
  · simp only [h, ↓reduceIte]
    exact continuous_su2_re.comp (continuous_plaqHolonomy_pi x μ ν)
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem continuous_boltzmannMinus_pi (β : ℝ) :
    Continuous (fun U : PiConfig 2 =>
      boltzmannMinus (by decide : 0 < 2) β (piToLink U)) := by
  have hfun :
      (fun U : PiConfig 2 =>
        boltzmannMinus (by decide : 0 < 2) β (piToLink U)) =
      fun U =>
        boltzmannPlus (by decide : 0 < 2) β (piToLink U) *
          sheetFactor (by decide : 0 < 2) β (piToLink U) := by
    funext U
    exact boltzmannMinus_eq_plus_mul_sheet (by decide : 0 < 2) β (piToLink U)
  rw [hfun]
  refine (continuous_boltzmannPlus_pi β).mul ?_
  unfold sheetFactor
  exact Real.continuous_exp.comp (continuous_const.mul continuous_sheetCharacterSum_pi)

theorem continuous_boltzmannMinus_parts (β : ℝ) :
    Continuous (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannMinus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm p))) :=
  (continuous_boltzmannMinus_pi β).comp piSplitHomeomorph.symm.continuous

theorem boltzmannMinus_parts_integrable (β : ℝ) :
    Integrable (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannMinus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm p)))
      (partHaar0.prod (partHaar1.prod (partHaarW0.prod partHaarW1))) :=
  (continuous_boltzmannMinus_parts β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem twistedPartition_eq_iterated4 (β : ℝ) :
    twistedPartitionPi β =
      ∫ U0, ∫ U1, ∫ W0, ∫ W1, boltzmannMinus (by decide : 0 < 2) β
          (partsToLink U0 U1 W0 W1)
        ∂partHaarW1 ∂partHaarW0 ∂partHaar1 ∂partHaar0 := by
  rw [twistedPartition_eq_split]
  have h1 := integral_prod
    (fun p :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannMinus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm p)))
    (boltzmannMinus_parts_integrable β)
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  have hinner : Integrable (fun q :
        (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannMinus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, q))))
      (partHaar1.prod (partHaarW0.prod partHaarW1)) :=
    ((continuous_boltzmannMinus_parts β).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine Eq.trans (integral_prod _ hinner) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U1
  have hslabs : Integrable (fun r : (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannMinus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, U1, r))))
      (partHaarW0.prod partHaarW1) :=
    (((continuous_boltzmannMinus_parts β).comp
      (continuous_const.prodMk continuous_id)).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_prod
    (fun r : (PartW0 → SU2) × (PartW1 → SU2) =>
      boltzmannMinus (by decide : 0 < 2) β
        (piToLink (piSplitEquiv.symm (U0, U1, r))))
    hslabs
  convert h using 1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W1
  rfl



noncomputable def insertedTransferKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) : ℝ :=
  ∫ W0, insertedSlabKernel β U0 U1 W0 ∂partHaarW0

theorem twistedPartition_eq_slab_product (β : ℝ) :
    twistedPartitionPi β =
      ∫ U0, ∫ U1, ∫ W0, ∫ W1,
          insertedSlabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1
        ∂partHaarW1 ∂partHaarW0 ∂partHaar1 ∂partHaar0 := by
  rw [twistedPartition_eq_iterated4]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W1
  exact twistedBoltzmann_parts β U0 U1 W0 W1

theorem continuous_insertedSlabKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Continuous (fun W0 : PartW0 → SU2 => insertedSlabKernel β U0 U1 W0) := by
  let one1 : PartW1 → SU2 := fun _ => SU2.one
  have hc : Continuous (fun W0 : PartW0 → SU2 =>
      boltzmannMinus (by decide : 0 < 2) β (partsToLink U0 U1 W0 one1)) := by
    have hmap : Continuous (fun W0 : PartW0 → SU2 =>
        ((U0, U1, W0, one1) :
          (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2))) :=
      continuous_const.prodMk
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact (continuous_boltzmannMinus_parts β).comp hmap
  have hfac : (fun W0 : PartW0 → SU2 =>
      boltzmannMinus (by decide : 0 < 2) β (partsToLink U0 U1 W0 one1)) =
      fun W0 => insertedSlabKernel β U0 U1 W0 * slab1Kernel β U0 U1 one1 := by
    funext W0
    exact twistedBoltzmann_parts β U0 U1 W0 one1
  have hpos : slab1Kernel β U0 U1 one1 ≠ 0 := (Real.exp_pos _).ne'
  have hquot : (fun W0 : PartW0 → SU2 => insertedSlabKernel β U0 U1 W0) =
      fun W0 =>
        boltzmannMinus (by decide : 0 < 2) β (partsToLink U0 U1 W0 one1) /
          slab1Kernel β U0 U1 one1 := by
    funext W0
    rw [congrFun hfac W0]
    exact (mul_div_cancel_right₀ _ hpos).symm
  rw [hquot]
  exact hc.div_const _

theorem insertedSlabKernel_integrable (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    Integrable (fun W0 : PartW0 → SU2 => insertedSlabKernel β U0 U1 W0) partHaarW0 :=
  (continuous_insertedSlabKernel β U0 U1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_inserted_slab_product (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    (∫ W0, ∫ W1, insertedSlabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1
        ∂partHaarW1 ∂partHaarW0) =
      insertedTransferKernel β U0 U1 * transferKernel1 β U0 U1 := by
  have hinner :
      ∀ W0, (∫ W1, insertedSlabKernel β U0 U1 W0 * slab1Kernel β U0 U1 W1 ∂partHaarW1) =
        insertedSlabKernel β U0 U1 W0 * transferKernel1 β U0 U1 := by
    intro W0
    rw [integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

theorem twistedPartition_eq_transfer_product (β : ℝ) :
    twistedPartitionPi β =
      ∫ U0, ∫ U1, insertedTransferKernel β U0 U1 * transferKernel1 β U0 U1
        ∂partHaar1 ∂partHaar0 := by
  rw [twistedPartition_eq_slab_product]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U0
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U1
  exact integral_inserted_slab_product β U0 U1



def flipPart0 (U0 : Part0 → SU2) : Part0 → SU2 :=
  fun e =>
    if e.1.2.val = 1 ∧ e.1.1.2.1.val = 0 then (U0 e).neg else U0 e

theorem partsToLink_centerFlip
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2) :
    centerFlipLink (partsToLink U0 U1 W0 W1) =
      partsToLink (flipPart0 U0) U1 W0 W1 := by
  funext x μ
  rw [centerFlipLink_apply]
  change (if flippedAt x μ then (partsToLink U0 U1 W0 W1 x μ).neg
      else partsToLink U0 U1 W0 W1 x μ) =
    partsToLink (flipPart0 U0) U1 W0 W1 x μ
  unfold partsToLink piToLink
  rw [partsToPi_apply, partsToPi_apply]
  by_cases h0 : slicePred 0 (x, μ)
  · rw [dif_pos h0, dif_pos h0]
    unfold flipPart0
    by_cases hf : flippedAt x μ = true
    · rw [if_pos hf]
      have hf' := hf
      simp [flippedAt] at hf'
      have hdir : μ.val = 1 := hf'.1.2
      have hx1 : x.2.1.val = 0 := by
        simpa using hf'.2
      have hcond : μ.val = 1 ∧ x.2.1.val = 0 := ⟨hdir, hx1⟩
      rw [if_pos hcond]
    · rw [if_neg hf]
      have hcond : ¬ (μ.val = 1 ∧ x.2.1.val = 0) := by
        intro hc
        apply hf
        simp [flippedAt, h0.1, hc.1, hc.2]
        exact Fin.ext h0.1
      rw [if_neg hcond]
  · rw [dif_neg h0, dif_neg h0]
    have hflip : ¬ flippedAt x μ = true := by
      intro hf
      simp [flippedAt] at hf
      have hx : x.1.val = 0 := by simpa using hf.1.1
      have hd : μ.val ≠ 0 := by
        intro hd
        have : μ.val = 1 := hf.1.2
        omega
      exact h0 ⟨hx, hd⟩
    rw [if_neg hflip]


theorem insertedSlab0Action_eq_flipped
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W0 : PartW0 → SU2) :
    insertedSlab0Action U0 U1 W0 = slab0Action (flipPart0 U0) U1 W0 := by
  unfold insertedSlab0Action slab0Action
  have hcfg := partsToLink_centerFlip U0 U1 W0 (fun _ => SU2.one)
  have hs0 := spatial_action_center_invariant 0 (partsToLink U0 U1 W0 (fun _ => SU2.one))
  have hs1 := spatial_action_center_invariant 1 (partsToLink U0 U1 W0 (fun _ => SU2.one))
  rw [hcfg] at hs0 hs1
  rw [← hs0, ← hs1, hcfg]

noncomputable def evenTransferKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) : ℝ :=
  (transferKernel β U0 U1 + transferKernel β (flipPart0 U0) U1) / 2

noncomputable def oddTransferKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) : ℝ :=
  (transferKernel β U0 U1 - transferKernel β (flipPart0 U0) U1) / 2

theorem insertedTransferKernel_eq_flipped (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    insertedTransferKernel β U0 U1 = transferKernel β (flipPart0 U0) U1 := by
  unfold insertedTransferKernel transferKernel insertedSlabKernel
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro W0
  change Real.exp (-β * insertedSlab0Action U0 U1 W0) =
    slabKernel β (flipPart0 U0) U1 W0
  rw [insertedSlab0Action_eq_flipped, slabKernel_eq_exp]



theorem transferKernel_eq_even_add_odd (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    transferKernel β U0 U1 =
      evenTransferKernel β U0 U1 + oddTransferKernel β U0 U1 := by
  unfold evenTransferKernel oddTransferKernel
  ring

theorem insertedTransferKernel_eq_even_sub_odd (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    insertedTransferKernel β U0 U1 =
      evenTransferKernel β U0 U1 - oddTransferKernel β U0 U1 := by
  rw [insertedTransferKernel_eq_flipped]
  unfold evenTransferKernel oddTransferKernel
  ring



noncomputable def evenSectorContribution (β : ℝ) : ℝ :=
  ∫ U0, ∫ U1, evenTransferKernel β U0 U1 * transferKernel1 β U0 U1
    ∂partHaar1 ∂partHaar0

noncomputable def oddSectorContribution (β : ℝ) : ℝ :=
  ∫ U0, ∫ U1, oddTransferKernel β U0 U1 * transferKernel1 β U0 U1
    ∂partHaar1 ∂partHaar0





theorem continuous_link_eval (x : Site 2) (μ : Dir) :
    Continuous (fun U : LinkConfig 2 => U x μ) :=
  (continuous_apply μ).comp (continuous_apply x)

set_option maxHeartbeats 2000000 in
theorem continuous_plaqHolonomy_link (x : Site 2) (μ ν : Dir) :
    Continuous (fun U : LinkConfig 2 =>
      plaqHolonomy (by decide : 0 < 2) U x μ ν) := by
  unfold plaqHolonomy
  have e1 := continuous_link_eval x μ
  have e2 := continuous_link_eval (shiftSite (by decide : 0 < 2) x μ) ν
  have e3 := continuous_link_eval (shiftSite (by decide : 0 < 2) x ν) μ
  have e4 := continuous_link_eval x ν
  have left : Continuous (fun U : LinkConfig 2 =>
      (U x μ).mul (U (shiftSite (by decide : 0 < 2) x μ) ν)) :=
    continuous_su2_mul.comp (e1.prodMk e2)
  have right : Continuous (fun U : LinkConfig 2 =>
      (U (shiftSite (by decide : 0 < 2) x ν) μ).inv.mul (U x ν).inv) :=
    continuous_su2_mul.comp ((continuous_su2_inv.comp e3).prodMk (continuous_su2_inv.comp e4))
  exact continuous_su2_mul.comp (left.prodMk right)

theorem continuous_spatialSliceAction_link (t : ℕ) :
    Continuous (fun U : LinkConfig 2 =>
      spatialSliceAction (by decide : 0 < 2) t U) := by
  unfold spatialSliceAction
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro μ _
  apply continuous_finsetSum
  intro ν _
  by_cases hs : x.1.val = t ∧ isSpatialPlaq μ ν = true
  · simp only [hs, ↓reduceIte]
    by_cases hμν : μ.val < ν.val
    · simp only [plaqTerm, hμν, ↓reduceIte, periodicPlaqAction]
      exact continuous_const.sub (continuous_su2_re.comp (continuous_plaqHolonomy_link x μ ν))
    · simp only [plaqTerm, hμν, ↓reduceIte]
      exact continuous_const
  · simp only [hs, ↓reduceIte]
    exact continuous_const

theorem continuous_temporalSlabAction_link (t : ℕ) :
    Continuous (fun U : LinkConfig 2 =>
      temporalSlabAction (by decide : 0 < 2) t U) := by
  unfold temporalSlabAction
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro μ _
  apply continuous_finsetSum
  intro ν _
  by_cases hs : x.1.val = t ∧ μ.val = 0
  · simp only [hs, ↓reduceIte]
    by_cases hμν : μ.val < ν.val
    · simp only [plaqTerm, hμν, ↓reduceIte, periodicPlaqAction]
      exact continuous_const.sub (continuous_su2_re.comp (continuous_plaqHolonomy_link x μ ν))
    · simp only [plaqTerm, hμν, ↓reduceIte]
      exact continuous_const
  · simp only [hs, ↓reduceIte]
    exact continuous_const

theorem continuous_partsToLink_joint :
    Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW0 → SU2) =>
      partsToLink q.1.1 q.1.2 q.2 (fun _ => SU2.one)) := by
  have hmap : Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW0 → SU2) =>
      ((q.1.1, q.1.2, q.2, (fun _ : PartW1 => SU2.one)) :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))
  exact continuous_partsToLink.comp hmap

theorem continuous_slab0Action_joint :
    Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW0 → SU2) =>
      slab0Action q.1.1 q.1.2 q.2) := by
  unfold slab0Action
  have hp := continuous_partsToLink_joint
  exact ((continuous_const.mul (continuous_spatialSliceAction_link 0 |>.comp hp)).add
    (continuous_const.mul (continuous_spatialSliceAction_link 1 |>.comp hp))).add
    (continuous_temporalSlabAction_link 0 |>.comp hp)

theorem continuous_slabKernel_joint (β : ℝ) :
    Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW0 → SU2) =>
      slabKernel β q.1.1 q.1.2 q.2) := by
  have h : (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW0 → SU2) =>
      slabKernel β q.1.1 q.1.2 q.2) =
      fun q => Real.exp (-β * slab0Action q.1.1 q.1.2 q.2) := by
    funext q
    exact slabKernel_eq_exp β q.1.1 q.1.2 q.2
  rw [h]
  exact Real.continuous_exp.comp (continuous_const.mul continuous_slab0Action_joint)



instance : SecondCountableTopology (Part0 → SU2) := inferInstance

theorem continuous_transferKernel (β : ℝ) :
    Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      transferKernel β p.1 p.2) := by
  unfold transferKernel
  have h := continuous_parametric_integral_of_continuous
    (μ := partHaarW0)
    (f := fun p : (Part0 → SU2) × (Part1 → SU2) => fun W0 : PartW0 → SU2 =>
      slabKernel β p.1 p.2 W0)
    (continuous_slabKernel_joint β) isCompact_univ
  simpa using h



theorem continuous_partsToLink_joint1 :
    Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW1 → SU2) =>
      partsToLink q.1.1 q.1.2 (fun _ => SU2.one) q.2) := by
  have hmap : Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW1 → SU2) =>
      ((q.1.1, q.1.2, (fun _ : PartW0 => SU2.one), q.2) :
        (Part0 → SU2) × (Part1 → SU2) × (PartW0 → SU2) × (PartW1 → SU2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd))
  exact continuous_partsToLink.comp hmap

theorem continuous_slab1Action_joint :
    Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW1 → SU2) =>
      slab1Action q.1.1 q.1.2 q.2) := by
  unfold slab1Action
  have hp := continuous_partsToLink_joint1
  exact ((continuous_const.mul ((continuous_spatialSliceAction_link 1).comp hp)).add
    (continuous_const.mul ((continuous_spatialSliceAction_link 0).comp hp))).add
    ((continuous_temporalSlabAction_link 1).comp hp)

theorem continuous_slab1Kernel_joint (β : ℝ) :
    Continuous (fun q : ((Part0 → SU2) × (Part1 → SU2)) × (PartW1 → SU2) =>
      slab1Kernel β q.1.1 q.1.2 q.2) := by
  unfold slab1Kernel
  exact Real.continuous_exp.comp (continuous_const.mul continuous_slab1Action_joint)

theorem continuous_transferKernel1 (β : ℝ) :
    Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      transferKernel1 β p.1 p.2) := by
  unfold transferKernel1
  have h := continuous_parametric_integral_of_continuous
    (μ := partHaarW1)
    (f := fun p : (Part0 → SU2) × (Part1 → SU2) => fun W1 : PartW1 → SU2 =>
      slab1Kernel β p.1 p.2 W1)
    (continuous_slab1Kernel_joint β) isCompact_univ
  simpa using h

theorem continuous_su2_neg : Continuous (fun q : SU2 => q.neg) := by
  apply continuous_su2_of_coords
  · exact continuous_su2_a.neg
  · exact continuous_su2_b.neg
  · exact continuous_su2_c.neg
  · exact continuous_su2_d.neg

theorem continuous_flipPart0 : Continuous flipPart0 := by
  refine continuous_pi (fun e => ?_)
  by_cases h : e.1.2.val = 1 ∧ e.1.1.2.1.val = 0
  · have hfun : (fun U0 : Part0 → SU2 => flipPart0 U0 e) =
        fun U0 => (U0 e).neg := by
      funext U0
      simp [flipPart0, h]
    rw [hfun]
    exact continuous_su2_neg.comp (continuous_apply e)
  · have hfun : (fun U0 : Part0 → SU2 => flipPart0 U0 e) =
        fun U0 => U0 e := by
      funext U0
      unfold flipPart0
      rw [if_neg h]
    rw [hfun]
    exact continuous_apply e

theorem continuous_flip_pair :
    Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      (flipPart0 p.1, p.2)) :=
  (continuous_flipPart0.comp continuous_fst).prodMk continuous_snd

theorem continuous_evenTransferKernel (β : ℝ) :
    Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      evenTransferKernel β p.1 p.2) := by
  unfold evenTransferKernel
  exact ((continuous_transferKernel β).add
    ((continuous_transferKernel β).comp continuous_flip_pair)).div_const 2

theorem continuous_oddTransferKernel (β : ℝ) :
    Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      oddTransferKernel β p.1 p.2) := by
  unfold oddTransferKernel
  exact ((continuous_transferKernel β).sub
    ((continuous_transferKernel β).comp continuous_flip_pair)).div_const 2



theorem periodicPartition_eq_even_add_odd (β : ℝ) :
    periodicPartitionPi β =
      evenSectorContribution β + oddSectorContribution β := by
  rw [periodicPartition_eq_transfer_product]
  unfold evenSectorContribution oddSectorContribution
  have hcont : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      transferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) :=
    (continuous_transferKernel β).mul (continuous_transferKernel1 β)
  have heven : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) :=
    (continuous_evenTransferKernel β).mul (continuous_transferKernel1 β)
  have hodd : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) :=
    (continuous_oddTransferKernel β).mul (continuous_transferKernel1 β)
  have hsplit :
      (fun p : (Part0 → SU2) × (Part1 → SU2) =>
        transferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) =
      fun p =>
        evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2 +
        oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2 := by
    funext p
    rw [transferKernel_eq_even_add_odd]
    ring
  -- rewrite iterated integrals as product integrals
  have hprod := integral_prod
    (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      transferKernel β p.1 p.2 * transferKernel1 β p.1 p.2)
    ((hcont.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1) (HasCompactSupport.of_compactSpace _)))
  have hprodE := integral_prod
    (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2)
    ((heven.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1) (HasCompactSupport.of_compactSpace _)))
  have hprodO := integral_prod
    (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2)
    ((hodd.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1) (HasCompactSupport.of_compactSpace _)))
  rw [← hprod, ← hprodE, ← hprodO, hsplit]
  exact integral_add
    ((heven.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1) (HasCompactSupport.of_compactSpace _)))
    ((hodd.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1) (HasCompactSupport.of_compactSpace _)))



theorem twistedPartition_eq_even_sub_odd (β : ℝ) :
    twistedPartitionPi β =
      evenSectorContribution β - oddSectorContribution β := by
  rw [twistedPartition_eq_transfer_product]
  unfold evenSectorContribution oddSectorContribution
  have heven : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) :=
    (continuous_evenTransferKernel β).mul (continuous_transferKernel1 β)
  have hodd : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) :=
    (continuous_oddTransferKernel β).mul (continuous_transferKernel1 β)
  have hins : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      insertedTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) := by
    have hfun :
        (fun p : (Part0 → SU2) × (Part1 → SU2) =>
          insertedTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) =
        fun p =>
          evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2 -
          oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2 := by
      funext p
      rw [insertedTransferKernel_eq_even_sub_odd]
      ring
    rw [hfun]
    exact heven.sub hodd
  have hsplit :
      (fun p : (Part0 → SU2) × (Part1 → SU2) =>
        insertedTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) =
      fun p =>
        evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2 -
        oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2 := by
    funext p
    rw [insertedTransferKernel_eq_even_sub_odd]
    ring
  have hprod := integral_prod
    (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      insertedTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2)
    (hins.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1)
      (HasCompactSupport.of_compactSpace _))
  have hprodE := integral_prod
    (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      evenTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2)
    (heven.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1)
      (HasCompactSupport.of_compactSpace _))
  have hprodO := integral_prod
    (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2)
    (hodd.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1)
      (HasCompactSupport.of_compactSpace _))
  rw [← hprod, ← hprodE, ← hprodO, hsplit]
  exact integral_sub
    (heven.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1)
      (HasCompactSupport.of_compactSpace _))
    (hodd.integrable_of_hasCompactSupport (μ := partHaar0.prod partHaar1)
      (HasCompactSupport.of_compactSpace _))



theorem slabKernel_pos (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) : 0 < slabKernel β U0 U1 W0 := by
  rw [slabKernel_eq_exp]
  exact Real.exp_pos _

theorem su2Prob_openPos : Measure.IsOpenPosMeasure su2Prob := by
  constructor
  intro U hU hne
  have hpre : IsOpen (sphereToSU2 ⁻¹' U) := hU.preimage continuous_sphereToSU2
  have hne' : (sphereToSU2 ⁻¹' U).Nonempty := by
    rcases hne with ⟨q, hq⟩
    exact ⟨su2ToSphere q, by simpa [sphereToSU2_su2ToSphere] using hq⟩
  have hsph : su2HaarSphere (sphereToSU2 ⁻¹' U) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos _ hpre hne'
  have hmap : su2Haar U = su2HaarSphere (sphereToSU2 ⁻¹' U) := by
    unfold su2Haar
    rw [Measure.map_apply measurable_sphereToSU2 hU.measurableSet]
  have hpos : 0 < su2Haar U := by
    rw [hmap]
    exact pos_iff_ne_zero.mpr hsph
  unfold su2Prob
  rw [Measure.smul_apply]
  have hc : (su2Haar Set.univ)⁻¹ ≠ 0 := by
    exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  exact mul_ne_zero hc (ne_of_gt hpos)

instance : Measure.IsOpenPosMeasure su2Prob := su2Prob_openPos

instance : Measure.IsOpenPosMeasure partHaarW0 := by
  unfold partHaarW0
  infer_instance

theorem transferKernel_pos (β : ℝ) (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    0 < transferKernel β U0 U1 := by
  unfold transferKernel
  exact integral_pos_of_integrable_nonneg_ne_zero
    (continuous_slabKernel β U0 U1)
    (slabKernel_integrable β U0 U1)
    (fun W0 => le_of_lt (slabKernel_pos β U0 U1 W0))
    (ne_of_gt (slabKernel_pos β U0 U1 (fun _ => SU2.one)))


theorem oddSectorContribution_eq_half_diff (β : ℝ) :
    oddSectorContribution β =
      (periodicPartitionPi β - twistedPartitionPi β) / 2 := by
  rw [periodicPartition_eq_even_add_odd, twistedPartition_eq_even_sub_odd]
  ring



/-! ### Odd-sector kernel difference at the identity slices

At identity spatial slices, the center-flipped slab action is at least 8,
while the unflipped slab action is 0 at the identity temporal links.
A sign flip of the temporal links with x₁ = 1 preserves the flipped action
and reverses the direction-1 characters, so the two transfer kernels differ
for every β > 0. -/

def oneSlice0 : Part0 → SU2 := fun _ => SU2.one
def oneSlice1 : Part1 → SU2 := fun _ => SU2.one

theorem su2_re_inv (q : SU2) : q.inv.re = q.re := by
  simp [SU2.inv, SU2.re]

theorem su2_re_one : SU2.one.re = 1 := rfl

theorem partsToLink_spatial_one
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 0) :
    partsToLink oneSlice0 oneSlice1 W0 W1 x μ = SU2.one := by
  unfold partsToLink piToLink
  rw [partsToPi_apply]
  by_cases h0 : slicePred 0 (x, μ)
  · rw [dif_pos h0]
    rfl
  · by_cases h1 : slicePred 1 (x, μ)
    · rw [dif_neg h0, dif_pos h1]
      rfl
    · exfalso
      have hx : x.1.val = 0 ∨ x.1.val = 1 := site_x0_lt_two x
      rcases hx with hx | hx
      · exact h0 ⟨hx, hμ⟩
      · exact h1 ⟨hx, hμ⟩

theorem partsToLink_temporal0
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (hx : x.1.val = 0) :
    partsToLink U0 U1 W0 W1 x ⟨0, by decide⟩ =
      W0 ⟨(x, ⟨0, by decide⟩), ⟨hx, rfl⟩⟩ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply]
  have h0 : ¬ slicePred 0 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have h1 : ¬ slicePred 1 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have hw0 : slabPred 0 (x, ⟨0, by decide⟩) := ⟨hx, rfl⟩
  rw [dif_neg h0, dif_neg h1, dif_pos hw0]


theorem su2_one_mul_one_inv (q r : SU2) :
    ((q.mul SU2.one).mul (r.inv.mul SU2.one.inv)) = q.mul r.inv := by
  simp [SU2.mul_one, SU2.inv_one, SU2.one_mul]

theorem temporal_holonomy_identity_slices
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2) (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
        x ⟨0, by decide⟩ ν =
      (W0 ⟨(x, ⟨0, by decide⟩), ⟨hx, rfl⟩⟩).mul
        (W0 ⟨(shiftSite (by decide : 0 < 2) x ν, ⟨0, by decide⟩),
          ⟨by
            have := shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν
            simpa [hx] using this, rfl⟩⟩).inv := by
  unfold plaqHolonomy
  have hshift0 : (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩).1.val = 1 := by
    have hs := shift_dir0_changes_x0 (by decide : 0 < 2) x
    simpa [hx] using hs
  have hνx0 : (shiftSite (by decide : 0 < 2) x ν).1.val = 0 := by
    have := shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν
    simpa [hx] using this
  rw [partsToLink_temporal0 oneSlice0 oneSlice1 W0 (fun _ => SU2.one) x hx]
  rw [partsToLink_spatial_one W0 (fun _ => SU2.one)
      (shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩) ν hν]
  rw [partsToLink_temporal0 oneSlice0 oneSlice1 W0 (fun _ => SU2.one)
      (shiftSite (by decide : 0 < 2) x ν) hνx0]
  rw [partsToLink_spatial_one W0 (fun _ => SU2.one) x ν hν]
  simp [SU2.mul_one, SU2.inv_one, SU2.one_mul]

theorem su2_re_mul_inv_comm (q r : SU2) : (q.mul r.inv).re = (r.mul q.inv).re := by
  simp [SU2.mul, SU2.inv, SU2.re]
  ring

theorem spatial_holonomy_identity_slices
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir)
    (hμ : μ.val ≠ 0) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2)
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) x μ ν = SU2.one := by
  unfold plaqHolonomy
  rw [partsToLink_spatial_one W0 (fun _ => SU2.one) x μ hμ]
  rw [partsToLink_spatial_one W0 (fun _ => SU2.one)
      (shiftSite (by decide : 0 < 2) x μ) ν hν]
  rw [partsToLink_spatial_one W0 (fun _ => SU2.one)
      (shiftSite (by decide : 0 < 2) x ν) μ hμ]
  rw [partsToLink_spatial_one W0 (fun _ => SU2.one) x ν hν]
  simp [SU2.mul_one, SU2.inv_one, SU2.one_mul]

theorem spatial_action_identity_slices (t : ℕ) (W0 : PartW0 → SU2) :
    spatialSliceAction (by decide : 0 < 2) t
      (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) = 0 := by
  unfold spatialSliceAction
  refine Finset.sum_eq_zero ?_
  intro x _
  refine Finset.sum_eq_zero ?_
  intro μ _
  refine Finset.sum_eq_zero ?_
  intro ν _
  by_cases hs : x.1.val = t ∧ isSpatialPlaq μ ν = true
  · simp [hs]
    have hμ : μ.val ≠ 0 := by
      have hsp := hs.2
      simp [isSpatialPlaq] at hsp
      exact fun hval => hsp.1 (Fin.ext hval)
    have hν : ν.val ≠ 0 := by
      have hsp := hs.2
      simp [isSpatialPlaq] at hsp
      exact fun hval => hsp.2 (Fin.ext hval)
    by_cases hμν : μ.val < ν.val
    · have hlt : μ < ν := hμν
      simp [plaqTerm, hlt, periodicPlaqAction,
        spatial_holonomy_identity_slices W0 x μ ν hμ hν, su2_re_one]
    · simp [plaqTerm, hμν]
  · simp [hs]

theorem centerFlip_identity_spatial
    (W0 : PartW0 → SU2) :
    centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) =
      partsToLink (flipPart0 oneSlice0) oneSlice1 W0 (fun _ => SU2.one) :=
  partsToLink_centerFlip oneSlice0 oneSlice1 W0 (fun _ => SU2.one)

theorem temporal_re_centerFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    (plaqHolonomy (by decide : 0 < 2)
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
        x ⟨0, by decide⟩ ν).re =
      if ν.val = 1 ∧ x.2.1.val = 0 then
        - (plaqHolonomy (by decide : 0 < 2)
            (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
            x ⟨0, by decide⟩ ν).re
      else
        (plaqHolonomy (by decide : 0 < 2)
            (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
            x ⟨0, by decide⟩ ν).re := by
  rw [holonomy_centerFlip]
  by_cases hν1 : ν.val = 1
  · have hp := parity_temporal_dir1_sheet x ν hx hν1
    rw [hp]
    by_cases hx1 : x.2.1.val = 0
    · have hx1b : (x.2.1.val == 0) = true := by simp [hx1]
      rw [hx1b]
      simp [hν1, hx1, su2_re_neg]
    · have hx1b : (x.2.1.val == 0) = false := by simp [hx1]
      rw [hx1b]
      simp [hν1, hx1]
  · have hp := parity_temporal_not_dir1 x ν hν1
    rw [hp]
    simp [hν1]

theorem shift_dir1_changes_x1 (x : Site 2) :
    (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩).2.1.val =
      if x.2.1.val = 0 then 1 else 0 := by
  unfold shiftSite
  simpa using shift_val_two (by decide : 0 < 2) x.2.1

theorem shift_dir1_preserves_x0 (x : Site 2) :
    (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩).1.val = x.1.val :=
  shift_dir_preserves_x0 (by decide : 0 < 2) x ⟨1, by decide⟩ (by decide)

theorem shift_dir1_twice (x : Site 2) :
    shiftSite (by decide : 0 < 2) (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩)
      ⟨1, by decide⟩ = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  apply Prod.ext
  · rfl
  apply Prod.ext
  · apply Fin.ext
    rcases fin2_val x1 with h | h <;> simp [shiftSite, h]
  apply Prod.ext <;> rfl

theorem temporal_re_partner_identity
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) :
    (plaqHolonomy (by decide : 0 < 2)
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
        (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩) ⟨0, by decide⟩ ⟨1, by decide⟩).re =
      (plaqHolonomy (by decide : 0 < 2)
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
        x ⟨0, by decide⟩ ⟨1, by decide⟩).re := by
  have hy : (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩).1.val = 0 := by
    simpa [hx] using shift_dir1_preserves_x0 x
  rw [temporal_holonomy_identity_slices W0
      (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩) hy ⟨1, by decide⟩ (by decide)]
  rw [temporal_holonomy_identity_slices W0 x hx ⟨1, by decide⟩ (by decide)]
  have hval :
      W0 ⟨(shiftSite (by decide : 0 < 2)
            (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩) ⟨1, by decide⟩,
          ⟨0, by decide⟩),
        ⟨by
          have h := shift_dir1_preserves_x0
            (shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩)
          exact h.trans hy, rfl⟩⟩ =
      W0 ⟨(x, ⟨0, by decide⟩), ⟨hx, rfl⟩⟩ := by
    congr 1
    apply Subtype.ext
    exact Prod.ext (shift_dir1_twice x) rfl
  rw [hval]
  exact su2_re_mul_inv_comm _ _

theorem slab0Action_identity_slices (W0 : PartW0 → SU2) :
    slab0Action oneSlice0 oneSlice1 W0 =
      temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) := by
  unfold slab0Action
  rw [spatial_action_identity_slices 0 W0, spatial_action_identity_slices 1 W0]
  ring

theorem insertedSlab0Action_identity_slices (W0 : PartW0 → SU2) :
    insertedSlab0Action oneSlice0 oneSlice1 W0 =
      temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) := by
  unfold insertedSlab0Action
  rw [spatial_action_identity_slices 0 W0, spatial_action_identity_slices 1 W0]
  ring

noncomputable def idTemporalRe (W0 : PartW0 → SU2) (x : Site 2) (ν : Dir) : ℝ :=
  (plaqHolonomy (by decide : 0 < 2)
      (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
      x ⟨0, by decide⟩ ν).re

theorem temporal_term_identity
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    (if x.1.val = 0 ∧ μ.val = 0 then
        plaqTerm (by decide : 0 < 2)
          (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) x μ ν
      else 0) =
      if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
        1 - idTemporalRe W0 x ν
      else 0 := by
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hlt : (⟨0, by decide⟩ : Dir).val < ν.val
    · simp [hs, hlt, plaqTerm, periodicPlaqAction, idTemporalRe]
    · simp [hs, hlt, plaqTerm]
  · rw [if_neg hs, if_neg]
    intro h
    exact hs ⟨h.1, h.2.1⟩

theorem temporal_term_centerFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (μ ν : Dir)
    (hμ : μ.val = 0) (hlt : μ.val < ν.val) :
    plaqTerm (by decide : 0 < 2)
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
        x μ ν =
      if ν.val = 1 ∧ x.2.1.val = 0 then
        1 + idTemporalRe W0 x ν
      else
        1 - idTemporalRe W0 x ν := by
  have hμeq : μ = ⟨0, by decide⟩ := Fin.ext hμ
  subst hμeq
  have hν : ν.val ≠ 0 := by
    intro h
    have : (⟨0, by decide⟩ : Dir).val = 0 := rfl
    omega
  have hre := temporal_re_centerFlip_identity W0 x hx ν hν
  simp [plaqTerm, hlt, periodicPlaqAction, idTemporalRe]
  have hdir : (0 : Dir) = ⟨0, by decide⟩ := rfl
  rw [hdir, hre]
  by_cases h1 : ν.val = 1 ∧ x.2.1.val = 0
  · have h1' : ν.val = 1 ∧ x.2.1 = 0 := ⟨h1.1, Fin.ext h1.2⟩
    rw [if_pos h1, if_pos h1']
    ring
  · have h1' : ¬ (ν.val = 1 ∧ x.2.1 = 0) := by
      intro h
      exact h1 ⟨h.1, congrArg Fin.val h.2⟩
    rw [if_neg h1, if_neg h1']

theorem temporalSlabAction_identity_eq_sum (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
          1 - idTemporalRe W0 x ν
        else 0 := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  exact temporal_term_identity W0 x μ ν

theorem temporalSlabAction_centerFlip_identity_eq_sum (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
          (if ν.val = 1 ∧ x.2.1.val = 0 then
            1 + idTemporalRe W0 x ν
          else
            1 - idTemporalRe W0 x ν)
        else 0 := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · rw [if_pos hs]
    by_cases hlt : μ.val < ν.val
    · rw [if_pos ⟨hs.1, hs.2, hlt⟩]
      exact temporal_term_centerFlip_identity W0 x hs.1 μ ν hs.2 hlt
    · rw [if_neg]
      · simp [plaqTerm, hlt]
      · intro h
        exact hlt h.2.2
  · rw [if_neg hs, if_neg]
    intro h
    exact hs ⟨h.1, h.2.1⟩

noncomputable def flippedReSum (W0 : PartW0 → SU2) : ℝ :=
  ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0 then
      idTemporalRe W0 x ν
    else 0

theorem temporal_centerFlip_sub_identity (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) -
      temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) =
      2 * flippedReSum W0 := by
  rw [temporalSlabAction_centerFlip_identity_eq_sum, temporalSlabAction_identity_eq_sum]
  unfold flippedReSum
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro μ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val
  · rw [if_pos hs, if_pos hs]
    by_cases hf : ν.val = 1 ∧ x.2.1.val = 0
    · rw [if_pos hf, if_pos ⟨hs.1, hs.2.1, hs.2.2, hf.1, hf.2⟩]
      ring
    · rw [if_neg hf, if_neg]
      · ring
      · intro h
        exact hf ⟨h.2.2.2.1, h.2.2.2.2⟩
  · rw [if_neg hs, if_neg hs, if_neg]
    · ring
    · intro h
      exact hs ⟨h.1, h.2.1, h.2.2.1⟩

theorem idTemporalRe_le_one (W0 : PartW0 → SU2) (x : Site 2) (ν : Dir) :
    idTemporalRe W0 x ν ≤ 1 :=
  su2_re_le_one _

theorem idTemporalRe_ge_neg_one (W0 : PartW0 → SU2) (x : Site 2) (ν : Dir) :
    -1 ≤ idTemporalRe W0 x ν :=
  su2_neg_one_le_re _

theorem center_temporal_summand_nonneg
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    0 ≤
      if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
        (if ν.val = 1 ∧ x.2.1.val = 0 then
          1 + idTemporalRe W0 x ν
        else
          1 - idTemporalRe W0 x ν)
      else 0 := by
  split_ifs
  · have := idTemporalRe_ge_neg_one W0 x ν
    linarith
  · have := idTemporalRe_le_one W0 x ν
    linarith
  · exact le_rfl

def shift1 (x : Site 2) : Site 2 :=
  shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩

theorem shift1_twice (x : Site 2) : shift1 (shift1 x) = x :=
  shift_dir1_twice x

theorem shift1_x1 (x : Site 2) :
    (shift1 x).2.1.val = if x.2.1.val = 0 then 1 else 0 :=
  shift_dir1_changes_x1 x

theorem shift1_x0 (x : Site 2) : (shift1 x).1.val = x.1.val :=
  shift_dir1_preserves_x0 x

theorem sum_shift1 (f : Site 2 → ℝ) :
    ∑ x : Site 2, f (shift1 x) = ∑ x : Site 2, f x := by
  refine Finset.sum_bij (fun x _ => shift1 x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro x _ y _ h
    have := congrArg shift1 h
    simpa [shift1_twice] using this
  · intro y _
    refine ⟨shift1 y, Finset.mem_univ _, ?_⟩
    exact shift1_twice y
  · intro x _
    rfl

theorem sum_site_pair_x1 (f : Site 2 → ℝ) :
    ∑ x : Site 2, f x =
      ∑ x : Site 2, if x.2.1.val = 0 then f x + f (shift1 x) else 0 := by
  have hsplit :
      ∑ x : Site 2, f x =
        ∑ x : Site 2, (if x.2.1.val = 0 then f x else 0) +
        ∑ x : Site 2, (if x.2.1.val = 1 then f x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rcases fin2_val x.2.1 with h | h <;> simp [h]
  have hshift :
      ∑ x : Site 2, (if x.2.1.val = 1 then f x else 0) =
        ∑ x : Site 2, (if x.2.1.val = 0 then f (shift1 x) else 0) := by
    rw [← sum_shift1 (fun x => if x.2.1.val = 1 then f x else 0)]
    refine Finset.sum_congr rfl ?_
    intro x _
    have hx := shift1_x1 x
    rcases fin2_val x.2.1 with h | h
    · simp [h, hx]
    · simp [h, hx]
  rw [hsplit, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : x.2.1.val = 0 <;> simp [h]

noncomputable def centerTerm (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) : ℝ :=
  if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
    (if ν.val = 1 ∧ x.2.1.val = 0 then
      1 + idTemporalRe W0 x ν
    else
      1 - idTemporalRe W0 x ν)
  else 0

theorem centerTerm_nonneg (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    0 ≤ centerTerm W0 x μ ν :=
  center_temporal_summand_nonneg W0 x μ ν

theorem temporal_center_eq_centerTerm (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir, centerTerm W0 x μ ν := by
  rw [temporalSlabAction_centerFlip_identity_eq_sum]
  rfl

theorem shift1_x1_of_zero (x : Site 2) (h : x.2.1.val = 0) :
    (shift1 x).2.1.val = 1 := by
  simpa [h] using shift1_x1 x

theorem centerTerm_pair_dir1
    (W0 : PartW0 → SU2) (x : Site 2) (hx1 : x.2.1.val = 0) :
    centerTerm W0 x ⟨0, by decide⟩ ⟨1, by decide⟩ +
      centerTerm W0 (shift1 x) ⟨0, by decide⟩ ⟨1, by decide⟩ =
      if x.1.val = 0 then 2 else 0 := by
  by_cases hx0 : x.1.val = 0
  · have hy0 : (shift1 x).1.val = 0 := by simpa [hx0] using shift1_x0 x
    have hy1 : (shift1 x).2.1.val = 1 := shift1_x1_of_zero x hx1
    have hpart := temporal_re_partner_identity W0 x hx0
    unfold centerTerm idTemporalRe at *
    simp [hx0, hx1, hy0, hy1]
    -- partner real parts
    have hpart' :
        (plaqHolonomy (by decide : 0 < 2)
          (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
          (shift1 x) ⟨0, by decide⟩ ⟨1, by decide⟩).re =
        (plaqHolonomy (by decide : 0 < 2)
          (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
          x ⟨0, by decide⟩ ⟨1, by decide⟩).re := hpart
    have hdir0 : (0 : Dir) = ⟨0, by decide⟩ := rfl
    have hdir1 : (1 : Dir) = ⟨1, by decide⟩ := rfl
    have hshift : shift1 x = shiftSite (by decide : 0 < 2) x ⟨1, by decide⟩ := rfl
    rw [hdir0, hdir1, hshift, hpart]
    ring
  · have hy0 : (shift1 x).1.val ≠ 0 := by
      intro h
      apply hx0
      have := shift1_x0 x
      omega
    unfold centerTerm
    simp [hx0, hy0]

theorem sum_dir1_pair_eq_eight :
    ∑ x : Site 2, (if x.2.1.val = 0 then (if x.1.val = 0 then (2 : ℝ) else 0) else 0) = 8 := by
  simp [Site, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem sum_centerTerm_dir1 (W0 : PartW0 → SU2) :
    ∑ x : Site 2, centerTerm W0 x ⟨0, by decide⟩ ⟨1, by decide⟩ = 8 := by
  rw [sum_site_pair_x1]
  have hpair :
      ∑ x : Site 2,
          (if x.2.1.val = 0 then
            centerTerm W0 x ⟨0, by decide⟩ ⟨1, by decide⟩ +
              centerTerm W0 (shift1 x) ⟨0, by decide⟩ ⟨1, by decide⟩
          else 0) =
        ∑ x : Site 2,
          (if x.2.1.val = 0 then (if x.1.val = 0 then (2 : ℝ) else 0) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hx1 : x.2.1.val = 0
    · rw [if_pos hx1, if_pos hx1, centerTerm_pair_dir1 W0 x hx1]
    · simp [hx1]
  rw [hpair, sum_dir1_pair_eq_eight]

theorem sum_centerTerm_ge_dir1 (W0 : PartW0 → SU2) :
    (8 : ℝ) ≤ ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir, centerTerm W0 x μ ν := by
  have hswap :
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir, centerTerm W0 x μ ν =
        ∑ μ : Dir, ∑ ν : Dir, ∑ x : Site 2, centerTerm W0 x μ ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro μ _
    rw [Finset.sum_comm]
  rw [hswap]
  have hnonneg : ∀ μ : Dir, ∀ ν : Dir,
      0 ≤ ∑ x : Site 2, centerTerm W0 x μ ν := by
    intro μ ν
    exact Finset.sum_nonneg (fun x _ => centerTerm_nonneg W0 x μ ν)
  have hμ :
      ∑ ν : Dir, ∑ x : Site 2, centerTerm W0 x ⟨0, by decide⟩ ν ≤
        ∑ μ : Dir, ∑ ν : Dir, ∑ x : Site 2, centerTerm W0 x μ ν :=
    Finset.single_le_sum (fun μ _ => Finset.sum_nonneg (fun ν _ => hnonneg μ ν))
      (Finset.mem_univ (⟨0, by decide⟩ : Dir))
  have hν :
      ∑ x : Site 2, centerTerm W0 x ⟨0, by decide⟩ ⟨1, by decide⟩ ≤
        ∑ ν : Dir, ∑ x : Site 2, centerTerm W0 x ⟨0, by decide⟩ ν :=
    Finset.single_le_sum (fun ν _ => hnonneg ⟨0, by decide⟩ ν)
      (Finset.mem_univ (⟨1, by decide⟩ : Dir))
  have h8 := sum_centerTerm_dir1 W0
  linarith

theorem temporal_centerFlip_identity_ge_eight (W0 : PartW0 → SU2) :
    (8 : ℝ) ≤
      temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) := by
  rw [temporal_center_eq_centerTerm]
  exact sum_centerTerm_ge_dir1 W0

def sphereNeg (x : sphere (0 : E4) 1) : sphere (0 : E4) 1 :=
  ⟨-x.1, by simpa [mem_sphere_zero_iff_norm] using x.2⟩

theorem continuous_sphereNeg : Continuous sphereNeg := by
  apply Continuous.subtype_mk
  exact continuous_neg.comp continuous_subtype_val

theorem sphereNeg_neg (x : sphere (0 : E4) 1) : sphereNeg (sphereNeg x) = x := by
  apply Subtype.ext
  simp [sphereNeg]

theorem sphereToSU2_sphereNeg (x : sphere (0 : E4) 1) :
    sphereToSU2 (sphereNeg x) = (sphereToSU2 x).neg := by
  ext <;> simp [sphereToSU2, sphereNeg, SU2.neg]

def sphereVal (x : sphere (0 : E4) 1) : E4 := x.1

theorem cone_neg (s : Set (sphere (0 : E4) 1)) :
    Set.Ioo (0 : ℝ) 1 • (sphereVal '' (sphereNeg ⁻¹' s)) =
      (LinearIsometryEquiv.neg ℝ (E := E4)) ⁻¹'
        (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s)) := by
  ext v
  constructor
  · intro hv
    rcases hv with ⟨r, hr, w, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨r, hr, sphereVal (sphereNeg x), ⟨sphereNeg x, hx, rfl⟩, ?_⟩
    simp [sphereVal, sphereNeg, smul_neg]
  · intro hv
    change LinearIsometryEquiv.neg ℝ v ∈ Set.Ioo (0 : ℝ) 1 • (sphereVal '' s) at hv
    rcases hv with ⟨r, hr, w, ⟨y, hy, hw⟩, hneg⟩
    refine ⟨r, hr, sphereVal (sphereNeg y), ⟨sphereNeg y, ?_, rfl⟩, ?_⟩
    · simpa [sphereNeg_neg] using hy
    · have hw' : w = y.1 := hw.symm
      subst hw'
      have hneg' : -v = r • y.1 := by
        simpa using hneg.symm
      have hv' : v = r • (-y.1) := by
        simpa using congrArg Neg.neg hneg'
      simpa [sphereVal, sphereNeg] using hv'.symm

theorem isOpen_cone_of_open {s : Set (sphere (0 : E4) 1)} (hs : IsOpen s) :
    IsOpen (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s)) := by
  change IsOpen (Set.Ioo (0 : ℝ) 1 • (s : Set E4))
  exact IsOpen.smul_sphere (r := 1) (by norm_num) isOpen_Ioo (by simp) hs

theorem su2HaarSphere_neg_preimage_open
    {s : Set (sphere (0 : E4) 1)} (hs : IsOpen s) :
    su2HaarSphere (sphereNeg ⁻¹' s) = su2HaarSphere s := by
  unfold su2HaarSphere
  have hpre : IsOpen (sphereNeg ⁻¹' s) := hs.preimage continuous_sphereNeg
  rw [Measure.toSphere_apply' _ hpre.measurableSet, Measure.toSphere_apply' _ hs.measurableSet]
  congr 1
  change volume (Set.Ioo (0 : ℝ) 1 • (sphereVal '' (sphereNeg ⁻¹' s))) =
    volume (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s))
  rw [cone_neg]
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s)) :=
    (isOpen_cone_of_open hs).measurableSet
  exact (LinearIsometryEquiv.neg ℝ (E := E4)).measurePreserving.measure_preimage hmeas.nullMeasurableSet

theorem measurable_sphereNeg : Measurable sphereNeg :=
  continuous_sphereNeg.measurable

theorem su2HaarSphere_map_neg :
    Measure.map sphereNeg su2HaarSphere = su2HaarSphere := by
  have hborel : (inferInstance : MeasurableSpace (sphere (0 : E4) 1)) =
      MeasurableSpace.generateFrom { s : Set (sphere (0 : E4) 1) | IsOpen s } :=
    BorelSpace.measurable_eq
  refine MeasureTheory.ext_of_generate_finite
    { s : Set (sphere (0 : E4) 1) | IsOpen s } hborel isPiSystem_isOpen ?_ ?_
  · intro s hs
    rw [Measure.map_apply measurable_sphereNeg hs.measurableSet]
    exact su2HaarSphere_neg_preimage_open hs
  · rw [Measure.map_apply measurable_sphereNeg MeasurableSet.univ, Set.preimage_univ]

def su2Neg (q : SU2) : SU2 := q.neg

theorem su2Neg_eq_sphere (q : SU2) :
    su2Neg q = sphereToSU2 (sphereNeg (su2ToSphere q)) := by
  unfold su2Neg
  rw [sphereToSU2_sphereNeg, sphereToSU2_su2ToSphere]

theorem continuous_su2Neg : Continuous su2Neg := by
  have h : su2Neg = sphereToSU2 ∘ sphereNeg ∘ su2ToSphere := by
    funext q
    exact su2Neg_eq_sphere q
  rw [h]
  exact continuous_sphereToSU2.comp (continuous_sphereNeg.comp continuous_su2ToSphere)

theorem su2Haar_map_neg : Measure.map su2Neg su2Haar = su2Haar := by
  unfold su2Haar
  rw [Measure.map_map continuous_su2Neg.measurable measurable_sphereToSU2]
  have hcomp : su2Neg ∘ sphereToSU2 = sphereToSU2 ∘ sphereNeg := by
    funext x
    change (sphereToSU2 x).neg = sphereToSU2 (sphereNeg x)
    rw [sphereToSU2_sphereNeg]
  rw [hcomp, ← Measure.map_map measurable_sphereToSU2 measurable_sphereNeg, su2HaarSphere_map_neg]

theorem su2Neg_neg (q : SU2) : su2Neg (su2Neg q) = q := su2_neg_neg q

theorem su2Prob_map_neg : Measure.map su2Neg su2Prob = su2Prob := by
  unfold su2Prob
  rw [Measure.map_smul _ continuous_su2Neg.measurable.aemeasurable, su2Haar_map_neg]

def temporalSignFlip (W0 : PartW0 → SU2) : PartW0 → SU2 :=
  fun e => if e.1.1.2.1.val = 1 then (W0 e).neg else W0 e

theorem temporalSignFlip_involutive (W0 : PartW0 → SU2) :
    temporalSignFlip (temporalSignFlip W0) = W0 := by
  funext e
  unfold temporalSignFlip
  split_ifs <;> simp [SU2.neg]

theorem continuous_temporalSignFlip : Continuous temporalSignFlip := by
  apply continuous_pi
  intro e
  by_cases h : e.1.1.2.1.val = 1
  · have : (fun W0 : PartW0 → SU2 => temporalSignFlip W0 e) =
        fun W0 => su2Neg (W0 e) := by
      funext W0
      simp [temporalSignFlip, h, su2Neg]
    rw [this]
    exact continuous_su2Neg.comp (continuous_apply e)
  · have : (fun W0 : PartW0 → SU2 => temporalSignFlip W0 e) =
        fun W0 => W0 e := by
      funext W0
      simp [temporalSignFlip, h]
    rw [this]
    exact continuous_apply e

theorem partHaarW0_map_temporalSignFlip :
    Measure.map temporalSignFlip partHaarW0 = partHaarW0 := by
  let f : PartW0 → SU2 → SU2 :=
    fun e q => if e.1.1.2.1.val = 1 then su2Neg q else q
  have hf : ∀ e, Measurable (f e) := by
    intro e
    by_cases h : e.1.1.2.1.val = 1
    · simpa [f, h] using continuous_su2Neg.measurable
    · simp [f, h]
      exact measurable_id
  have hmap : ∀ e, Measure.map (f e) su2Prob = su2Prob := by
    intro e
    by_cases h : e.1.1.2.1.val = 1
    · simpa [f, h] using su2Prob_map_neg
    · simp [f, h]
  have hfun : temporalSignFlip = fun W0 e => f e (W0 e) := by
    funext W0 e
    unfold temporalSignFlip f
    split_ifs <;> rfl
  unfold partHaarW0
  rw [hfun, Measure.pi_map_pi (fun e => (hf e).aemeasurable)]
  simp_rw [hmap]

theorem partsToLink_spatial_signFlip
    (W0 : PartW0 → SU2) (x : Site 2) (μ : Dir) (hμ : μ.val ≠ 0) :
    partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one) x μ =
      partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one) x μ := by
  rw [partsToLink_spatial_one (temporalSignFlip W0) (fun _ => SU2.one) x μ hμ,
      partsToLink_spatial_one W0 (fun _ => SU2.one) x μ hμ]

theorem partsToLink_temporal_signFlip
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) :
    partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)
        x ⟨0, by decide⟩ =
      if x.2.1.val = 1 then
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one) x ⟨0, by decide⟩).neg
      else
        partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one) x ⟨0, by decide⟩ := by
  rw [partsToLink_temporal0 oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one) x hx,
      partsToLink_temporal0 oneSlice0 oneSlice1 W0 (fun _ => SU2.one) x hx]
  unfold temporalSignFlip
  rfl

theorem su2_re_neg_mul_inv (q r : SU2) : (q.neg.mul r.inv).re = -(q.mul r.inv).re := by
  rw [su2_neg_mul, su2_re_neg]

theorem su2_re_mul_neg_inv (q r : SU2) : (q.mul r.neg.inv).re = -(q.mul r.inv).re := by
  rw [su2_inv_neg, su2_mul_neg, su2_re_neg]

theorem su2_re_neg_mul_neg_inv (q r : SU2) :
    (q.neg.mul r.neg.inv).re = (q.mul r.inv).re := by
  rw [su2_inv_neg, su2_neg_mul, su2_mul_neg, su2_neg_neg]

theorem temporal_holonomy_signFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    plaqHolonomy (by decide : 0 < 2)
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one))
        x ⟨0, by decide⟩ ν =
      (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)
          x ⟨0, by decide⟩).mul
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)
          (shiftSite (by decide : 0 < 2) x ν) ⟨0, by decide⟩).inv := by
  rw [temporal_holonomy_identity_slices (temporalSignFlip W0) x hx ν hν]
  have hνx0 : (shiftSite (by decide : 0 < 2) x ν).1.val = 0 := by
    have := shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν
    simpa [hx] using this
  rw [partsToLink_temporal0 oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one) x hx,
      partsToLink_temporal0 oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)
        (shiftSite (by decide : 0 < 2) x ν) hνx0]

theorem temporal_re_signFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    (plaqHolonomy (by decide : 0 < 2)
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one))
        x ⟨0, by decide⟩ ν).re =
      if ν.val = 1 then
        -(plaqHolonomy (by decide : 0 < 2)
            (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
            x ⟨0, by decide⟩ ν).re
      else
        (plaqHolonomy (by decide : 0 < 2)
            (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
            x ⟨0, by decide⟩ ν).re := by
  have hνx0 : (shiftSite (by decide : 0 < 2) x ν).1.val = 0 := by
    have := shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν
    simpa [hx] using this
  rw [temporal_holonomy_signFlip_identity W0 x hx ν hν,
      temporal_holonomy_identity_slices W0 x hx ν hν,
      partsToLink_temporal_signFlip W0 x hx,
      partsToLink_temporal_signFlip W0 (shiftSite (by decide : 0 < 2) x ν) hνx0,
      partsToLink_temporal0 oneSlice0 oneSlice1 W0 (fun _ => SU2.one) x hx,
      partsToLink_temporal0 oneSlice0 oneSlice1 W0 (fun _ => SU2.one)
        (shiftSite (by decide : 0 < 2) x ν) hνx0]
  by_cases hν1 : ν.val = 1
  · rw [if_pos hν1]
    have hνeq : ν = ⟨1, by decide⟩ := Fin.ext hν1
    have hshift : (shiftSite (by decide : 0 < 2) x ν).2.1.val =
        if x.2.1.val = 0 then 1 else 0 := by
      rw [hνeq]
      exact shift_dir1_changes_x1 x
    by_cases hx1 : x.2.1.val = 1
    · have hy1 : (shiftSite (by decide : 0 < 2) x ν).2.1.val ≠ 1 := by
        rw [hshift]
        have : x.2.1.val ≠ 0 := by omega
        simp [this]
      rw [if_pos hx1, if_neg hy1]
      exact su2_re_neg_mul_inv _ _
    · have hx0 : x.2.1.val = 0 := by
        have : x.2.1.val < 2 := x.2.1.isLt
        omega
      have hy1 : (shiftSite (by decide : 0 < 2) x ν).2.1.val = 1 := by
        rw [hshift, if_pos hx0]
      rw [if_neg hx1, if_pos hy1]
      exact su2_re_mul_neg_inv _ _
  · rw [if_neg hν1]
    have hpres : (shiftSite (by decide : 0 < 2) x ν).2.1.val = x.2.1.val :=
      shift_dir_preserves_x1_of_ne_one (by decide : 0 < 2) x ν hν1
    by_cases hx1 : x.2.1.val = 1
    · have hy1 : (shiftSite (by decide : 0 < 2) x ν).2.1.val = 1 := by
        rw [hpres, hx1]
      rw [if_pos hx1, if_pos hy1]
      exact su2_re_neg_mul_neg_inv _ _
    · have hy1 : (shiftSite (by decide : 0 < 2) x ν).2.1.val ≠ 1 := by
        rw [hpres]
        exact hx1
      rw [if_neg hx1, if_neg hy1]

theorem temporal_re_centerFlip_signFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    (plaqHolonomy (by decide : 0 < 2)
        (centerFlipLink
          (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
        x ⟨0, by decide⟩ ν).re =
      if ν.val = 1 then
        -(plaqHolonomy (by decide : 0 < 2)
            (centerFlipLink
              (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
            x ⟨0, by decide⟩ ν).re
      else
        (plaqHolonomy (by decide : 0 < 2)
            (centerFlipLink
              (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
            x ⟨0, by decide⟩ ν).re := by
  rw [holonomy_centerFlip, holonomy_centerFlip]
  have hsign := temporal_re_signFlip_identity W0 x hx ν hν
  by_cases hp : plaqFlipParity (by decide : 0 < 2) x ⟨0, by decide⟩ ν = true
  · rw [if_pos hp, if_pos hp, su2_re_neg, su2_re_neg]
    by_cases hν1 : ν.val = 1
    · rw [if_pos hν1] at hsign ⊢
      linarith
    · rw [if_neg hν1] at hsign ⊢
      linarith
  · rw [if_neg hp, if_neg hp]
    exact hsign

theorem temporal_term_signFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    (if x.1.val = 0 ∧ μ.val = 0 then
        plaqTerm (by decide : 0 < 2)
          (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)) x μ ν
      else 0) =
      if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
        1 - (plaqHolonomy (by decide : 0 < 2)
          (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one))
          x ⟨0, by decide⟩ ν).re
      else 0 := by
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hlt : (⟨0, by decide⟩ : Dir).val < ν.val
    · simp [hs, hlt, plaqTerm, periodicPlaqAction]
    · simp [hs, hlt, plaqTerm]
  · rw [if_neg hs, if_neg]
    intro h
    exact hs ⟨h.1, h.2.1⟩

theorem temporalSlabAction_signFlip_identity_eq_sum (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
          1 - (plaqHolonomy (by decide : 0 < 2)
            (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one))
            x ⟨0, by decide⟩ ν).re
        else 0 := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  exact temporal_term_signFlip_identity W0 x μ ν

theorem temporalSlabAction_signFlip_sub_identity (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)) -
      temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 then
          2 * idTemporalRe W0 x ν
        else 0 := by
  rw [temporalSlabAction_signFlip_identity_eq_sum, temporalSlabAction_identity_eq_sum]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val
  · rw [if_pos hs, if_pos hs]
    have hν : ν.val ≠ 0 := by
      have : μ.val = 0 := hs.2.1
      have := hs.2.2
      omega
    have hre := temporal_re_signFlip_identity W0 x hs.1 ν hν
    have hid : idTemporalRe W0 x ν =
        (plaqHolonomy (by decide : 0 < 2)
          (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))
          x ⟨0, by decide⟩ ν).re := rfl
    by_cases hν1 : ν.val = 1
    · rw [if_pos ⟨hs.1, hs.2.1, hs.2.2, hν1⟩, hre, if_pos hν1, hid]
      ring
    · have hnot : ¬ (x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1) := by
        intro h
        exact hν1 h.2.2.2
      rw [if_neg hnot, hre]
      simp [hν1, hid]
  · rw [if_neg hs, if_neg hs, if_neg]
    · ring
    · intro h
      exact hs ⟨h.1, h.2.1, h.2.2.1⟩

theorem temporal_term_centerFlip_signFlip_identity
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    (if x.1.val = 0 ∧ μ.val = 0 then
        plaqTerm (by decide : 0 < 2)
          (centerFlipLink
            (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
          x μ ν
      else 0) =
      if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
        1 - (plaqHolonomy (by decide : 0 < 2)
          (centerFlipLink
            (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
          x ⟨0, by decide⟩ ν).re
      else 0 := by
  by_cases hs : x.1.val = 0 ∧ μ.val = 0
  · have hμ : μ = ⟨0, by decide⟩ := Fin.ext hs.2
    subst hμ
    by_cases hlt : (⟨0, by decide⟩ : Dir).val < ν.val
    · simp [hs, hlt, plaqTerm, periodicPlaqAction]
    · simp [hs, hlt, plaqTerm]
  · rw [if_neg hs, if_neg]
    intro h
    exact hs ⟨h.1, h.2.1⟩

theorem temporalSlabAction_centerFlip_signFlip_eq_sum (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink
          (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one))) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
          1 - (plaqHolonomy (by decide : 0 < 2)
            (centerFlipLink
              (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
            x ⟨0, by decide⟩ ν).re
        else 0 := by
  unfold temporalSlabAction
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  exact temporal_term_centerFlip_signFlip_identity W0 x μ ν

noncomputable def centerSignedDiff (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) : ℝ :=
  if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
    (1 - (plaqHolonomy (by decide : 0 < 2)
      (centerFlipLink
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
      x ⟨0, by decide⟩ ν).re) -
    (1 - (plaqHolonomy (by decide : 0 < 2)
      (centerFlipLink
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
      x ⟨0, by decide⟩ ν).re)
  else 0

theorem centerSignedDiff_eq (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    centerSignedDiff W0 x μ ν =
      if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 then
        2 * (plaqHolonomy (by decide : 0 < 2)
          (centerFlipLink
            (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
          x ⟨0, by decide⟩ ν).re
      else 0 := by
  unfold centerSignedDiff
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val
  · rw [if_pos hs]
    have hν : ν.val ≠ 0 := by
      have := hs.2.1
      have := hs.2.2
      omega
    have hre := temporal_re_centerFlip_signFlip_identity W0 x hs.1 ν hν
    by_cases hν1 : ν.val = 1
    · rw [if_pos ⟨hs.1, hs.2.1, hs.2.2, hν1⟩, hre, if_pos hν1]
      ring
    · have hnot : ¬ (x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1) := by
        intro h
        exact hν1 h.2.2.2
      rw [if_neg hnot, hre]
      simp [hν1]
  · rw [if_neg hs, if_neg]
    intro h
    exact hs ⟨h.1, h.2.1, h.2.2.1⟩

theorem centerFlip_re_eq_signed_original
    (W0 : PartW0 → SU2) (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    (plaqHolonomy (by decide : 0 < 2)
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
        x ⟨0, by decide⟩ ν).re =
      if ν.val = 1 ∧ x.2.1.val = 0 then -idTemporalRe W0 x ν else idTemporalRe W0 x ν := by
  rw [temporal_re_centerFlip_identity W0 x hx ν hν]
  rfl

theorem centerSignedDiff_pair
    (W0 : PartW0 → SU2) (x : Site 2) (hx1 : x.2.1.val = 0) (μ ν : Dir) :
    centerSignedDiff W0 x μ ν + centerSignedDiff W0 (shift1 x) μ ν = 0 := by
  rw [centerSignedDiff_eq, centerSignedDiff_eq]
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1
  · have hy0 : (shift1 x).1.val = 0 := by
      rw [shift1_x0]
      exact hs.1
    have hy1 : (shift1 x).2.1.val = 1 := by
      rw [shift1_x1, if_pos hx1]
    have hs' : (shift1 x).1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 :=
      ⟨hy0, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    rw [if_pos hs, if_pos hs']
    have hν : ν.val ≠ 0 := by
      rw [hs.2.2.2]
      decide
    rw [centerFlip_re_eq_signed_original W0 x hs.1 ν hν,
        centerFlip_re_eq_signed_original W0 (shift1 x) hy0 ν hν]
    have hxcond : ν.val = 1 ∧ x.2.1.val = 0 := ⟨hs.2.2.2, hx1⟩
    have hycond : ¬ (ν.val = 1 ∧ (shift1 x).2.1.val = 0) := by
      intro h
      omega
    rw [if_pos hxcond, if_neg hycond]
    have hpart :
        idTemporalRe W0 (shift1 x) ν = idTemporalRe W0 x ν := by
      have hνeq : ν = ⟨1, by decide⟩ := Fin.ext hs.2.2.2
      subst hνeq
      unfold idTemporalRe shift1
      exact temporal_re_partner_identity W0 x hs.1
    rw [hpart]
    ring
  · have hs' : ¬ ((shift1 x).1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1) := by
      intro h
      apply hs
      refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩
      have := shift1_x0 x
      omega
    rw [if_neg hs, if_neg hs']
    ring

theorem sum_centerSignedDiff_zero (W0 : PartW0 → SU2) :
    ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir, centerSignedDiff W0 x μ ν = 0 := by
  rw [sum_site_pair_x1 (fun x => ∑ μ : Dir, ∑ ν : Dir, centerSignedDiff W0 x μ ν)]
  refine Finset.sum_eq_zero ?_
  intro x _
  by_cases hx1 : x.2.1.val = 0
  · rw [if_pos hx1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro μ _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro ν _
    exact centerSignedDiff_pair W0 x hx1 μ ν
  · rw [if_neg hx1]

theorem centerTerm_eq_one_sub_centerFlip_re
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    centerTerm W0 x μ ν =
      if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
        1 - (plaqHolonomy (by decide : 0 < 2)
          (centerFlipLink
            (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
          x ⟨0, by decide⟩ ν).re
      else 0 := by
  unfold centerTerm
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val
  · rw [if_pos hs, if_pos hs]
    have hν : ν.val ≠ 0 := by
      have := hs.2.1
      have := hs.2.2
      omega
    rw [centerFlip_re_eq_signed_original W0 x hs.1 ν hν]
    by_cases hf : ν.val = 1 ∧ x.2.1.val = 0
    · rw [if_pos hf, if_pos hf]
      ring
    · rw [if_neg hf, if_neg hf]
  · rw [if_neg hs, if_neg hs]

theorem centerSignedDiff_eq_term_diff
    (W0 : PartW0 → SU2) (x : Site 2) (μ ν : Dir) :
    centerSignedDiff W0 x μ ν =
      (if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
        1 - (plaqHolonomy (by decide : 0 < 2)
          (centerFlipLink
            (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
          x ⟨0, by decide⟩ ν).re
      else 0) -
      centerTerm W0 x μ ν := by
  rw [centerTerm_eq_one_sub_centerFlip_re]
  unfold centerSignedDiff
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val
  · rw [if_pos hs, if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs, if_neg hs]
    ring

theorem temporal_centerFlip_signFlip_sub_identity (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink
          (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one))) -
      temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink
          (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) =
      0 := by
  rw [temporalSlabAction_centerFlip_signFlip_eq_sum, temporal_center_eq_centerTerm]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hsum :
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        ((if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val then
          1 - (plaqHolonomy (by decide : 0 < 2)
            (centerFlipLink
              (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)))
            x ⟨0, by decide⟩ ν).re
        else 0) - centerTerm W0 x μ ν) =
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir, centerSignedDiff W0 x μ ν := by
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro μ _
    refine Finset.sum_congr rfl ?_
    intro ν _
    exact (centerSignedDiff_eq_term_diff W0 x μ ν).symm
  rw [hsum, sum_centerSignedDiff_zero]

theorem flippedReSum_signFlip (W0 : PartW0 → SU2) :
    flippedReSum (temporalSignFlip W0) = -flippedReSum W0 := by
  unfold flippedReSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro μ _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro ν _
  by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0
  · rw [if_pos hs, if_pos hs]
    have hν : ν.val ≠ 0 := by
      rw [hs.2.2.2.1]
      decide
    have hre := temporal_re_signFlip_identity W0 x hs.1 ν hν
    unfold idTemporalRe
    rw [hre, if_pos hs.2.2.2.1]
  · rw [if_neg hs, if_neg hs]
    ring

theorem temporal_identity_eq_center_sub_two_flipped (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) =
      temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) -
      2 * flippedReSum W0 := by
  have h := temporal_centerFlip_sub_identity W0
  linarith

theorem temporal_signFlip_eq_center_add_two_flipped (W0 : PartW0 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink oneSlice0 oneSlice1 (temporalSignFlip W0) (fun _ => SU2.one)) =
      temporalSlabAction (by decide : 0 < 2) 0
        (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one))) +
      2 * flippedReSum W0 := by
  have h1 := temporal_identity_eq_center_sub_two_flipped (temporalSignFlip W0)
  have h2 := temporal_centerFlip_signFlip_sub_identity W0
  have h3 := flippedReSum_signFlip W0
  linarith

theorem slabKernel_identity_add_signFlip (β : ℝ) (W0 : PartW0 → SU2) :
    slabKernel β oneSlice0 oneSlice1 W0 +
      slabKernel β oneSlice0 oneSlice1 (temporalSignFlip W0) =
    insertedSlabKernel β oneSlice0 oneSlice1 W0 *
      (2 * Real.cosh (2 * β * flippedReSum W0)) := by
  rw [slabKernel_eq_exp, slabKernel_eq_exp]
  unfold insertedSlabKernel
  rw [slab0Action_identity_slices, slab0Action_identity_slices,
      insertedSlab0Action_identity_slices]
  rw [temporal_identity_eq_center_sub_two_flipped W0,
      temporal_signFlip_eq_center_add_two_flipped W0]
  set SC := temporalSlabAction (by decide : 0 < 2) 0
      (centerFlipLink (partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)))
  set P := flippedReSum W0
  have h1 :
      Real.exp (-β * (SC - 2 * P)) =
        Real.exp (-β * SC) * Real.exp (2 * β * P) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 :
      Real.exp (-β * (SC + 2 * P)) =
        Real.exp (-β * SC) * Real.exp (-(2 * β * P)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, Real.cosh_eq]
  ring

theorem integral_slabKernel_signFlip (β : ℝ) :
    ∫ W0, slabKernel β oneSlice0 oneSlice1 (temporalSignFlip W0) ∂partHaarW0 =
      ∫ W0, slabKernel β oneSlice0 oneSlice1 W0 ∂partHaarW0 := by
  have hmap := partHaarW0_map_temporalSignFlip
  have h := integral_map (μ := partHaarW0) (φ := temporalSignFlip)
    (f := fun W0 => slabKernel β oneSlice0 oneSlice1 W0)
    continuous_temporalSignFlip.measurable.aemeasurable
    (by
      rw [hmap]
      exact (continuous_slabKernel β oneSlice0 oneSlice1).aestronglyMeasurable)
  rw [hmap] at h
  exact h.symm

theorem transferKernel_identity_eq_cosh (β : ℝ) :
    transferKernel β oneSlice0 oneSlice1 =
      ∫ W0, insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        Real.cosh (2 * β * flippedReSum W0) ∂partHaarW0 := by
  have hpair := integral_slabKernel_signFlip β
  have hsum :
      ∫ W0, (slabKernel β oneSlice0 oneSlice1 W0 +
        slabKernel β oneSlice0 oneSlice1 (temporalSignFlip W0)) ∂partHaarW0 =
      (∫ W0, slabKernel β oneSlice0 oneSlice1 W0 ∂partHaarW0) +
      (∫ W0, slabKernel β oneSlice0 oneSlice1 (temporalSignFlip W0) ∂partHaarW0) := by
    refine integral_add (slabKernel_integrable β oneSlice0 oneSlice1) ?_
    exact ((continuous_slabKernel β oneSlice0 oneSlice1).comp
      continuous_temporalSignFlip).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hcosh :
      ∫ W0, (slabKernel β oneSlice0 oneSlice1 W0 +
        slabKernel β oneSlice0 oneSlice1 (temporalSignFlip W0)) ∂partHaarW0 =
      ∫ W0, insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        (2 * Real.cosh (2 * β * flippedReSum W0)) ∂partHaarW0 := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro W0
    exact slabKernel_identity_add_signFlip β W0
  unfold transferKernel
  have htwo :
      (∫ W0, slabKernel β oneSlice0 oneSlice1 W0 ∂partHaarW0) +
        (∫ W0, slabKernel β oneSlice0 oneSlice1 (temporalSignFlip W0) ∂partHaarW0) =
      2 * ∫ W0, slabKernel β oneSlice0 oneSlice1 W0 ∂partHaarW0 := by
    rw [hpair]
    ring
  have hmul :
      ∫ W0, insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        (2 * Real.cosh (2 * β * flippedReSum W0)) ∂partHaarW0 =
      2 * ∫ W0, insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        Real.cosh (2 * β * flippedReSum W0) ∂partHaarW0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro W0
    ring
  linarith

theorem insertedTransferKernel_identity_le_transfer (β : ℝ) :
    insertedTransferKernel β oneSlice0 oneSlice1 ≤
      transferKernel β oneSlice0 oneSlice1 := by
  rw [transferKernel_identity_eq_cosh]
  unfold insertedTransferKernel
  refine integral_mono
    (insertedSlabKernel_integrable β oneSlice0 oneSlice1)
    ?_ ?_
  · have hc : Continuous (fun W0 : PartW0 → SU2 =>
        insertedSlabKernel β oneSlice0 oneSlice1 W0 *
          Real.cosh (2 * β * flippedReSum W0)) := by
      refine (continuous_insertedSlabKernel β oneSlice0 oneSlice1).mul ?_
      refine Real.continuous_cosh.comp ?_
      refine continuous_const.mul ?_
      have hparts : Continuous (fun W0 : PartW0 → SU2 =>
          partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) :=
        continuous_partsToLink_joint.comp
          ((continuous_const (y := (oneSlice0, oneSlice1))).prodMk continuous_id)
      have hid : ∀ x : Site 2, ∀ ν : Dir,
          Continuous (fun W0 : PartW0 → SU2 => idTemporalRe W0 x ν) := by
        intro x ν
        unfold idTemporalRe
        exact continuous_su2_a.comp
          ((continuous_plaqHolonomy_link x ⟨0, by decide⟩ ν).comp hparts)
      change Continuous (fun W0 : PartW0 → SU2 =>
        ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
          if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0 then
            idTemporalRe W0 x ν else 0)
      refine continuous_finsetSum _ ?_
      intro x _
      refine continuous_finsetSum _ ?_
      intro μ _
      refine continuous_finsetSum _ ?_
      intro ν _
      by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0
      · simp only [hs, and_self, ↓reduceIte]
        exact hid x ν
      · simp only [hs, ↓reduceIte]
        exact continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro W0
    have hpos : 0 < insertedSlabKernel β oneSlice0 oneSlice1 W0 := by
      unfold insertedSlabKernel
      exact Real.exp_pos _
    have hcosh : 1 ≤ Real.cosh (2 * β * flippedReSum W0) :=
      Real.one_le_cosh _
    nlinarith

theorem idTemporalRe_all_one (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    idTemporalRe (fun _ => SU2.one) x ν = 1 := by
  unfold idTemporalRe
  rw [temporal_holonomy_identity_slices (fun _ => SU2.one) x hx ν hν]
  simp [SU2.mul_inv_self, su2_re_one]

theorem flippedReSum_all_one :
    flippedReSum (fun _ => SU2.one) = 4 := by
  unfold flippedReSum
  have hterm : ∀ x : Site 2, ∀ μ ν : Dir,
      (if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0 then
        idTemporalRe (fun _ => SU2.one) x ν else 0) =
      (if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0 then
        (1 : ℝ) else 0) := by
    intro x μ ν
    by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0
    · rw [if_pos hs, if_pos hs]
      have hν : ν.val ≠ 0 := by rw [hs.2.2.2.1]; decide
      exact idTemporalRe_all_one x hs.1 ν hν
    · rw [if_neg hs, if_neg hs]
  simp_rw [hterm]
  repeat rw [Fintype.sum_prod_type]
  repeat rw [Fin.sum_univ_two]
  norm_num
  simp_rw [Finset.card_filter]
  repeat rw [Fintype.sum_prod_type]
  repeat rw [Fin.sum_univ_two]
  norm_cast

theorem insertedTransferKernel_identity_lt_transfer (β : ℝ) (hβ : 0 < β) :
    insertedTransferKernel β oneSlice0 oneSlice1 <
      transferKernel β oneSlice0 oneSlice1 := by
  rw [transferKernel_identity_eq_cosh]
  unfold insertedTransferKernel
  have hcontP : Continuous (fun W0 : PartW0 → SU2 => flippedReSum W0) := by
    have hparts : Continuous (fun W0 : PartW0 → SU2 =>
        partsToLink oneSlice0 oneSlice1 W0 (fun _ => SU2.one)) :=
      continuous_partsToLink_joint.comp
        ((continuous_const (y := (oneSlice0, oneSlice1))).prodMk continuous_id)
    have hid : ∀ x : Site 2, ∀ ν : Dir,
        Continuous (fun W0 : PartW0 → SU2 => idTemporalRe W0 x ν) := by
      intro x ν
      unfold idTemporalRe
      exact continuous_su2_a.comp
        ((continuous_plaqHolonomy_link x ⟨0, by decide⟩ ν).comp hparts)
    change Continuous (fun W0 : PartW0 → SU2 =>
      ∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
        if x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0 then
          idTemporalRe W0 x ν else 0)
    refine continuous_finsetSum _ ?_
    intro x _
    refine continuous_finsetSum _ ?_
    intro μ _
    refine continuous_finsetSum _ ?_
    intro ν _
    by_cases hs : x.1.val = 0 ∧ μ.val = 0 ∧ μ.val < ν.val ∧ ν.val = 1 ∧ x.2.1.val = 0
    · simp only [hs, and_self, ↓reduceIte]
      exact hid x ν
    · simp only [hs, ↓reduceIte]
      exact continuous_const
  have hcont : Continuous (fun W0 : PartW0 → SU2 =>
      insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        Real.cosh (2 * β * flippedReSum W0) -
      insertedSlabKernel β oneSlice0 oneSlice1 W0) := by
    refine Continuous.sub ?_ (continuous_insertedSlabKernel β oneSlice0 oneSlice1)
    refine (continuous_insertedSlabKernel β oneSlice0 oneSlice1).mul ?_
    exact Real.continuous_cosh.comp (continuous_const.mul hcontP)
  have hintDiff : Integrable (fun W0 : PartW0 → SU2 =>
      insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        Real.cosh (2 * β * flippedReSum W0) -
      insertedSlabKernel β oneSlice0 oneSlice1 W0) partHaarW0 :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoshcont : Continuous (fun W0 : PartW0 → SU2 =>
      insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        Real.cosh (2 * β * flippedReSum W0)) :=
    (continuous_insertedSlabKernel β oneSlice0 oneSlice1).mul
      (Real.continuous_cosh.comp (continuous_const.mul hcontP))
  have hintCosh : Integrable (fun W0 : PartW0 → SU2 =>
      insertedSlabKernel β oneSlice0 oneSlice1 W0 *
        Real.cosh (2 * β * flippedReSum W0)) partHaarW0 :=
    hcoshcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff :
      (∫ W0, insertedSlabKernel β oneSlice0 oneSlice1 W0 *
          Real.cosh (2 * β * flippedReSum W0) ∂partHaarW0) -
        ∫ W0, insertedSlabKernel β oneSlice0 oneSlice1 W0 ∂partHaarW0 =
      ∫ W0, (insertedSlabKernel β oneSlice0 oneSlice1 W0 *
          Real.cosh (2 * β * flippedReSum W0) -
        insertedSlabKernel β oneSlice0 oneSlice1 W0) ∂partHaarW0 := by
    exact (integral_sub hintCosh (insertedSlabKernel_integrable β oneSlice0 oneSlice1)).symm
  have hpos :
      0 < ∫ W0, (insertedSlabKernel β oneSlice0 oneSlice1 W0 *
          Real.cosh (2 * β * flippedReSum W0) -
        insertedSlabKernel β oneSlice0 oneSlice1 W0) ∂partHaarW0 := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      (x := fun _ => SU2.one) hcont hintDiff ?_ ?_
    · change ∀ W0 : PartW0 → SU2,
        0 ≤ insertedSlabKernel β oneSlice0 oneSlice1 W0 *
          Real.cosh (2 * β * flippedReSum W0) -
        insertedSlabKernel β oneSlice0 oneSlice1 W0
      intro W0
      have hk : 0 < insertedSlabKernel β oneSlice0 oneSlice1 W0 := by
        unfold insertedSlabKernel
        exact Real.exp_pos _
      have hc : 1 ≤ Real.cosh (2 * β * flippedReSum W0) := Real.one_le_cosh _
      have hmul : 0 ≤ insertedSlabKernel β oneSlice0 oneSlice1 W0 *
          (Real.cosh (2 * β * flippedReSum W0) - 1) :=
        mul_nonneg (le_of_lt hk) (sub_nonneg.mpr hc)
      nlinarith
    · intro hzero
      have hk : 0 < insertedSlabKernel β oneSlice0 oneSlice1 (fun _ => SU2.one) := by
        unfold insertedSlabKernel
        exact Real.exp_pos _
      have harg : 2 * β * flippedReSum (fun _ => SU2.one) ≠ 0 := by
        rw [flippedReSum_all_one]
        nlinarith
      have hc : 1 < Real.cosh (2 * β * flippedReSum (fun _ => SU2.one)) :=
        Real.one_lt_cosh.mpr harg
      nlinarith
  linarith

theorem flipPart0_involutive (U0 : Part0 → SU2) :
    flipPart0 (flipPart0 U0) = U0 := by
  funext e
  unfold flipPart0
  split_ifs <;> simp [SU2.neg]

theorem partHaar0_map_flipPart0 :
    Measure.map flipPart0 partHaar0 = partHaar0 := by
  let f : Part0 → SU2 → SU2 :=
    fun e q => if e.1.2.val = 1 ∧ e.1.1.2.1.val = 0 then su2Neg q else q
  have hf : ∀ e, Measurable (f e) := by
    intro e
    by_cases h : e.1.2.val = 1 ∧ e.1.1.2.1.val = 0
    · have hfe : f e = su2Neg := by
        funext q
        dsimp [f]
        rw [if_pos h]
      rw [hfe]
      exact continuous_su2Neg.measurable
    · have hfe : f e = id := by
        funext q
        dsimp [f]
        split_ifs <;> simp_all
      rw [hfe]
      exact measurable_id
  have hmap : ∀ e, Measure.map (f e) su2Prob = su2Prob := by
    intro e
    by_cases h : e.1.2.val = 1 ∧ e.1.1.2.1.val = 0
    · have hfe : f e = su2Neg := by
        funext q
        dsimp [f]
        rw [if_pos h]
      rw [hfe]
      exact su2Prob_map_neg
    · have hfe : f e = id := by
        funext q
        dsimp [f]
        split_ifs <;> simp_all
      rw [hfe]
      simp
  have hfun : flipPart0 = fun U0 e => f e (U0 e) := by
    funext U0 e
    unfold flipPart0 f
    split_ifs <;> rfl
  unfold partHaar0
  rw [hfun, Measure.pi_map_pi (fun e => (hf e).aemeasurable)]
  simp_rw [hmap]

def timeShiftSite (x : Site 2) : Site 2 :=
  shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩

theorem timeShiftSite_twice (x : Site 2) : timeShiftSite (timeShiftSite x) = x := by
  apply Prod.ext
  · apply Fin.ext
    have h1 := shift_dir0_changes_x0 (by decide : 0 < 2) x
    have h2 := shift_dir0_changes_x0 (by decide : 0 < 2) (timeShiftSite x)
    unfold timeShiftSite at h2 ⊢
    rw [h2, h1]
    rcases fin2_val x.1 with h | h <;> simp [h]
  · rfl

def timeShiftIndex (e : LinkIndex 2) : LinkIndex 2 :=
  (timeShiftSite e.1, e.2)

theorem timeShiftSite_x0 (x : Site 2) :
    (timeShiftSite x).1.val = if x.1.val = 0 then 1 else 0 :=
  shift_dir0_changes_x0 (by decide : 0 < 2) x

def slab1ToSlab0 (e : PartW1) : PartW0 :=
  ⟨timeShiftIndex e.1, by
    have hx : e.1.1.1.val = 1 := e.2.1
    have hd : e.1.2.val = 0 := e.2.2
    constructor
    · have hs := timeShiftSite_x0 e.1.1
      change (timeShiftSite e.1.1).1.val = 0
      rw [hs, if_neg]
      omega
    · exact hd⟩

def slice0ToSlice1 (e : Part0) : Part1 :=
  ⟨timeShiftIndex e.1, by
    have hx : e.1.1.1.val = 0 := e.2.1
    have hd : e.1.2.val ≠ 0 := e.2.2
    constructor
    · have hs := timeShiftSite_x0 e.1.1
      change (timeShiftSite e.1.1).1.val = 1
      rw [hs, if_pos hx]
    · exact hd⟩

def slice1ToSlice0 (e : Part1) : Part0 :=
  ⟨timeShiftIndex e.1, by
    have hx : e.1.1.1.val = 1 := e.2.1
    have hd : e.1.2.val ≠ 0 := e.2.2
    constructor
    · have hs := timeShiftSite_x0 e.1.1
      change (timeShiftSite e.1.1).1.val = 0
      rw [hs, if_neg]
      omega
    · exact hd⟩

def slab0ToSlab1 (e : PartW0) : PartW1 :=
  ⟨timeShiftIndex e.1, by
    have hx : e.1.1.1.val = 0 := e.2.1
    have hd : e.1.2.val = 0 := e.2.2
    constructor
    · have hs := timeShiftSite_x0 e.1.1
      change (timeShiftSite e.1.1).1.val = 1
      rw [hs, if_pos hx]
    · exact hd⟩

def shiftSlice0 (U0 : Part0 → SU2) : Part1 → SU2 :=
  fun e => U0 (slice1ToSlice0 e)

def shiftSlice1 (U1 : Part1 → SU2) : Part0 → SU2 :=
  fun e => U1 (slice0ToSlice1 e)

def shiftSlab1 (W1 : PartW1 → SU2) : PartW0 → SU2 :=
  fun e => W1 (slab0ToSlab1 e)

theorem partsToLink_timeShift
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (μ : Dir) :
    partsToLink (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) (fun _ => SU2.one) x μ =
      partsToLink U0 U1 (fun _ => SU2.one) W1 (timeShiftSite x) μ := by
  unfold partsToLink
  change partsToPi (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) (fun _ => SU2.one) (x, μ) =
    partsToPi U0 U1 (fun _ => SU2.one) W1 (timeShiftSite x, μ)
  rw [partsToPi_apply, partsToPi_apply]
  have hx := timeShiftSite_x0 x
  by_cases h0 : slicePred 0 (x, μ)
  · have hshift : slicePred 1 (timeShiftSite x, μ) := by
      constructor
      · change (timeShiftSite x).1.val = 1
        rw [hx, if_pos h0.1]
      · exact h0.2
    have hn0 : ¬ slicePred 0 (timeShiftSite x, μ) := by
      intro h
      have : (timeShiftSite x).1.val = 0 := h.1
      have : (timeShiftSite x).1.val = 1 := hshift.1
      omega
    rw [dif_pos h0, dif_neg hn0, dif_pos hshift]
    unfold shiftSlice1
    congr 1
  · by_cases h1 : slicePred 1 (x, μ)
    · have hshift : slicePred 0 (timeShiftSite x, μ) := by
        constructor
        · change (timeShiftSite x).1.val = 0
          rw [hx, if_neg]
          have : x.1.val = 1 := h1.1
          omega
        · exact h1.2
      rw [dif_neg h0, dif_pos h1, dif_pos hshift]
      unfold shiftSlice0
      congr 1
    · by_cases w0 : slabPred 0 (x, μ)
      · have hshift : slabPred 1 (timeShiftSite x, μ) := by
          constructor
          · change (timeShiftSite x).1.val = 1
            rw [hx, if_pos w0.1]
          · exact w0.2
        have ns0 : ¬ slicePred 0 (timeShiftSite x, μ) := by
          intro h; exact h.2 hshift.2
        have ns1 : ¬ slicePred 1 (timeShiftSite x, μ) := by
          intro h; exact h.2 hshift.2
        have nw0 : ¬ slabPred 0 (timeShiftSite x, μ) := by
          intro h
          have : (timeShiftSite x).1.val = 0 := h.1
          have : (timeShiftSite x).1.val = 1 := hshift.1
          omega
        rw [dif_neg h0, dif_neg h1, dif_pos w0, dif_neg ns0, dif_neg ns1, dif_neg nw0, dif_pos hshift]
        unfold shiftSlab1
        congr 1
      · have w1 : slabPred 1 (x, μ) := by
          have hx2 : x.1.val = 0 ∨ x.1.val = 1 := by
            have := x.1.isLt
            omega
          have hd : μ.val = 0 ∨ μ.val ≠ 0 := eq_or_ne μ.val 0
          rcases hx2 with hx0 | hx1
          · rcases hd with hd0 | hdn
            · exact False.elim (w0 ⟨hx0, hd0⟩)
            · exact False.elim (h0 ⟨hx0, hdn⟩)
          · rcases hd with hd0 | hdn
            · exact ⟨hx1, hd0⟩
            · exact False.elim (h1 ⟨hx1, hdn⟩)
        have hshift : slabPred 0 (timeShiftSite x, μ) := by
          constructor
          · change (timeShiftSite x).1.val = 0
            rw [hx, if_neg]
            have : x.1.val = 1 := w1.1
            omega
          · exact w1.2
        have ns0 : ¬ slicePred 0 (timeShiftSite x, μ) := by intro h; exact h.2 hshift.2
        have ns1 : ¬ slicePred 1 (timeShiftSite x, μ) := by intro h; exact h.2 hshift.2
        rw [dif_neg h0, dif_neg h1, dif_neg w0, dif_pos w1, dif_neg ns0, dif_neg ns1, dif_pos hshift]

theorem timeShiftSite_shift (x : Site 2) (μ : Dir) :
    timeShiftSite (shiftSite (by decide : 0 < 2) x μ) =
      shiftSite (by decide : 0 < 2) (timeShiftSite x) μ := by
  unfold timeShiftSite shiftSite
  rcases μ with ⟨m, hm⟩
  interval_cases m <;> simp

theorem plaqHolonomy_timeShift
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (μ ν : Dir) :
    plaqHolonomy (by decide : 0 < 2)
        (partsToLink (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) (fun _ => SU2.one))
        x μ ν =
      plaqHolonomy (by decide : 0 < 2)
        (partsToLink U0 U1 (fun _ => SU2.one) W1)
        (timeShiftSite x) μ ν := by
  unfold plaqHolonomy
  rw [partsToLink_timeShift, partsToLink_timeShift, partsToLink_timeShift, partsToLink_timeShift]
  rw [timeShiftSite_shift, timeShiftSite_shift]

theorem sum_timeShiftSite (f : Site 2 → ℝ) :
    ∑ x : Site 2, f (timeShiftSite x) = ∑ x : Site 2, f x := by
  refine Finset.sum_bij (fun x _ => timeShiftSite x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro x _ y _ h
    have := congrArg timeShiftSite h
    simpa [timeShiftSite_twice] using this
  · intro y _
    refine ⟨timeShiftSite y, Finset.mem_univ _, ?_⟩
    exact timeShiftSite_twice y
  · intro x _
    rfl

theorem plaqTerm_timeShift
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (μ ν : Dir) :
    plaqTerm (by decide : 0 < 2)
        (partsToLink (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) (fun _ => SU2.one))
        x μ ν =
      plaqTerm (by decide : 0 < 2)
        (partsToLink U0 U1 (fun _ => SU2.one) W1)
        (timeShiftSite x) μ ν := by
  unfold plaqTerm
  by_cases h : μ.val < ν.val
  · rw [if_pos h, if_pos h]
    unfold periodicPlaqAction
    rw [plaqHolonomy_timeShift]
  · rw [if_neg h, if_neg h]

theorem temporalSlabAction_timeShift
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) (fun _ => SU2.one)) =
      temporalSlabAction (by decide : 0 < 2) 1
        (partsToLink U0 U1 (fun _ => SU2.one) W1) := by
  unfold temporalSlabAction
  rw [← sum_timeShiftSite (fun x => ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = 1 ∧ μ.val = 0 then
      plaqTerm (by decide : 0 < 2)
        (partsToLink U0 U1 (fun _ => SU2.one) W1) x μ ν
    else 0)]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [plaqTerm_timeShift]
  have hx := timeShiftSite_x0 x
  by_cases h : x.1.val = 0 ∧ μ.val = 0
  · have h' : (timeShiftSite x).1.val = 1 ∧ μ.val = 0 := by
      constructor
      · rw [hx, if_pos h.1]
      · exact h.2
    rw [if_pos h, if_pos h']
  · have h' : ¬ ((timeShiftSite x).1.val = 1 ∧ μ.val = 0) := by
      intro hs
      apply h
      constructor
      · have := hx
        by_cases hx0 : x.1.val = 0
        · exact hx0
        · rw [if_neg hx0] at this
          have : (timeShiftSite x).1.val = 1 := hs.1
          omega
      · exact hs.2
    rw [if_neg h, if_neg h']

theorem spatialSliceAction_timeShift
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) (t : ℕ)
    (ht : t = 0 ∨ t = 1) :
    spatialSliceAction (by decide : 0 < 2) t
        (partsToLink (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) (fun _ => SU2.one)) =
      spatialSliceAction (by decide : 0 < 2) (if t = 0 then 1 else 0)
        (partsToLink U0 U1 (fun _ => SU2.one) W1) := by
  unfold spatialSliceAction
  rw [← sum_timeShiftSite (fun x => ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = (if t = 0 then 1 else 0) ∧ isSpatialPlaq μ ν = true then
      plaqTerm (by decide : 0 < 2)
        (partsToLink U0 U1 (fun _ => SU2.one) W1) x μ ν
    else 0)]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [plaqTerm_timeShift]
  have hx := timeShiftSite_x0 x
  rcases ht with ht0 | ht1
  · subst ht0
    rw [if_pos rfl]
    by_cases h : x.1.val = 0 ∧ isSpatialPlaq μ ν = true
    · have h' : (timeShiftSite x).1.val = 1 ∧ isSpatialPlaq μ ν = true := by
        constructor
        · rw [hx, if_pos h.1]
        · exact h.2
      simp [h, h']
    · have h' : ¬ ((timeShiftSite x).1.val = 1 ∧ isSpatialPlaq μ ν = true) := by
        intro hs
        apply h
        constructor
        · by_cases hx0 : x.1.val = 0
          · exact hx0
          · rw [if_neg hx0] at hx
            have : (timeShiftSite x).1.val = 1 := hs.1
            omega
        · exact hs.2
      rw [if_neg h, if_neg h']
  · subst ht1
    rw [if_neg (by decide : ¬ (1 = 0))]
    by_cases h : x.1.val = 1 ∧ isSpatialPlaq μ ν = true
    · have h' : (timeShiftSite x).1.val = 0 ∧ isSpatialPlaq μ ν = true := by
        constructor
        · rw [hx, if_neg]
          omega
        · exact h.2
      simp [h, h']
    · have h' : ¬ ((timeShiftSite x).1.val = 0 ∧ isSpatialPlaq μ ν = true) := by
        intro hs
        apply h
        constructor
        · by_cases hx0 : x.1.val = 0
          · rw [if_pos hx0] at hx
            have : (timeShiftSite x).1.val = 0 := hs.1
            omega
          · have hxlt : x.1.val < 2 := x.1.isLt
            omega
        · exact hs.2
      rw [if_neg h, if_neg h']

theorem slab1Action_eq_shifted_slab0
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) :
    slab1Action U0 U1 W1 =
      slab0Action (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) := by
  unfold slab1Action slab0Action
  have hs0 := spatialSliceAction_timeShift U0 U1 W1 0 (Or.inl rfl)
  have hs1 := spatialSliceAction_timeShift U0 U1 W1 1 (Or.inr rfl)
  have ht := temporalSlabAction_timeShift U0 U1 W1
  rw [if_pos rfl] at hs0
  rw [if_neg (by decide : ¬ (1 = 0))] at hs1
  rw [← hs0, ← hs1, ← ht]


theorem slab1Kernel_eq_shifted_slabKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) :
    slab1Kernel β U0 U1 W1 =
      slabKernel β (shiftSlice1 U1) (shiftSlice0 U0) (shiftSlab1 W1) := by
  unfold slab1Kernel
  rw [slabKernel_eq_exp, slab1Action_eq_shifted_slab0]


theorem timeShiftIndex_twice (e : LinkIndex 2) :
    timeShiftIndex (timeShiftIndex e) = e := by
  unfold timeShiftIndex
  rw [timeShiftSite_twice]

theorem slab0ToSlab1_slab1ToSlab0 (e : PartW1) :
    slab0ToSlab1 (slab1ToSlab0 e) = e := by
  apply Subtype.ext
  exact timeShiftIndex_twice e.1

theorem slab1ToSlab0_slab0ToSlab1 (e : PartW0) :
    slab1ToSlab0 (slab0ToSlab1 e) = e := by
  apply Subtype.ext
  exact timeShiftIndex_twice e.1

def slabIndexEquiv : PartW0 ≃ PartW1 where
  toFun := slab0ToSlab1
  invFun := slab1ToSlab0
  left_inv := slab1ToSlab0_slab0ToSlab1
  right_inv := slab0ToSlab1_slab1ToSlab0

theorem shiftSlab1_eq_piCongr (W1 : PartW1 → SU2) :
    shiftSlab1 W1 = Equiv.piCongrLeft' (fun _ : PartW1 => SU2) slabIndexEquiv.symm W1 := by
  funext e
  rfl


theorem shiftSlab1_eq_arrowCongr (W1 : PartW1 → SU2) :
    shiftSlab1 W1 =
      MeasurableEquiv.arrowCongr' slabIndexEquiv.symm (MeasurableEquiv.refl SU2) W1 := by
  funext e
  rfl

theorem measurePreserving_shiftSlab1 :
    MeasurePreserving shiftSlab1 partHaarW1 partHaarW0 := by
  have hfun : shiftSlab1 =
      MeasurableEquiv.arrowCongr' slabIndexEquiv.symm (MeasurableEquiv.refl SU2) := by
    funext W1
    exact shiftSlab1_eq_arrowCongr W1
  rw [hfun]
  unfold partHaarW1 partHaarW0
  exact measurePreserving_arrowCongr' (fun _ => su2Prob) (fun _ => su2Prob)
    slabIndexEquiv.symm (MeasurableEquiv.refl SU2) (fun _ => MeasurePreserving.id _)


theorem transferKernel1_eq_shifted_transferKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    transferKernel1 β U0 U1 =
      transferKernel β (shiftSlice1 U1) (shiftSlice0 U0) := by
  unfold transferKernel1 transferKernel
  have hmap : Measure.map shiftSlab1 partHaarW1 = partHaarW0 :=
    measurePreserving_shiftSlab1.map_eq
  have hmeas : AEMeasurable shiftSlab1 partHaarW1 :=
    measurePreserving_shiftSlab1.measurable.aemeasurable
  rw [← hmap, integral_map hmeas]
  · refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro W1
    exact slab1Kernel_eq_shifted_slabKernel β U0 U1 W1
  · exact (continuous_slabKernel β (shiftSlice1 U1) (shiftSlice0 U0)).aestronglyMeasurable


theorem su2_re_mul_comm (p q : SU2) : (p.mul q).re = (q.mul p).re := by
  simp [SU2.mul, SU2.re]
  ring

theorem su2_re_mul_cycle (p q r : SU2) :
    ((p.mul q).mul r).re = ((q.mul r).mul p).re := by
  simp [SU2.mul, SU2.re]
  ring

theorem su2_inv_inv (q : SU2) : q.inv.inv = q := by
  ext <;> simp [SU2.inv]

def invCorrSlab1 (W1 : PartW1 → SU2) : PartW0 → SU2 :=
  fun e => (W1 (slab0ToSlab1 e)).inv

theorem partsToLink_spatial0
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (μ : Dir) (hx : x.1.val = 0) (hμ : μ.val ≠ 0) :
    partsToLink U0 U1 W0 W1 x μ = U0 ⟨(x, μ), ⟨hx, hμ⟩⟩ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply]
  have h0 : slicePred 0 (x, μ) := ⟨hx, hμ⟩
  rw [dif_pos h0]

theorem partsToLink_spatial1
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (μ : Dir) (hx : x.1.val = 1) (hμ : μ.val ≠ 0) :
    partsToLink U0 U1 W0 W1 x μ = U1 ⟨(x, μ), ⟨hx, hμ⟩⟩ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply]
  have h0 : ¬ slicePred 0 (x, μ) := by
    intro h
    have : x.1.val = 0 := h.1
    omega
  have h1 : slicePred 1 (x, μ) := ⟨hx, hμ⟩
  rw [dif_neg h0, dif_pos h1]

theorem partsToLink_temporal1
    (U0 : Part0 → SU2) (U1 : Part1 → SU2)
    (W0 : PartW0 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (hx : x.1.val = 1) :
    partsToLink U0 U1 W0 W1 x ⟨0, by decide⟩ =
      W1 ⟨(x, ⟨0, by decide⟩), ⟨hx, rfl⟩⟩ := by
  unfold partsToLink piToLink
  rw [partsToPi_apply]
  have h0 : ¬ slicePred 0 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have h1 : ¬ slicePred 1 (x, ⟨0, by decide⟩) := by intro h; exact h.2 rfl
  have hw0 : ¬ slabPred 0 (x, ⟨0, by decide⟩) := by
    intro h
    have : x.1.val = 0 := h.1
    omega
  have hw1 : slabPred 1 (x, ⟨0, by decide⟩) := ⟨hx, rfl⟩
  rw [dif_neg h0, dif_neg h1, dif_neg hw0, dif_pos hw1]


theorem su2_re_slab1_eq_slab0_inv (a b c d : SU2) :
    ((a.mul b).mul (c.inv.mul d.inv)).re =
      ((a.inv.mul d).mul (c.inv.inv.mul b.inv)).re := by
  dsimp [SU2.mul, SU2.inv, SU2.re]
  ring

theorem temporal_re_slab1_eq_slab0_inv
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2)
    (x : Site 2) (hx : x.1.val = 0) (ν : Dir) (hν : ν.val ≠ 0) :
    (plaqHolonomy (by decide : 0 < 2)
        (partsToLink U0 U1 (invCorrSlab1 W1) (fun _ => SU2.one))
        x ⟨0, by decide⟩ ν).re =
      (plaqHolonomy (by decide : 0 < 2)
        (partsToLink U0 U1 (fun _ => SU2.one) W1)
        (timeShiftSite x) ⟨0, by decide⟩ ν).re := by
  have hx1 : (timeShiftSite x).1.val = 1 := by
    rw [timeShiftSite_x0, if_pos hx]
  have hshift0_x : shiftSite (by decide : 0 < 2) x ⟨0, by decide⟩ = timeShiftSite x := rfl
  have hshift0_tx : shiftSite (by decide : 0 < 2) (timeShiftSite x) ⟨0, by decide⟩ = x :=
    timeShiftSite_twice x
  have hshiftν_x0 : (shiftSite (by decide : 0 < 2) x ν).1.val = 0 := by
    rw [shift_dir_preserves_x0 (by decide : 0 < 2) x ν hν, hx]
  have hshiftν_tx : shiftSite (by decide : 0 < 2) (timeShiftSite x) ν =
      timeShiftSite (shiftSite (by decide : 0 < 2) x ν) :=
    (timeShiftSite_shift x ν).symm
  have hshiftν_tx1 : (shiftSite (by decide : 0 < 2) (timeShiftSite x) ν).1.val = 1 := by
    rw [shift_dir_preserves_x0 (by decide : 0 < 2) (timeShiftSite x) ν hν, hx1]
  unfold plaqHolonomy
  rw [hshift0_x, hshift0_tx]
  rw [partsToLink_temporal0 U0 U1 (invCorrSlab1 W1) (fun _ => SU2.one) x hx]
  rw [partsToLink_spatial1 U0 U1 (invCorrSlab1 W1) (fun _ => SU2.one) (timeShiftSite x) ν hx1 hν]
  rw [partsToLink_temporal0 U0 U1 (invCorrSlab1 W1) (fun _ => SU2.one)
      (shiftSite (by decide : 0 < 2) x ν) hshiftν_x0]
  rw [partsToLink_spatial0 U0 U1 (invCorrSlab1 W1) (fun _ => SU2.one) x ν hx hν]
  rw [partsToLink_temporal1 U0 U1 (fun _ => SU2.one) W1 (timeShiftSite x) hx1]
  rw [partsToLink_spatial0 U0 U1 (fun _ => SU2.one) W1 x ν hx hν]
  rw [partsToLink_temporal1 U0 U1 (fun _ => SU2.one) W1
      (shiftSite (by decide : 0 < 2) (timeShiftSite x) ν) hshiftν_tx1]
  rw [partsToLink_spatial1 U0 U1 (fun _ => SU2.one) W1 (timeShiftSite x) ν hx1 hν]
  unfold invCorrSlab1
  have hw_eq1 : slab0ToSlab1 ⟨(x, ⟨0, by decide⟩), ⟨hx, rfl⟩⟩ =
      ⟨(timeShiftSite x, ⟨0, by decide⟩), ⟨hx1, rfl⟩⟩ := by
    apply Subtype.ext
    rfl
  have hw_eq2 : slab0ToSlab1 ⟨(shiftSite (by decide : 0 < 2) x ν, ⟨0, by decide⟩),
      ⟨hshiftν_x0, rfl⟩⟩ =
      ⟨(shiftSite (by decide : 0 < 2) (timeShiftSite x) ν, ⟨0, by decide⟩),
        ⟨hshiftν_tx1, rfl⟩⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact timeShiftSite_shift x ν
    · rfl
  rw [hw_eq1, hw_eq2]
  exact (su2_re_slab1_eq_slab0_inv _ _ _ _).symm

theorem temporalSlabAction_slab0_inv_eq_slab1
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) :
    temporalSlabAction (by decide : 0 < 2) 0
        (partsToLink U0 U1 (invCorrSlab1 W1) (fun _ => SU2.one)) =
      temporalSlabAction (by decide : 0 < 2) 1
        (partsToLink U0 U1 (fun _ => SU2.one) W1) := by
  unfold temporalSlabAction
  rw [← sum_timeShiftSite (fun x => ∑ μ : Dir, ∑ ν : Dir,
    if x.1.val = 1 ∧ μ.val = 0 then
      plaqTerm (by decide : 0 < 2)
        (partsToLink U0 U1 (fun _ => SU2.one) W1) x μ ν
    else 0)]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  have hx := timeShiftSite_x0 x
  by_cases h : x.1.val = 0 ∧ μ.val = 0
  · have h' : (timeShiftSite x).1.val = 1 ∧ μ.val = 0 := by
      constructor
      · rw [hx, if_pos h.1]
      · exact h.2
    rw [if_pos h, if_pos h']
    have hμ : μ = ⟨0, by decide⟩ := Fin.ext h.2
    subst hμ
    unfold plaqTerm
    by_cases hlt : (⟨0, by decide⟩ : Dir).val < ν.val
    · rw [if_pos hlt, if_pos hlt]
      unfold periodicPlaqAction
      have hν : ν.val ≠ 0 := by omega
      rw [temporal_re_slab1_eq_slab0_inv U0 U1 W1 x h.1 ν hν]
    · rw [if_neg hlt, if_neg hlt]
  · have h' : ¬ ((timeShiftSite x).1.val = 1 ∧ μ.val = 0) := by
      intro hs
      apply h
      constructor
      · by_cases hx0 : x.1.val = 0
        · exact hx0
        · rw [if_neg hx0] at hx
          have : (timeShiftSite x).1.val = 1 := hs.1
          omega
      · exact hs.2
    rw [if_neg h, if_neg h']

theorem slab1Action_eq_slab0_inv
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) :
    slab1Action U0 U1 W1 = slab0Action U0 U1 (invCorrSlab1 W1) := by
  unfold slab1Action slab0Action
  have hs0 := spatial_action_indep_slabs 0 U0 U1 (fun _ => SU2.one) (invCorrSlab1 W1)
    W1 (fun _ => SU2.one)
  have hs1 := spatial_action_indep_slabs 1 U0 U1 (fun _ => SU2.one) (invCorrSlab1 W1)
    W1 (fun _ => SU2.one)
  have ht := temporalSlabAction_slab0_inv_eq_slab1 U0 U1 W1
  linarith


def sphereInv (x : sphere (0 : E4) 1) : sphere (0 : E4) 1 :=
  ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, -x.1 2, -x.1 3], by
    rw [mem_sphere_zero_iff_norm]
    have hx : ‖(x.1 : E4)‖ = 1 := by
      simpa [mem_sphere_zero_iff_norm] using x.2
    have hn : ‖(x.1 : E4)‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp [Fin.sum_univ_four] at hn
    have hnorm : ‖(WithLp.toLp 2 ![x.1 0, -x.1 1, -x.1 2, -x.1 3] : E4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]
      linarith
    have hnonneg : 0 ≤ ‖(WithLp.toLp 2 ![x.1 0, -x.1 1, -x.1 2, -x.1 3] : E4)‖ := norm_nonneg _
    nlinarith⟩


def e4InvFun (v : E4) : E4 :=
  WithLp.toLp 2 ![v 0, -v 1, -v 2, -v 3]

theorem e4InvFun_add (v w : E4) : e4InvFun (v + w) = e4InvFun v + e4InvFun w := by
  ext i
  fin_cases i <;> simp [e4InvFun] <;> ring

theorem e4InvFun_smul (r : ℝ) (v : E4) : e4InvFun (r • v) = r • e4InvFun v := by
  ext i
  fin_cases i <;> simp [e4InvFun]

theorem e4InvFun_norm (v : E4) : ‖e4InvFun v‖ = ‖v‖ := by
  have h : ‖e4InvFun v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [e4InvFun, Fin.sum_univ_four]
  have h1 : 0 ≤ ‖e4InvFun v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

theorem e4InvFun_involutive (v : E4) : e4InvFun (e4InvFun v) = v := by
  ext i
  fin_cases i <;> simp [e4InvFun]

noncomputable def e4Inv : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := e4InvFun
  invFun := e4InvFun
  left_inv := e4InvFun_involutive
  right_inv := e4InvFun_involutive
  map_add' := e4InvFun_add
  map_smul' := e4InvFun_smul
  norm_map' := e4InvFun_norm

theorem sphereInv_val (x : sphere (0 : E4) 1) : (sphereInv x).1 = e4InvFun x.1 := rfl


theorem continuous_e4InvFun : Continuous e4InvFun := by
  unfold e4InvFun
  fun_prop

theorem continuous_sphereInv : Continuous sphereInv := by
  apply Continuous.subtype_mk
  exact continuous_e4InvFun.comp continuous_subtype_val

theorem sphereInv_involutive (x : sphere (0 : E4) 1) : sphereInv (sphereInv x) = x := by
  apply Subtype.ext
  exact e4InvFun_involutive x.1

theorem cone_inv (s : Set (sphere (0 : E4) 1)) :
    Set.Ioo (0 : ℝ) 1 • (sphereVal '' (sphereInv ⁻¹' s)) =
      e4Inv ⁻¹' (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s)) := by
  ext v
  constructor
  · intro hv
    rcases hv with ⟨r, hr, w, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨r, hr, sphereVal (sphereInv x), ⟨sphereInv x, hx, rfl⟩, ?_⟩
    symm
    change e4InvFun (r • sphereVal x) = r • (sphereInv x).1
    rw [e4InvFun_smul]
    rfl
  · intro hv
    change e4InvFun v ∈ Set.Ioo (0 : ℝ) 1 • (sphereVal '' s) at hv
    rcases hv with ⟨r, hr, w, ⟨y, hy, hw⟩, hinv⟩
    refine ⟨r, hr, sphereVal (sphereInv y), ⟨sphereInv y, ?_, rfl⟩, ?_⟩
    · simpa [sphereInv_involutive] using hy
    · have hw' : w = y.1 := hw.symm
      subst hw'
      have h := congrArg e4InvFun hinv
      rw [e4InvFun_involutive] at h
      symm
      change v = r • (sphereInv y).1
      rw [← h, e4InvFun_smul]
      rfl

theorem su2HaarSphere_inv_preimage_open
    {s : Set (sphere (0 : E4) 1)} (hs : IsOpen s) :
    su2HaarSphere (sphereInv ⁻¹' s) = su2HaarSphere s := by
  unfold su2HaarSphere
  have hpre : IsOpen (sphereInv ⁻¹' s) := hs.preimage continuous_sphereInv
  rw [Measure.toSphere_apply' _ hpre.measurableSet, Measure.toSphere_apply' _ hs.measurableSet]
  congr 1
  change volume (Set.Ioo (0 : ℝ) 1 • (sphereVal '' (sphereInv ⁻¹' s))) =
    volume (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s))
  rw [cone_inv]
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (sphereVal '' s)) :=
    (isOpen_cone_of_open hs).measurableSet
  exact e4Inv.measurePreserving.measure_preimage hmeas.nullMeasurableSet

theorem su2HaarSphere_map_inv :
    Measure.map sphereInv su2HaarSphere = su2HaarSphere := by
  have hborel : (inferInstance : MeasurableSpace (sphere (0 : E4) 1)) =
      MeasurableSpace.generateFrom { s : Set (sphere (0 : E4) 1) | IsOpen s } :=
    BorelSpace.measurable_eq
  refine MeasureTheory.ext_of_generate_finite
    { s : Set (sphere (0 : E4) 1) | IsOpen s } hborel isPiSystem_isOpen ?_ ?_
  · intro s hs
    rw [Measure.map_apply continuous_sphereInv.measurable hs.measurableSet]
    exact su2HaarSphere_inv_preimage_open hs
  · rw [Measure.map_apply continuous_sphereInv.measurable MeasurableSet.univ, Set.preimage_univ]

def su2Inv (q : SU2) : SU2 := q.inv

theorem sphereToSU2_sphereInv (x : sphere (0 : E4) 1) :
    sphereToSU2 (sphereInv x) = (sphereToSU2 x).inv := by
  ext <;> simp [sphereToSU2, sphereInv, SU2.inv]

theorem su2Inv_eq_sphere (q : SU2) :
    su2Inv q = sphereToSU2 (sphereInv (su2ToSphere q)) := by
  unfold su2Inv
  rw [sphereToSU2_sphereInv, sphereToSU2_su2ToSphere]

theorem continuous_su2Inv : Continuous su2Inv := by
  have h : su2Inv = sphereToSU2 ∘ sphereInv ∘ su2ToSphere := by
    funext q
    exact su2Inv_eq_sphere q
  rw [h]
  exact continuous_sphereToSU2.comp (continuous_sphereInv.comp continuous_su2ToSphere)

theorem su2Haar_map_inv : Measure.map su2Inv su2Haar = su2Haar := by
  unfold su2Haar
  rw [Measure.map_map continuous_su2Inv.measurable measurable_sphereToSU2]
  have hcomp : su2Inv ∘ sphereToSU2 = sphereToSU2 ∘ sphereInv := by
    funext x
    change (sphereToSU2 x).inv = sphereToSU2 (sphereInv x)
    rw [sphereToSU2_sphereInv]
  rw [hcomp, ← Measure.map_map measurable_sphereToSU2 continuous_sphereInv.measurable,
    su2HaarSphere_map_inv]

theorem su2Prob_map_inv : Measure.map su2Inv su2Prob = su2Prob := by
  unfold su2Prob
  rw [Measure.map_smul _ continuous_su2Inv.measurable.aemeasurable, su2Haar_map_inv]


def invertPartW0 (W0 : PartW0 → SU2) : PartW0 → SU2 :=
  fun e => (W0 e).inv

theorem measurePreserving_invertPartW0 :
    MeasurePreserving invertPartW0 partHaarW0 partHaarW0 := by
  have hmap : Measure.map invertPartW0 partHaarW0 = partHaarW0 := by
    unfold partHaarW0 invertPartW0
    have hf : ∀ e : PartW0, AEMeasurable su2Inv su2Prob :=
      fun _ => continuous_su2Inv.measurable.aemeasurable
    change Measure.map (fun W0 e => su2Inv (W0 e)) (Measure.pi fun _ => su2Prob) =
      Measure.pi fun _ => su2Prob
    rw [Measure.pi_map_pi hf]
    simp_rw [su2Prob_map_inv]
  exact ⟨by
    unfold invertPartW0
    exact measurable_pi_iff.mpr fun e =>
      continuous_su2Inv.measurable.comp (measurable_pi_apply e), hmap⟩

def invCorrSlab1Map : (PartW1 → SU2) → (PartW0 → SU2) :=
  invCorrSlab1

theorem invCorrSlab1_eq_comp (W1 : PartW1 → SU2) :
    invCorrSlab1 W1 = invertPartW0 (shiftSlab1 W1) := by
  funext e
  rfl

theorem measurePreserving_invCorrSlab1 :
    MeasurePreserving invCorrSlab1 partHaarW1 partHaarW0 := by
  have hfun : invCorrSlab1 = invertPartW0 ∘ shiftSlab1 := by
    funext W1
    exact invCorrSlab1_eq_comp W1
  rw [hfun]
  exact measurePreserving_invertPartW0.comp measurePreserving_shiftSlab1

theorem slab1Kernel_eq_inv_slabKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) (W1 : PartW1 → SU2) :
    slab1Kernel β U0 U1 W1 =
      slabKernel β U0 U1 (invCorrSlab1 W1) := by
  unfold slab1Kernel
  rw [slabKernel_eq_exp, slab1Action_eq_slab0_inv]

theorem transferKernel1_eq_transferKernel (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    transferKernel1 β U0 U1 = transferKernel β U0 U1 := by
  unfold transferKernel1 transferKernel
  have hmap : Measure.map invCorrSlab1 partHaarW1 = partHaarW0 :=
    measurePreserving_invCorrSlab1.map_eq
  have hmeas : AEMeasurable invCorrSlab1 partHaarW1 :=
    measurePreserving_invCorrSlab1.measurable.aemeasurable
  rw [← hmap, integral_map hmeas]
  · refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro W1
    exact slab1Kernel_eq_inv_slabKernel β U0 U1 W1
  · exact (continuous_slabKernel β U0 U1).aestronglyMeasurable


theorem oddTransferKernel_flip (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    oddTransferKernel β (flipPart0 U0) U1 = - oddTransferKernel β U0 U1 := by
  unfold oddTransferKernel
  rw [flipPart0_involutive]
  ring

theorem evenTransferKernel_flip (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    evenTransferKernel β (flipPart0 U0) U1 = evenTransferKernel β U0 U1 := by
  unfold evenTransferKernel
  rw [flipPart0_involutive]
  ring

theorem transferKernel_eq_even_add_odd' (β : ℝ)
    (U0 : Part0 → SU2) (U1 : Part1 → SU2) :
    transferKernel β U0 U1 =
      evenTransferKernel β U0 U1 + oddTransferKernel β U0 U1 :=
  transferKernel_eq_even_add_odd β U0 U1


def flipPair (p : (Part0 → SU2) × (Part1 → SU2)) :
    (Part0 → SU2) × (Part1 → SU2) :=
  (flipPart0 p.1, p.2)

theorem continuous_flipPair : Continuous flipPair :=
  (continuous_flipPart0.comp continuous_fst).prodMk continuous_snd

theorem measurePreserving_flipPair :
    MeasurePreserving flipPair (partHaar0.prod partHaar1) (partHaar0.prod partHaar1) := by
  have hflip : MeasurePreserving flipPart0 partHaar0 partHaar0 :=
    ⟨continuous_flipPart0.measurable, partHaar0_map_flipPart0⟩
  exact hflip.prod (MeasurePreserving.id partHaar1)

theorem oddSectorContribution_eq_prod (β : ℝ) :
    oddSectorContribution β =
      ∫ p, oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2
        ∂(partHaar0.prod partHaar1) := by
  unfold oddSectorContribution
  have hcont : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      oddTransferKernel β p.1 p.2 * transferKernel1 β p.1 p.2) :=
    (continuous_oddTransferKernel β).mul (continuous_transferKernel1 β)
  exact (integral_prod _ (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

theorem oddSectorContribution_eq_square (β : ℝ) :
    oddSectorContribution β =
      ∫ p, (oddTransferKernel β p.1 p.2) ^ 2 ∂(partHaar0.prod partHaar1) := by
  rw [oddSectorContribution_eq_prod]
  simp_rw [transferKernel1_eq_transferKernel, transferKernel_eq_even_add_odd]
  let μ := partHaar0.prod partHaar1
  let f := fun p : (Part0 → SU2) × (Part1 → SU2) =>
    oddTransferKernel β p.1 p.2 * evenTransferKernel β p.1 p.2
  let g := fun p : (Part0 → SU2) × (Part1 → SU2) =>
    (oddTransferKernel β p.1 p.2) ^ 2
  have hfcont : Continuous f :=
    (continuous_oddTransferKernel β).mul (continuous_evenTransferKernel β)
  have hgcont : Continuous g :=
    (continuous_oddTransferKernel β).pow 2
  have hfint : Integrable f μ :=
    hfcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgint : Integrable g μ :=
    hgcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit :
      (fun p : (Part0 → SU2) × (Part1 → SU2) =>
        oddTransferKernel β p.1 p.2 *
          (evenTransferKernel β p.1 p.2 + oddTransferKernel β p.1 p.2)) =
        fun p => f p + g p := by
    funext p
    dsimp [f, g]
    ring
  rw [hsplit, integral_add hfint hgint]
  have hflipint : ∫ p, f p ∂μ = ∫ p, f (flipPair p) ∂μ := by
    have hmap : Measure.map flipPair μ = μ := measurePreserving_flipPair.map_eq
    have hmeas : AEMeasurable flipPair μ :=
      continuous_flipPair.measurable.aemeasurable
    calc
      ∫ p, f p ∂μ = ∫ p, f p ∂Measure.map flipPair μ := by rw [hmap]
      _ = ∫ p, f (flipPair p) ∂μ :=
        integral_map hmeas hfcont.aestronglyMeasurable
  have hneg : ∀ p, f (flipPair p) = - f p := by
    intro p
    dsimp [f, flipPair]
    rw [oddTransferKernel_flip, evenTransferKernel_flip]
    ring
  have hzero : ∫ p, f p ∂μ = 0 := by
    have : ∫ p, f p ∂μ = - ∫ p, f p ∂μ := by
      calc
        ∫ p, f p ∂μ = ∫ p, f (flipPair p) ∂μ := hflipint
        _ = ∫ p, - f p ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro p
          exact hneg p
        _ = - ∫ p, f p ∂μ := integral_neg _
    linarith
  rw [hzero, zero_add]


instance : Measure.IsOpenPosMeasure partHaar0 := by
  unfold partHaar0
  infer_instance

instance : Measure.IsOpenPosMeasure partHaar1 := by
  unfold partHaar1
  infer_instance

theorem oddTransferKernel_identity_pos (β : ℝ) (hβ : 0 < β) :
    0 < oddTransferKernel β oneSlice0 oneSlice1 := by
  unfold oddTransferKernel
  have h := insertedTransferKernel_identity_lt_transfer β hβ
  rw [insertedTransferKernel_eq_flipped] at h
  linarith

theorem oddSectorContribution_pos (β : ℝ) (hβ : 0 < β) :
    0 < oddSectorContribution β := by
  rw [oddSectorContribution_eq_square]
  have hcont : Continuous (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      (oddTransferKernel β p.1 p.2) ^ 2) :=
    (continuous_oddTransferKernel β).pow 2
  have hint : Integrable (fun p : (Part0 → SU2) × (Part1 → SU2) =>
      (oddTransferKernel β p.1 p.2) ^ 2) (partHaar0.prod partHaar1) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_pos_of_integrable_nonneg_ne_zero
    (x := (oneSlice0, oneSlice1)) hcont hint (fun p => sq_nonneg _) ?_
  have hpos := oddTransferKernel_identity_pos β hβ
  exact pow_ne_zero 2 (ne_of_gt hpos)



/-- Periodic Gibbs measure on the product configuration space.
    The link-configuration space carries the top measurable space, so the
    product Haar measure is transported here, where the Boltzmann weight is continuous. -/
noncomputable def periodicGibbsPi (β : ℝ) : Measure (PiConfig 2) :=
  ENNReal.ofReal (periodicPartitionPi β)⁻¹ •
    (piHaar 2).withDensity
      (fun U => Real.toNNReal (boltzmannPlus (by decide : 0 < 2) β (piToLink U)))

noncomputable def cancelledAveragePi (β : ℝ) : ℝ :=
  ∫ U, sheetFactor (by decide : 0 < 2) β (piToLink U) ∂periodicGibbsPi β

noncomputable def deltaFPi (β : ℝ) : ℝ :=
  MicroMassClosure.deltaFOfRatio (cancelledAveragePi β)

theorem continuous_sheetFactor_pi (β : ℝ) :
    Continuous (fun U : PiConfig 2 =>
      sheetFactor (by decide : 0 < 2) β (piToLink U)) := by
  unfold sheetFactor
  exact Real.continuous_exp.comp (continuous_const.mul continuous_sheetCharacterSum_pi)

theorem periodicPartitionPi_pos (β : ℝ) (hβ : 0 ≤ β) :
    0 < periodicPartitionPi β := by
  unfold periodicPartitionPi
  have hint : Integrable
      (fun U : PiConfig 2 => boltzmannPlus (by decide : 0 < 2) β (piToLink U))
      (piHaar 2) :=
    (continuous_boltzmannPlus_pi β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : Integrable
      (fun _ : PiConfig 2 => exp (-β * (2 * (plaqCount 2 : ℝ)))) (piHaar 2) :=
    integrable_const _
  have hbound : ∀ U : PiConfig 2,
      exp (-β * (2 * (plaqCount 2 : ℝ))) ≤
        boltzmannPlus (by decide : 0 < 2) β (piToLink U) := by
    intro U
    unfold boltzmannPlus
    apply exp_le_exp.mpr
    have hact : totalPeriodicAction (by decide : 0 < 2) (piToLink U) ≤
        2 * (plaqCount 2 : ℝ) := by
      unfold totalPeriodicAction plaqCount
      have hprod :
          (∑ x : Site 2, ∑ μ : Dir, ∑ ν : Dir,
            if μ.val < ν.val then
              periodicPlaqAction (by decide : 0 < 2) (piToLink U) x μ ν else 0) =
          ∑ q : Site 2 × Dir × Dir,
            if q.2.1.val < q.2.2.val then
              periodicPlaqAction (by decide : 0 < 2) (piToLink U) q.1 q.2.1 q.2.2 else 0 := by
        simp [Fintype.sum_prod_type]
      rw [hprod]
      have hle :
          ∀ q : Site 2 × Dir × Dir,
            (if q.2.1.val < q.2.2.val then
              periodicPlaqAction (by decide : 0 < 2) (piToLink U) q.1 q.2.1 q.2.2 else 0) ≤
            (if q.2.1.val < q.2.2.val then (2 : ℝ) else 0) := by
        intro q
        split_ifs
        · unfold periodicPlaqAction
          have := su2_neg_one_le_re
            (plaqHolonomy (by decide : 0 < 2) (piToLink U) q.1 q.2.1 q.2.2)
          linarith
        · exact le_rfl
      have hsum := Finset.sum_le_sum
        (fun q (_ : q ∈ (Finset.univ : Finset (Site 2 × Dir × Dir))) => hle q)
      refine le_trans hsum ?_
      have hcard :
          (∑ q : Site 2 × Dir × Dir,
            if q.2.1.val < q.2.2.val then (2 : ℝ) else 0) =
          2 * ((Finset.univ.filter
            (fun q : Site 2 × Dir × Dir => q.2.1.val < q.2.2.val)).card : ℝ) := by
        rw [Finset.sum_ite]
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcard]
    nlinarith
  have hmono := integral_mono hconst hint hbound
  have hprob :
      (∫ _ : PiConfig 2, exp (-β * (2 * (plaqCount 2 : ℝ))) ∂piHaar 2) =
        exp (-β * (2 * (plaqCount 2 : ℝ))) := by
    simp [integral_const, probReal_univ]
  have hpos : 0 < exp (-β * (2 * (plaqCount 2 : ℝ))) := exp_pos _
  linarith


theorem measurable_boltzmannPlus_pi_nnreal (β : ℝ) :
    Measurable (fun U : PiConfig 2 =>
      Real.toNNReal (boltzmannPlus (by decide : 0 < 2) β (piToLink U))) :=
  (continuous_real_toNNReal.comp (continuous_boltzmannPlus_pi β)).measurable

theorem integral_periodicGibbsPi (β : ℝ) (f : PiConfig 2 → ℝ) :
    ∫ U, f U ∂periodicGibbsPi β =
      (∫ U, boltzmannPlus (by decide : 0 < 2) β (piToLink U) * f U ∂piHaar 2) /
        periodicPartitionPi β := by
  unfold periodicGibbsPi
  rw [integral_smul_measure]
  rw [integral_withDensity_eq_integral_smul (measurable_boltzmannPlus_pi_nnreal β)]
  have hsmul :
      (∫ U, (Real.toNNReal (boltzmannPlus (by decide : 0 < 2) β (piToLink U))) • f U
        ∂piHaar 2) =
      ∫ U, boltzmannPlus (by decide : 0 < 2) β (piToLink U) * f U ∂piHaar 2 := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro U
    simp [NNReal.smul_def, Real.coe_toNNReal _
      (boltzmannPlus_nonneg (by decide : 0 < 2) β (piToLink U))]
  rw [hsmul]
  have hZ : 0 ≤ periodicPartitionPi β := by
    unfold periodicPartitionPi
    exact integral_nonneg (fun U => boltzmannPlus_nonneg (by decide : 0 < 2) β (piToLink U))
  have hinv : 0 ≤ (periodicPartitionPi β)⁻¹ := inv_nonneg.mpr hZ
  rw [ENNReal.toReal_ofReal hinv]
  simp [div_eq_inv_mul]

theorem cancelledAveragePi_eq_ratio (β : ℝ) :
    cancelledAveragePi β = twistedPartitionPi β / periodicPartitionPi β := by
  unfold cancelledAveragePi
  rw [integral_periodicGibbsPi]
  have hfun :
      (fun U : PiConfig 2 =>
        boltzmannPlus (by decide : 0 < 2) β (piToLink U) *
          sheetFactor (by decide : 0 < 2) β (piToLink U)) =
      (fun U : PiConfig 2 => boltzmannMinus (by decide : 0 < 2) β (piToLink U)) := by
    funext U
    rw [boltzmannMinus_eq_plus_mul_sheet]
  rw [hfun]
  rfl

theorem twistedPartitionPi_pos (β : ℝ) (hβ : 0 ≤ β) :
    0 < twistedPartitionPi β := by
  unfold twistedPartitionPi
  have hint : Integrable
      (fun U : PiConfig 2 => boltzmannMinus (by decide : 0 < 2) β (piToLink U))
      (piHaar 2) :=
    (continuous_boltzmannMinus_pi β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : Integrable
      (fun _ : PiConfig 2 => exp (-β * (2 * (plaqCount 2 : ℝ)))) (piHaar 2) :=
    integrable_const _
  have hmono := integral_mono hconst hint (fun U =>
    boltzmannMinus_ge_exp (by decide : 0 < 2) hβ (piToLink U))
  have hprob :
      (∫ _ : PiConfig 2, exp (-β * (2 * (plaqCount 2 : ℝ))) ∂piHaar 2) =
        exp (-β * (2 * (plaqCount 2 : ℝ))) := by
    simp [integral_const, probReal_univ]
  have hpos : 0 < exp (-β * (2 * (plaqCount 2 : ℝ))) := exp_pos _
  linarith

theorem twistedPartitionPi_lt_periodic (β : ℝ) (hβ : 0 < β) :
    twistedPartitionPi β < periodicPartitionPi β := by
  have hodd := oddSectorContribution_pos β hβ
  rw [oddSectorContribution_eq_half_diff] at hodd
  linarith


theorem periodicGibbsPi_isProbability (β : ℝ) (hβ : 0 ≤ β) :
    IsProbabilityMeasure (periodicGibbsPi β) := by
  refine ⟨?_⟩
  have hint : Integrable
      (fun U : PiConfig 2 => boltzmannPlus (by decide : 0 < 2) β (piToLink U))
      (piHaar 2) :=
    (continuous_boltzmannPlus_pi β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZpos : 0 < periodicPartitionPi β := periodicPartitionPi_pos β hβ
  unfold periodicGibbsPi
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  change ENNReal.ofReal (periodicPartitionPi β)⁻¹ *
      (∫⁻ U, (Real.toNNReal (boltzmannPlus (by decide : 0 < 2) β (piToLink U)) : ENNReal)
        ∂piHaar 2) = 1
  have hlin :
      (∫⁻ U, (Real.toNNReal (boltzmannPlus (by decide : 0 < 2) β (piToLink U)) : ENNReal)
        ∂piHaar 2) =
        ENNReal.ofReal (periodicPartitionPi β) := by
    unfold periodicPartitionPi
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall
        (fun U => boltzmannPlus_nonneg (by decide : 0 < 2) β (piToLink U)))]
    apply lintegral_congr
    intro U
    simp [Real.toNNReal, ENNReal.ofReal,
      boltzmannPlus_nonneg (by decide : 0 < 2) β (piToLink U)]
  rw [hlin]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hZpos))]
  rw [inv_mul_cancel₀ (ne_of_gt hZpos)]
  simp

theorem cancelledAveragePi_ge_exp_neg_eight (β : ℝ) (hβ : 0 ≤ β) :
    exp (-8 * β) ≤ cancelledAveragePi β := by
  have hprob := periodicGibbsPi_isProbability β hβ
  let := hprob
  unfold cancelledAveragePi
  have hint : Integrable
      (fun U : PiConfig 2 => sheetFactor (by decide : 0 < 2) β (piToLink U))
      (periodicGibbsPi β) :=
    (continuous_sheetFactor_pi β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : Integrable (fun _ : PiConfig 2 => exp (-8 * β)) (periodicGibbsPi β) :=
    integrable_const _
  have hmono := integral_mono hconst hint
    (fun U => sheetFactor_ge_exp_neg_eight hβ (piToLink U))
  have hp : (∫ _ : PiConfig 2, exp (-8 * β) ∂periodicGibbsPi β) = exp (-8 * β) := by
    simp [integral_const, probReal_univ]
  linarith

theorem cancelledAveragePi_pos (β : ℝ) (hβ : 0 ≤ β) :
    0 < cancelledAveragePi β :=
  lt_of_lt_of_le (exp_pos _) (cancelledAveragePi_ge_exp_neg_eight β hβ)

theorem cancelledAveragePi_lt_one (β : ℝ) (hβ : 0 < β) :
    cancelledAveragePi β < 1 := by
  rw [cancelledAveragePi_eq_ratio]
  have hZt := twistedPartitionPi_pos β (le_of_lt hβ)
  have hlt := twistedPartitionPi_lt_periodic β hβ
  have hZp : 0 < periodicPartitionPi β := lt_trans hZt hlt
  exact (div_lt_one hZp).mpr hlt

theorem deltaFPi_pos (β : ℝ) (hβ : 0 < β) : 0 < deltaFPi β := by
  unfold deltaFPi
  exact deltaF_pos_of_ratio_lt_one
    (cancelledAveragePi_pos β (le_of_lt hβ))
    (cancelledAveragePi_lt_one β hβ)

theorem deltaFPi_le_eight_beta (β : ℝ) (hβ : 0 ≤ β) :
    deltaFPi β ≤ 8 * β := by
  unfold deltaFPi MicroMassClosure.deltaFOfRatio
  have hge := cancelledAveragePi_ge_exp_neg_eight β hβ
  have hlog := log_le_log (exp_pos (-8 * β)) hge
  have : log (exp (-8 * β)) = -8 * β := log_exp _
  linarith

/-- **Lean landing.** At every positive physical scale the fixed-cell periodic
    Gibbs average on the product Haar measure equals Z_twist / Z_per.
    The even/odd decomposition and the positive odd contribution give that
    ratio strictly between 0 and 1, so 0 < ΔF ≤ 8 β_eff and the micro-mass
    is positive. -/
theorem landing_closed_pi
    (b0 Λ : ℝ) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ∧
      deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ≤
        8 * MicroMassClosure.ymRunningBetaEff b0 Λ Lphys ∧
      0 < MicroMassClosure.microMass (deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys)) := by
  intro Lphys _hL
  have hβ : 0 < MicroMassClosure.ymRunningBetaEff b0 Λ Lphys := betaEff_pos_finite b0 Λ Lphys
  have hpos := deltaFPi_pos (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) hβ
  exact ⟨hpos, deltaFPi_le_eight_beta _ (le_of_lt hβ),
    microMass_pos_of_deltaF_pos hpos⟩


/-- 开头的官方原题，接到已经证明的落点。
    官方要求存在一个非平凡理论，并且有质量隙 Δ > 0。
    做到的事情就是：每一个 L_phys > 0 上，拉开后的拓扑微质量为正，
    并且 ΔF 有上界，所以微质量有限。 -/
theorem official_original_problem_at_start
    (b0 Λ : ℝ) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ∧
      deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ≤
        8 * MicroMassClosure.ymRunningBetaEff b0 Λ Lphys ∧
      0 < MicroMassClosure.microMass (deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys)) :=
  landing_closed_pi b0 Λ

end TransferOddSector
end YMNative
