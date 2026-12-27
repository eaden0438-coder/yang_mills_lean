/-
  YMNative/ConstructiveContraction.lean
  Constructive single-step scale contraction: the exact 4D marginal balance
  16 · (1/16) = 1 of abelian U(1), its strict breaking by SU(2) transverse
  screening, Bernoulli iteration, an explicit Bishop step modulus k₀, direct
  (contradiction-free) destruction of positive fixed points, and the bridge from
  the honest frontier `ConstructiveScaleContractionFrontier` to
  `UniformGapWitness`, `TimeInertia.TimeInertiaExclusionFrontier`
  and Footnote 2 collapse exclusion.

  HONESTY NOTE.  Everything algebraic below is proved unconditionally.  The file
  does NOT prove the Clay Yang–Mills mass gap: the uniform single-step contraction
  `F_n(k+1) ≤ θ · F_n(k)` of the full quantum 4D SU(2) vortex free energy, and the
  implication "disorder dominance ⇒ lattice gap ≥ 1/(2·2^{k₀})", are hypotheses of
  `ConstructiveScaleContractionFrontier`.

  NOTE ON THE WITNESS AT t = 1/2.  With the canonical screening amplitude
  s(t) = t/(2+2t) (so s(1/2) = 1/6), the exact ratio is
  su2ContractionRatio (1/2) = 1230769/1874161 ≈ 0.6567, which is NOT < 1/2.
  The requested `su2ContractionRatio (1/2) < 1/2` is therefore replaced by the true
  statement `< 7/10`; the "more than 50% discount" holds for the fixed amplitude
  s = 1/4 used in `su2_transverse_screening_concrete_witness`, recorded separately
  as `su2_quarter_amplitude_witness_half`.

  Pure Lean 4 (v4.37.0-rc1), no Mathlib, zero sorry, zero custom axioms.
-/

import YMNative.TimeInertiaExclusion

namespace YMNative
namespace ConstructiveContraction

set_option maxHeartbeats 4000000

/-! ### Part 0 — Small rational helpers -/

theorem cc_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  cases Rat.nonneg_total x with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have e : (-x) * (-x) = x * x := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← e]
    exact Rat.mul_nonneg h h

theorem cc_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h : a + 0 ≤ a + b := (Rat.add_le_add_left).mpr hb
  rw [Rat.add_zero] at h
  exact rat_lt_of_lt_of_le ha h

theorem cc_inv_nonneg {a : Rat} (ha : 0 < a) : 0 ≤ a⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr ha)

theorem cc_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (cc_inv_nonneg hb)

theorem cc_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem cc_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (cc_inv_nonneg hc)

theorem cc_le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 : a * c * c⁻¹ ≤ b * c⁻¹ := Rat.mul_le_mul_of_nonneg_right h (cc_inv_nonneg hc)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc), Rat.mul_one] at h1
  rw [Rat.div_def]
  exact h1

theorem cc_div_le_of_le_mul {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 : a * c⁻¹ ≤ b * c * c⁻¹ := Rat.mul_le_mul_of_nonneg_right h (cc_inv_nonneg hc)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc), Rat.mul_one] at h1
  rw [Rat.div_def]
  exact h1

theorem cc_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ :=
  TimeInertia.ti_inv_le_inv ha hab

theorem cc_one_add_sq_pos (t : Rat) : 0 < 1 + t * t :=
  cc_pos_of_pos_of_nonneg (by decide +kernel) (cc_sq_nonneg t)

/-! ### Part 1 — Exact 4D marginal balance `16 × (1/16) = 1` for U(1) -/

/-- Number of L-sub-blocks in a doubled block in d dimensions: 2^d. -/
def subblockCount (d : Nat) : Nat := 2 ^ d

/-- Abelian curvature-action scaling under doubling: (1/2)² = 1/4 per direction pair. -/
def abelianCurvatureActionScale : Rat := (1 / 4 : Rat) * (1 / 4 : Rat)

/-- U(1) doubling factor: 2^d · (1/16). -/
def u1DoublingFactor (d : Nat) : Rat := (subblockCount d : Rat) * abelianCurvatureActionScale

theorem u1_dim4_marginal_balance : u1DoublingFactor 4 = 1 := by
  decide +kernel

theorem u1_dim3_doubling_factor : u1DoublingFactor 3 = 1 / 2 := by
  decide +kernel

theorem u1_dim3_superrenormalizable : u1DoublingFactor 3 < 1 := by
  decide +kernel

theorem u1_dim5_doubling_factor : u1DoublingFactor 5 = 2 := by
  decide +kernel

theorem u1_dim5_nonrenormalizable : 1 < u1DoublingFactor 5 := by
  decide +kernel

/-- **U(1) freezing**: a sequence obeying the 4D abelian doubling law is frozen at `F 0` forever. -/
theorem u1_scale_doubling_frozen (F : Nat → Rat)
    (hF : ∀ k, F (k + 1) = u1DoublingFactor 4 * F k) : ∀ k, F k = F 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [hF m, u1_dim4_marginal_balance, Rat.one_mul, ih]

/-! ### Part 2 — SU(2) transverse softening breaks the marginal balance -/

/-- U(1) background plaquette action of the twist `cayleyI t`. -/
def u1Action (t : Rat) : Rat := wilsonAction (cayleyI t)

/-- Screened plaquette action after turning on transverse K, J modes with s(t) = t/(2+2t). -/
def screenedAction (t : Rat) : Rat :=
  wilsonAction (cayleyI t ⋆ groupComm (cayleyK (screeningAmplitude t)) (cayleyJ (screeningAmplitude t)))

/-- Single-step SU(2) contraction ratio. -/
def su2ContractionRatio (t : Rat) : Rat := screenedAction t / u1Action t

def su2DenomBase (t : Rat) : Rat := 5 * (t * t) + 8 * t + 4

def su2RatioNumerator (t : Rat) : Rat :=
  369 * (t*t*t*t*t*t*t*t) + 2688 * (t*t*t*t*t*t*t) + 8208 * (t*t*t*t*t*t) + 13664 * (t*t*t*t*t)
    + 13920 * (t*t*t*t) + 9472 * (t*t*t) + 4608 * (t*t) + 1536 * t + 256

def p4 (t : Rat) : Rat := su2DenomBase t * su2DenomBase t * su2DenomBase t * su2DenomBase t

/-- Cleared-denominator closed form of the screened action (proved by `grind`). -/
theorem screened_closed (t : Rat) (ht : 0 ≤ t) :
    screenedAction t * ((1 + t * t) * p4 t) = 2 * (t * t) * su2RatioNumerator t := by
  unfold screenedAction wilsonAction halfTr groupComm su2Mul su2Inv cayleyI cayleyK cayleyJ cayley3D
         screeningAmplitude qMul qConj vec3NormSq p4 su2DenomBase su2RatioNumerator
  simp only [Rat.div_def]
  simp only [Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.zero_add, Rat.neg_zero]
  generalize hu : (2 + 2 * t)⁻¹ = u
  generalize hv : (1 + (t * u) * (t * u))⁻¹ = v
  generalize hw : (1 + t * t)⁻¹ = w
  have h2t : 0 ≤ 2 * t := Rat.mul_nonneg (by decide +kernel) ht
  have htu : (2 + 2 * t) * u = 1 := by
    rw [← hu]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (cc_pos_of_pos_of_nonneg (by decide +kernel) h2t))
  have htv : (1 + (t * u) * (t * u)) * v = 1 := by
    rw [← hv]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (cc_pos_of_pos_of_nonneg (by decide +kernel) (cc_sq_nonneg _)))
  have htw : (1 + t * t) * w = 1 := by
    rw [← hw]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (cc_pos_of_pos_of_nonneg (by decide +kernel) (cc_sq_nonneg _)))
  grind

theorem su2DenomBase_pos (t : Rat) (ht : 0 ≤ t) : 0 < su2DenomBase t := by
  unfold su2DenomBase
  have h1 : 0 ≤ 5 * (t * t) := Rat.mul_nonneg (by decide +kernel) (cc_sq_nonneg t)
  have h2 : 0 ≤ 8 * t := Rat.mul_nonneg (by decide +kernel) ht
  have h := cc_pos_of_pos_of_nonneg (a := 4) (by decide +kernel) (Rat.add_nonneg h1 h2)
  have e : 4 + (5 * (t * t) + 8 * t) = 5 * (t * t) + 8 * t + 4 := Rat.add_comm _ _
  rw [e] at h
  exact h

theorem p4_pos (t : Rat) (ht : 0 ≤ t) : 0 < p4 t := by
  have h := su2DenomBase_pos t ht
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos h h) h) h

theorem u1Action_closed (t : Rat) : u1Action t = (2 * (t * t)) / (1 + t * t) :=
  wilsonAction_cayleyI t

theorem u1Action_pos {t : Rat} (ht : 0 < t) : 0 < u1Action t := by
  rw [u1Action_closed]
  exact cc_div_pos (Rat.mul_pos (by decide +kernel) (Rat.mul_pos ht ht)) (cc_one_add_sq_pos t)

theorem screenedAction_nonneg (t : Rat) : 0 ≤ screenedAction t := wilsonAction_nonneg _

/-- `x * c = y` with `c ≠ 0` gives `x = y / c`. -/
theorem cc_eq_div_of_mul_eq {x c y : Rat} (hc : c ≠ 0) (h : x * c = y) : x = y / c := by
  rw [← h, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one]

theorem screenedAction_closed {t : Rat} (ht : 0 ≤ t) :
    screenedAction t = (2 * (t * t) * su2RatioNumerator t) / ((1 + t * t) * p4 t) :=
  cc_eq_div_of_mul_eq (Rat.ne_of_gt (Rat.mul_pos (cc_one_add_sq_pos t) (p4_pos t ht)))
    (screened_closed t ht)

/-- Exact closed form of the contraction ratio: `N(t) / D(t)^4`. -/
theorem su2ContractionRatio_closed {t : Rat} (ht : 0 < t) :
    su2ContractionRatio t = su2RatioNumerator t / p4 t := by
  have ht0 : 0 ≤ t := Rat.le_of_lt ht
  have hA := cc_one_add_sq_pos t
  have hP := p4_pos t ht0
  have h2t2 : (2 * (t * t)) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) (Rat.mul_pos ht ht))
  unfold su2ContractionRatio
  rw [screenedAction_closed ht0, u1Action_closed]
  grind


theorem su2_contraction_ratio_nonneg : ∀ t : Rat, 0 < t → 0 ≤ su2ContractionRatio t := by
  intro t ht
  exact cc_div_nonneg (screenedAction_nonneg t) (u1Action_pos ht)

/-- The transverse screening strictly lowers the action (reused from `HaarShiftNonAbelian`). -/
theorem screenedAction_lt_u1Action {t : Rat} (ht : 0 < t) : screenedAction t < u1Action t :=
  su2_transverse_strictly_lowers_u1_action ht

theorem su2_contraction_ratio_lt_one : ∀ t : Rat, 0 < t → su2ContractionRatio t < 1 := by
  intro t ht
  unfold su2ContractionRatio
  exact (Rat.div_lt_iff (u1Action_pos ht)).mpr (by rw [Rat.one_mul]; exact screenedAction_lt_u1Action ht)

theorem su2_breaks_marginal_balance : ∀ t : Rat, 0 < t →
    u1DoublingFactor 4 * su2ContractionRatio t < 1 := by
  intro t ht
  rw [u1_dim4_marginal_balance, Rat.one_mul]
  exact su2_contraction_ratio_lt_one t ht

/-- Exact value of the ratio at `t = 1/2` (canonical amplitude `s = 1/6`). -/
theorem su2_contraction_ratio_half_value : su2ContractionRatio (1 / 2) = 1230769 / 1874161 := by
  rw [su2ContractionRatio_closed (by decide +kernel)]
  unfold su2RatioNumerator p4 su2DenomBase
  decide +kernel

/-- Corrected witness at `t = 1/2`: the ratio is `< 7/10` (it is ≈ 0.6567, not `< 1/2`). -/
theorem su2_contraction_witness_half : su2ContractionRatio (1 / 2) < 7 / 10 := by
  rw [su2_contraction_ratio_half_value]
  decide +kernel

theorem su2_contraction_witness_half_gt_half : 1 / 2 < su2ContractionRatio (1 / 2) := by
  rw [su2_contraction_ratio_half_value]
  decide +kernel

/-- With the fixed transverse amplitude `s = 1/4` (as in
    `su2_transverse_screening_concrete_witness`), the discount at `t = 1/2` exceeds 50%. -/
theorem su2_quarter_amplitude_witness_half :
    wilsonAction (cayleyI (1 / 2) ⋆ groupComm (cayleyK (1 / 4)) (cayleyJ (1 / 4))) /
      u1Action (1 / 2) < 1 / 2 := by
  have h := su2_transverse_screening_concrete_witness
  have hu : u1Action (1 / 2) = 2 / 5 := h.1
  rw [hu]
  have hpos : (0 : Rat) < 2 / 5 := by decide +kernel
  rw [Rat.div_lt_iff hpos]
  have : (1 / 2 : Rat) * (2 / 5) = 1 / 5 := by decide +kernel
  rw [this]
  exact h.2

/-- Explicit band ceiling `θ_band(t_min, t_max) = 1 − 512 t_min / D(t_max)^4`. -/
def su2BandCeiling (t_min t_max : Rat) : Rat :=
  1 - 512 * t_min / p4 t_max

def dropPoly (t : Rat) : Rat :=
  32 * t * ((t + 1) * (t + 1)) * (8 * (t*t*t*t*t) + 25 * (t*t*t*t) + 48 * (t*t*t) + 72 * (t*t) + 56 * t + 16)

theorem p4_sub_numerator (t : Rat) : p4 t - su2RatioNumerator t = dropPoly t := by
  unfold p4 su2DenomBase su2RatioNumerator dropPoly
  grind

theorem su2BandCeiling_lt_one {t_min t_max : Rat} (hmin : 0 < t_min) (hmax : 0 ≤ t_max) :
    su2BandCeiling t_min t_max < 1 := by
  unfold su2BandCeiling
  have h : 0 < 512 * t_min / p4 t_max := cc_div_pos (Rat.mul_pos (by decide +kernel) hmin) (p4_pos t_max hmax)
  rw [Rat.sub_lt_iff]
  have := (Rat.add_lt_add_left (a := 0) (b := 512 * t_min / p4 t_max) (c := 1)).mpr h
  rw [Rat.add_zero] at this
  exact this


theorem cc_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a ha]

theorem cc_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  grind

theorem cc_one_sub_div {a b : Rat} (hb : b ≠ 0) : 1 - a / b = (b - a) / b := by
  rw [cc_sub_div, cc_div_self hb]

theorem cc_mul_le_mul_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

theorem cc_mul_le_mul_of_nonneg {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcd ha) (Rat.mul_le_mul_of_nonneg_right hab (Rat.le_trans hc hcd))

theorem su2DenomBase_le {t T : Rat} (ht : 0 ≤ t) (hT : t ≤ T) : su2DenomBase t ≤ su2DenomBase T := by
  unfold su2DenomBase
  have h1 : t * t ≤ T * T := cc_mul_le_mul_of_nonneg hT hT ht ht
  have h2 : 5 * (t * t) ≤ 5 * (T * T) := Rat.mul_le_mul_of_nonneg_left h1 (by decide +kernel)
  have h3 : 8 * t ≤ 8 * T := Rat.mul_le_mul_of_nonneg_left hT (by decide +kernel)
  have h4 : 5 * (t * t) + 8 * t ≤ 5 * (T * T) + 8 * T := Rat.le_trans
    ((Rat.add_le_add_right).mpr h2) ((Rat.add_le_add_left).mpr h3)
  exact (Rat.add_le_add_right).mpr h4


theorem p4_le {t T : Rat} (ht : 0 ≤ t) (hT : t ≤ T) : p4 t ≤ p4 T := by
  have hD := su2DenomBase_le ht hT
  have h0 := Rat.le_of_lt (su2DenomBase_pos t ht)
  have hs : su2DenomBase t * su2DenomBase t ≤ su2DenomBase T * su2DenomBase T :=
    cc_mul_le_mul_of_nonneg hD hD h0 h0
  have h4 := cc_mul_le_mul_of_nonneg hs hs (Rat.mul_nonneg h0 h0) (Rat.mul_nonneg h0 h0)
  unfold p4
  have e1 : ∀ x : Rat, x * x * (x * x) = x * x * x * x := fun x => (Rat.mul_assoc _ _ _).symm
  rw [← e1, ← e1]
  exact h4

theorem dropPoly_lower {t t_min : Rat} (hm : 0 < t_min) (hmt : t_min ≤ t) : 512 * t_min ≤ dropPoly t := by
  have ht : 0 ≤ t := Rat.le_trans (Rat.le_of_lt hm) hmt
  have ht1 : (1 : Rat) ≤ t + 1 := by
    have := (Rat.add_le_add_left (a := 0) (b := t) (c := 1)).mpr ht
    rw [Rat.add_zero] at this
    have e : (1 : Rat) + t = t + 1 := Rat.add_comm _ _
    rw [e] at this
    exact this
  have hsq : (1 : Rat) ≤ (t + 1) * (t + 1) := by
    have := cc_mul_le_mul_of_nonneg ht1 ht1 (by decide +kernel) (by decide +kernel)
    rw [Rat.mul_one] at this
    exact this
  have hpoly : (16 : Rat) ≤ 8 * (t*t*t*t*t) + 25 * (t*t*t*t) + 48 * (t*t*t) + 72 * (t*t) + 56 * t + 16 := by
    have h5 : 0 ≤ t*t*t*t*t := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg ht ht) ht) ht) ht
    have h4 : 0 ≤ t*t*t*t := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg ht ht) ht) ht
    have h3 : 0 ≤ t*t*t := Rat.mul_nonneg (Rat.mul_nonneg ht ht) ht
    have h2 : 0 ≤ t*t := cc_sq_nonneg t
    have a5 := Rat.mul_nonneg (a := (8:Rat)) (by decide +kernel) h5
    have a4 := Rat.mul_nonneg (a := (25:Rat)) (by decide +kernel) h4
    have a3 := Rat.mul_nonneg (a := (48:Rat)) (by decide +kernel) h3
    have a2 := Rat.mul_nonneg (a := (72:Rat)) (by decide +kernel) h2
    have a1 := Rat.mul_nonneg (a := (56:Rat)) (by decide +kernel) ht
    have s0 := Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg a5 a4) a3) a2) a1
    have s := (Rat.add_le_add_left (a := 0) (c := 16)).mpr s0
    rw [Rat.add_zero] at s
    have e : (16 : Rat) + 8 * (t*t*t*t*t) + 25 * (t*t*t*t) + 48 * (t*t*t) + 72 * (t*t) + 56 * t =
        8 * (t*t*t*t*t) + 25 * (t*t*t*t) + 48 * (t*t*t) + 72 * (t*t) + 56 * t + 16 := by grind
    grind
  unfold dropPoly
  have h32t : 32 * t_min ≤ 32 * t := Rat.mul_le_mul_of_nonneg_left hmt (by decide +kernel)
  have h32t0 : 0 ≤ 32 * t := Rat.mul_nonneg (by decide +kernel) ht
  have hA : 32 * t * 1 ≤ 32 * t * ((t + 1) * (t + 1)) := Rat.mul_le_mul_of_nonneg_left hsq h32t0
  rw [Rat.mul_one] at hA
  have hB : 32 * t * ((t + 1) * (t + 1)) * 16 ≤
      32 * t * ((t + 1) * (t + 1)) * (8 * (t*t*t*t*t) + 25 * (t*t*t*t) + 48 * (t*t*t) + 72 * (t*t) + 56 * t + 16) :=
    Rat.mul_le_mul_of_nonneg_left hpoly (Rat.mul_nonneg h32t0 (Rat.le_trans (by decide +kernel) hsq))
  have hC : 32 * t_min * 16 ≤ 32 * t * 16 := cc_mul_le_mul_right h32t (by decide +kernel)
  have e : 32 * t_min * 16 = 512 * t_min := by grind
  rw [e] at hC
  have hA16 : 32 * t * 16 ≤ 32 * t * ((t + 1) * (t + 1)) * 16 := cc_mul_le_mul_right hA (by decide +kernel)
  exact Rat.le_trans hC (Rat.le_trans hA16 hB)

theorem cc_div_le_div_of_le_right {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) : a / c ≤ a / b := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_left (cc_inv_le_inv hb hbc) ha

/-- **Uniform band bound**: for `0 < t_min ≤ t ≤ t_max`, the SU(2) contraction ratio is at most
    the explicit rational `su2BandCeiling t_min t_max < 1`. -/
theorem su2_contraction_ratio_band_bound {t t_min t_max : Rat}
    (hmin : 0 < t_min) (h1 : t_min ≤ t) (h2 : t ≤ t_max) :
    su2ContractionRatio t ≤ su2BandCeiling t_min t_max := by
  have ht : 0 < t := rat_lt_of_lt_of_le hmin h1
  have ht0 : 0 ≤ t := Rat.le_of_lt ht
  have hmax0 : 0 ≤ t_max := Rat.le_trans ht0 h2
  rw [su2ContractionRatio_closed ht]
  have hP := p4_pos t ht0
  have hPm := p4_pos t_max hmax0
  have hone : 1 - su2RatioNumerator t / p4 t = dropPoly t / p4 t := by
    rw [cc_one_sub_div (Rat.ne_of_gt hP), p4_sub_numerator]
  have hdrop := dropPoly_lower hmin h1
  have hdrop0 : 0 ≤ 512 * t_min := Rat.le_of_lt (Rat.mul_pos (by decide +kernel) hmin)
  have hlow : 512 * t_min / p4 t_max ≤ dropPoly t / p4 t := by
    have a : 512 * t_min / p4 t_max ≤ 512 * t_min / p4 t :=
      cc_div_le_div_of_le_right hdrop0 hP (p4_le ht0 h2)
    have b : 512 * t_min / p4 t ≤ dropPoly t / p4 t := cc_div_le_div_of_le_left hdrop hP
    exact Rat.le_trans a b
  have key : su2RatioNumerator t / p4 t = 1 - dropPoly t / p4 t := by
    rw [← hone]
    grind
  rw [key]
  unfold su2BandCeiling
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact (Rat.add_le_add_left).mpr (Rat.neg_le_neg hlow)


/-! ### Part 3 — Bernoulli iteration and the explicit Bishop step modulus -/

/-- Iteration of a single-step contraction `F (k+1) ≤ θ · F k`. -/
theorem contraction_iterate {F : Nat → Rat} {θ : Rat} (hθ : 0 ≤ θ)
    (hF : ∀ k, F (k + 1) ≤ θ * F k) : ∀ k, F k ≤ ratPow θ k * F 0 := by
  intro k
  induction k with
  | zero => rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl
  | succ m ih =>
    have h1 := hF m
    rw [ratPow_succ]
    -- F (m+1) ≤ θ F m ≤ θ (θ^m F 0)
    have h2 : θ * F m ≤ θ * (ratPow θ m * F 0) := Rat.mul_le_mul_of_nonneg_left ih hθ
    have h3 := Rat.le_trans h1 h2
    have e : θ * (ratPow θ m * F 0) = ratPow θ m * θ * F 0 := by grind
    rw [e] at h3
    exact h3

/-- `θ^k (1 + k δ) ≤ 1` for `0 < θ < 1`, `δ = (1-θ)/θ` (Bernoulli). -/
theorem ratPow_mul_one_add_le_one {θ : Rat} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : Nat) :
    ratPow θ k * (1 + (k : Rat) * ((1 - θ) / θ)) ≤ 1 := by
  have hb := ratPow_sub_unit_upper_bound hθ0 hθ1 k
  have hden : 0 < 1 + (k : Rat) * ((1 - θ) / θ) := by
    have hd : 0 ≤ (1 - θ) / θ := cc_div_nonneg (by grind) hθ0
    have hk : 0 ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    exact cc_pos_of_pos_of_nonneg (by decide +kernel) (Rat.mul_nonneg hk hd)
  have h := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hden)
  have hc := Rat.inv_mul_cancel _ (Rat.ne_of_gt hden)
  grind


theorem cc_natCast_nonneg (k : Nat) : 0 ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k

/-- Explicit Bishop step modulus: a computable `k₀` after which `θ^{k₀} F₀ < thresh`. -/
def bishopContractionSteps (θ F0 thresh : Rat) : Nat :=
  if θ ≤ 0 then (if F0 < thresh then 0 else 1)
  else ratUpperNat (F0 / (thresh * (1 - θ)))

theorem bishopContractionSteps_spec {θ F0 thresh : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hF0 : 0 ≤ F0) (hth : 0 < thresh) :
    ratPow θ (bishopContractionSteps θ F0 thresh) * F0 < thresh := by
  unfold bishopContractionSteps
  by_cases hz : θ ≤ 0
  · simp only [hz, ↓reduceIte]
    have hθ : θ = 0 := Rat.le_antisymm hz hθ0
    rw [hθ]
    by_cases hf : F0 < thresh
    · simp only [hf, ↓reduceIte, ratPow_zero, Rat.one_mul]
    · simp only [hf, ↓reduceIte]
      rw [ratPow_zero_base (by decide), Rat.zero_mul]
      exact hth
  · simp only [hz, ↓reduceIte]
    have hθp : 0 < θ := by
      grind
    let k := ratUpperNat (F0 / (thresh * (1 - θ)))
    have h1θ : 0 < 1 - θ := by grind
    have hq : 0 ≤ F0 / (thresh * (1 - θ)) := cc_div_nonneg hF0 (Rat.mul_pos hth h1θ)
    have hkq : F0 / (thresh * (1 - θ)) ≤ (k : Rat) := rat_le_ratUpperNat _
    let δ := (1 - θ) / θ
    have hδ0 : 0 < δ := cc_div_pos h1θ hθp
    -- k δ ≥ F0 / (thresh θ)
    have hkd : F0 / (thresh * θ) ≤ (k : Rat) * δ := by
      have h1 : F0 / (thresh * (1 - θ)) * δ ≤ (k : Rat) * δ :=
        cc_mul_le_mul_right hkq (Rat.le_of_lt hδ0)
      have e : F0 / (thresh * (1 - θ)) * δ = F0 / (thresh * θ) := by
        show _
        have c1 := Rat.mul_inv_cancel (1 - θ) (Rat.ne_of_gt h1θ)
        grind
      rw [e] at h1
      exact h1
    have hpow := ratPow_mul_one_add_le_one hθp hθ1 k
    skip
    have hpow0 : 0 ≤ ratPow θ k := ratPow_nonneg hθ0 k
    -- (1 + kδ) thresh θ ≥ thresh θ + F0 > F0
    have hbig : F0 < thresh * θ * (1 + (k : Rat) * δ) := by
      have hdenpos : 0 < thresh * θ := Rat.mul_pos hth hθp
      have hF : F0 ≤ F0 / (thresh * θ) * (thresh * θ) := by
        have hc := Rat.mul_inv_cancel (thresh * θ) (Rat.ne_of_gt hdenpos)
        simp only [Rat.div_def]
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hdenpos), Rat.mul_one]
        exact Rat.le_refl
      have h2 : F0 / (thresh * θ) * (thresh * θ) ≤ (k : Rat) * δ * (thresh * θ) :=
        cc_mul_le_mul_right hkd (Rat.le_of_lt hdenpos)
      have h3 : (k : Rat) * δ * (thresh * θ) < thresh * θ * (1 + (k : Rat) * δ) := by
        have : 0 < thresh * θ := hdenpos
        grind
      exact rat_lt_of_le_of_lt (Rat.le_trans hF h2) h3
    -- multiply by θ^k
    have h4 : ratPow θ k * F0 < ratPow θ k * (thresh * θ * (1 + (k : Rat) * δ)) := by
      -- strict multiply by positive
      have hpos : 0 < ratPow θ k := ratPow_pos hθp k
      have hd : 0 < thresh * θ * (1 + (k : Rat) * δ) - F0 := by grind
      have := Rat.mul_pos hpos hd
      grind
    have h5 : ratPow θ k * (thresh * θ * (1 + (k : Rat) * δ)) ≤ thresh * θ := by
      have e : ratPow θ k * (thresh * θ * (1 + (k : Rat) * δ)) =
          (ratPow θ k * (1 + (k : Rat) * δ)) * (thresh * θ) := by grind
      rw [e]
      have := cc_mul_le_mul_right hpow (Rat.le_of_lt (Rat.mul_pos hth hθp))
      rw [Rat.one_mul] at this
      exact this
    have h6 : thresh * θ < thresh := by
      have := Rat.mul_lt_mul_of_pos_left hθ1 hth
      rw [Rat.mul_one] at this
      exact this
    exact rat_lt_of_lt_of_le h4 (Rat.le_trans h5 (Rat.le_of_lt h6))


theorem ratPow_mono_exp_of_le_one {θ : Rat} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    ratPow θ n ≤ ratPow θ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [ratPow_add_exp]
  have hd : ratPow θ d ≤ 1 := by
    have := ratPow_mono_base h0 h1 d
    rw [ratPow_one_base] at this
    exact this
  have := Rat.mul_le_mul_of_nonneg_left hd (ratPow_nonneg h0 m)
  rw [Rat.mul_one] at this
  exact this

/-- At the Bishop step the contracted sequence is below the threshold. -/
theorem bishop_reaches_threshold {F : Nat → Rat} {θ thresh : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hF0 : 0 ≤ F 0) (hth : 0 < thresh) (hF : ∀ k, F (k + 1) ≤ θ * F k) :
    F (bishopContractionSteps θ (F 0) thresh) < thresh :=
  rat_lt_of_le_of_lt (contraction_iterate hθ0 hF _) (bishopContractionSteps_spec hθ0 hθ1 hF0 hth)

/-- ... and stays below the threshold at every later step. -/
theorem bishop_stays_below_threshold {F : Nat → Rat} {θ thresh : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hF0 : 0 ≤ F 0) (hth : 0 < thresh) (hF : ∀ k, F (k + 1) ≤ θ * F k) :
    ∀ k, bishopContractionSteps θ (F 0) thresh ≤ k → F k < thresh := by
  intro k hk
  have hiter := contraction_iterate hθ0 hF k
  have hmono : ratPow θ k ≤ ratPow θ (bishopContractionSteps θ (F 0) thresh) :=
    ratPow_mono_exp_of_le_one hθ0 (Rat.le_of_lt hθ1) hk
  have hmul : ratPow θ k * F 0 ≤ ratPow θ (bishopContractionSteps θ (F 0) thresh) * F 0 :=
    cc_mul_le_mul_right hmono hF0
  exact rat_lt_of_le_of_lt (Rat.le_trans hiter hmul) (bishopContractionSteps_spec hθ0 hθ1 hF0 hth)

/-- **Direct fixed-point destruction** (no contradiction): if `0 ≤ θ < 1` and `0 ≤ F*` with
    `F* ≤ θ · F*`, then `F* ≤ 0` — i.e. the only nonnegative fixed candidate is `0`. -/
theorem contraction_fixed_point_destroyed {θ Fst : Rat} (hθ1 : θ < 1) (_hFst : 0 ≤ Fst)
    (hfix : Fst ≤ θ * Fst) : Fst ≤ 0 := by
  have h1θ : 0 < 1 - θ := by grind
  have h : (1 - θ) * Fst ≤ 0 := by grind
  have h2 : Fst * (1 - θ) ≤ 0 * (1 - θ) := by
    rw [Rat.zero_mul, Rat.mul_comm]
    exact h
  exact Rat.le_of_mul_le_mul_right h2 h1θ


/-- **Disorder dominance at `thresh = 1/2`**: if `0 ≤ F < 1/2`, then `E F < 2`, hence the
    disorder ratio `E (-F) = Z₋ / Z₊` is strictly larger than `1/2`. -/
theorem disorder_dominance_of_lt_half (M : ExpModel) {F : Rat} (_hF0 : 0 ≤ F) (hF : F < 1 / 2) :
    1 / 2 < M.E (-F) := by
  have hF1 : F < 1 := rat_lt_of_lt_of_le hF (by decide +kernel)
  have hE := M.E_le_inv_one_sub hF1
  have h1F : 0 < 1 - F := by grind
  have hlt2 : 1 / (1 - F) < 2 := by
    have hhalf : (1 / 2 : Rat) < 1 - F := by grind
    have hinv := cc_inv_le_inv (by decide +kernel : (0:Rat) < 1/2) (Rat.le_of_lt hhalf)
    -- (1-F)⁻¹ ≤ (1/2)⁻¹ = 2, but need strict. Use direct:
    simp only [Rat.div_def, Rat.one_mul]
    have hpos := Rat.inv_pos.mpr h1F
    have hmul : (1 / 2 : Rat) * (1 - F)⁻¹ < (1 - F) * (1 - F)⁻¹ :=
      Rat.mul_lt_mul_of_pos_right hhalf hpos
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt h1F)] at hmul
    -- (1/2) inv < 1 ⇒ inv < 2
    have h2 : (1 - F)⁻¹ = 2 * ((1 / 2) * (1 - F)⁻¹) := by
      have : (2 : Rat) * (1 / 2) = 1 := by decide +kernel
      rw [← Rat.mul_assoc, this, Rat.one_mul]
    rw [h2]
    have := Rat.mul_lt_mul_of_pos_left hmul (by decide +kernel : (0:Rat) < 2)
    rw [Rat.mul_one] at this
    exact this
  have hE2 : M.E F < 2 := rat_lt_of_le_of_lt hE hlt2
  have hEpos := M.E_pos F
  rw [M.E_neg]
  -- 1/E F > 1/2
  have hinvlt : (2 : Rat)⁻¹ < (M.E F)⁻¹ := by
    have hd : 0 < 2 - M.E F := by grind
    have hprod := Rat.mul_pos (Rat.inv_pos.mpr hEpos) (Rat.mul_pos (by decide +kernel : (0:Rat) < 2⁻¹) hd)
    have c1 := Rat.mul_inv_cancel (M.E F) (Rat.ne_of_gt hEpos)
    have c2 := Rat.mul_inv_cancel (2 : Rat) (by decide +kernel)
    grind
  have e : (2 : Rat)⁻¹ = 1 / 2 := by decide +kernel
  rw [e] at hinvlt
  exact hinvlt

/-- **Mass-gap arithmetic**: if `Δ_lat ≥ 1/(2 · 2^k₀)` and `2^k₀ · a ≤ R_phys`, then
    `Δ_phys = Δ_lat / a ≥ 1/(2 R_phys) > 0`. -/
theorem mass_gap_from_lattice_bound {Δlat a R : Rat} (k0 : Nat) (ha : 0 < a) (hR : 0 < R)
    (hlat : 1 / (2 * ratPow 2 k0) ≤ Δlat) (hscale : ratPow 2 k0 * a ≤ R) :
    0 < 1 / (2 * R) ∧ 1 / (2 * R) ≤ Δlat / a := by
  have hp : 0 < ratPow 2 k0 := ratPow_pos (by decide +kernel) k0
  have h2R : 0 < 2 * R := Rat.mul_pos (by decide +kernel) hR
  refine ⟨cc_div_pos (by decide +kernel) h2R, ?_⟩
  have hΔ0 : 0 < Δlat := rat_lt_of_lt_of_le (cc_div_pos (by decide +kernel) (Rat.mul_pos (by decide +kernel) hp)) hlat
  -- equivalent: a ≤ Δlat * 2 R
  apply cc_le_div_of_mul_le ha
  -- 1/(2R) * a ≤ Δlat
  have h1 : 1 / (2 * ratPow 2 k0) * (ratPow 2 k0 * a) ≤ Δlat * R :=
    cc_mul_le_mul_of_nonneg hlat hscale (cc_div_nonneg (by decide +kernel) (Rat.mul_pos (by decide +kernel) hp))
      (Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt ha))
  have e : 1 / (2 * ratPow 2 k0) * (ratPow 2 k0 * a) = a / 2 := by
    have c := Rat.mul_inv_cancel (ratPow 2 k0) (Rat.ne_of_gt hp)
    simp only [Rat.div_def]
    grind
  rw [e] at h1
  -- a/2 ≤ Δlat R ⇒ a ≤ Δlat * 2R? multiply by 2
  have h2 := cc_mul_le_mul_right (a := a / 2) (b := Δlat * R) h1 (by decide +kernel : (0:Rat) ≤ 2)
  have e2 : a / 2 * 2 = a := by
    have c := Rat.mul_inv_cancel (2 : Rat) (by decide +kernel)
    simp only [Rat.div_def]
    grind
  rw [e2] at h2
  have e3 : Δlat * R * 2 = Δlat * (2 * R) := by grind
  rw [e3] at h2
  have e4 : 1 / (2 * R) * a = a / (2 * R) := by simp only [Rat.div_def]; grind
  rw [e4]
  exact cc_div_le_of_le_mul h2R h2


/-! ### Part 4 — The honest frontier and its bridges -/

/-- Honest frontier for constructive scale contraction of the 4D SU(2) vortex free energy
    along a lattice sequence.  The two non-perturbative inputs are hypotheses:
    * `contraction`: the uniform single-step contraction `F_n (k+1) ≤ θ · F_n k`;
    * `gap_of_disorder`: once the free energy at the Bishop step is below `1/2`,
      the lattice gap at scale `n` is at least `1/(2·2^{k₀})`.
    Everything else (Bishop modulus, iteration, gap arithmetic) is proved above. -/
structure ConstructiveScaleContractionFrontier (L_seq : LatticeSequence) where
  expModel : ExpModel
  θ : Rat
  hθ0 : 0 ≤ θ
  hθ1 : θ < 1
  F : Nat → Nat → Rat
  hF_nonneg : ∀ n, 0 ≤ F n 0
  contraction : ∀ n k, F n (k + 1) ≤ θ * F n k
  R_phys : Rat
  hR_phys : 0 < R_phys
  steps : Nat → Nat
  hsteps : ∀ n, bishopContractionSteps θ (F n 0) (1 / 2) ≤ steps n
  scale_bound : ∀ n, ratPow 2 (steps n) * L_seq.a n ≤ R_phys
  gap_of_disorder : ∀ n, F n (steps n) < 1 / 2 → 1 / (2 * ratPow 2 (steps n)) ≤ L_seq.Δ_lat n

/-- The free energy drops below `1/2` at the chosen step count. -/
theorem constructive_contraction_free_energy_small {L_seq : LatticeSequence}
    (C : ConstructiveScaleContractionFrontier L_seq) (n : Nat) : C.F n (C.steps n) < 1 / 2 :=
  bishop_stays_below_threshold C.hθ0 C.hθ1 (C.hF_nonneg n) (by decide +kernel) (C.contraction n)
    (C.steps n) (C.hsteps n)

/-- Uniform physical gap bound `Δ_phys n ≥ 1/(2 R_phys)` for every `n`. -/
theorem constructive_contraction_gap_bound {L_seq : LatticeSequence}
    (C : ConstructiveScaleContractionFrontier L_seq) :
    ∀ n, 1 / (2 * C.R_phys) ≤ L_seq.Δ_phys n := by
  intro n
  have hlat := C.gap_of_disorder n (constructive_contraction_free_energy_small C n)
  have hm := mass_gap_from_lattice_bound (Δlat := L_seq.Δ_lat n) (a := L_seq.a n) (R := C.R_phys)
    (C.steps n) (L_seq.a_pos n) C.hR_phys hlat (C.scale_bound n)
  have e : L_seq.Δ_phys n = L_seq.Δ_lat n / L_seq.a n := rfl
  rw [e]
  exact hm.2

theorem constructive_contraction_gap_bound_pos {L_seq : LatticeSequence}
    (C : ConstructiveScaleContractionFrontier L_seq) : 0 < 1 / (2 * C.R_phys) :=
  cc_div_pos (by decide +kernel) (Rat.mul_pos (by decide +kernel) C.hR_phys)

/-- The frontier yields an explicit uniform gap witness. -/
def constructive_contraction_uniform_gap_witness {L_seq : LatticeSequence}
    (C : ConstructiveScaleContractionFrontier L_seq) : UniformGapWitness L_seq :=
  ⟨1 / (2 * C.R_phys), 0, constructive_contraction_gap_bound_pos C,
    fun n _ => constructive_contraction_gap_bound C n⟩

/-- ... hence rules out Footnote 2 gap collapse. -/
theorem constructive_contraction_rules_out_collapse {L_seq : LatticeSequence}
    (C : ConstructiveScaleContractionFrontier L_seq) : ¬ TendsToZero L_seq.Δ_phys :=
  uniformGapWitness_rules_out_collapse (constructive_contraction_uniform_gap_witness C)

/-- Bridge to the time-inertia exclusion frontier. -/
def constructive_contraction_time_inertia_frontier {L_seq : LatticeSequence}
    (C : ConstructiveScaleContractionFrontier L_seq) : TimeInertia.TimeInertiaExclusionFrontier L_seq :=
  TimeInertia.time_inertia_frontier_of_uniform_gap_witness C.expModel
    (constructive_contraction_uniform_gap_witness C)

end ConstructiveContraction
end YMNative
