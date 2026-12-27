/-
  YMNative/DisorderDominance.lean
  Constructive, zero-proxy white-box formalization of the Disorder-Dominance
  ("Irregularity > Interaction Stiffness") mechanism for 4D pure SU(2) Yang–Mills:

  1. Entropy-vs-Energy (Disorder > Stiffness) Partition Function Inequalities:
     Using HaarShiftNonAbelian.ExpModel with ZERO extra axioms:
     - Exact strict monotonicity E(x) < E(y) for x < y
     - Exact local rational upper bound E(x) ≤ 1 / (1 - x) for x < 1 (derived from
       1 - x ≤ E(-x) = E(x)⁻¹), yielding the explicit constructive budget
       B(M) = (M - 1) / (2 M) < 1 with E(B(M)) < M for every M > 1
     - Two-sector competition Z_disorder = M · E(-β·S) · Z_order:
       * disorder_fraction_formula: Z_disorder / (Z_order + Z_disorder) = 1 / (1 + E(β·S) / M) ∈ (0, 1)
       * disorder_dominance_over_half: M > E(β·S) ↔ Z_disorder / Z_total > 1/2
       * disorder_dominance_ratio_monotone: monotone in M, antitone in β·S (strict & non-strict)
       * stiffness_dominance_suppresses_disorder: E(β·S) ≥ K·M ⇒ Z_disorder / Z_total ≤ 1 / (1 + K)

  2. Microscopic vs. Macroscopic Inversion (L = 1 vs. Coarse-Grained L_cross(β)):
     Connected directly to ThickMonopole.lean:
     - micro_stiffness_beats_disorder: at L = 1, for any fixed M > 0 and bare β ≥ M,
       every thin m_c = -1 monopole satisfies E(β·S_thin) > M and disorderFraction < 1/2
     - macro_disorder_beats_stiffness: for ANY arbitrarily large β > 0 and ANY M > 1,
       at L = matchedBlockingScale β ((M - 1)/(2 M)), explicitThickMonopole L retains
       exact m_c = -1 while E(β·S_thick(L)) < M and disorderFraction > 1/2
     - micro_to_macro_inversion: simultaneous L = 1 vs. L = L_cross(β) phase inversion

  3. Coarse-Grained Disorder Threshold (β_eff(L) < β_crit) → Continuum Mass Gap
     & SU(2) vs. U(1) Disorder-Budget Advantage:
     Connected directly to LockingC1.lean, ContinuumLimit.lean, and HaarShiftNonAbelian.lean:
     - coarse_grained_disorder_gives_lattice_gap: β_eff(L) ≤ W.β_strong < β_crit ⇒ Δ_lat ≥ c_disorder / L
     - dimensional_transmutation_gives_continuum_gap: a · L_cross(a) ≤ R_phys ⇒ Δ_phys ≥ c_disorder / R_phys > 0,
       constructing ContinuumLimit.UniformGapWitness and ruling out Footnote 2 collapse
     - su2_transverse_disorder_advantage: SU(2) transverse commutator screening strictly lowers
       stiffness β·S below rigid Abelian U(1), opening an explicit disorder-dominance window where
       SU(2) has disorderFraction > 1/2 while U(1) remains frozen at disorderFraction < 1/2

  4. Honest Continuum Frontier (DisorderDominanceFrontier):
     Packages the single remaining 4D non-perturbative Haar-measure hypothesis and
     unconditionally discharges NonAbelianSofteningFrontier, VortexCondensationFrontier,
     SO3AveragedGapFrontier, UniformGapWitness, and ¬ TendsToZero L_seq.Δ_phys.

  Pure Lean 4 (v4.37.0-rc1), ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide.
-/

import YMNative.HaarShiftNonAbelian

namespace YMNative

/-! ### Local Rat Arithmetic Helpers -/

private theorem dd_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem dd_mul_one_div_self {a : Rat} (ha : 0 < a) : a * (1 / a) = 1 := by
  rw [Rat.div_def]
  have : a * (1 * a⁻¹) = a * a⁻¹ := by grind
  rw [this]
  exact Rat.mul_inv_cancel a (by grind)

private theorem dd_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 : 0 ≤ (b - a) * (a⁻¹ * b⁻¹) :=
    Rat.mul_nonneg (by grind) (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ha))
      (Rat.le_of_lt (Rat.inv_pos.mpr hb)))
  have hca : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have hcb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have heq : (b - a) * (a⁻¹ * b⁻¹) = a⁻¹ - b⁻¹ := by
    have hL : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
      have : b * (a⁻¹ * b⁻¹) = (b * b⁻¹) * a⁻¹ := by grind
      rw [this, hcb]; grind
    have hR : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
      have : a * (a⁻¹ * b⁻¹) = (a * a⁻¹) * b⁻¹ := by grind
      rw [this, hca]; grind
    grind
  grind

private theorem dd_inv_lt_inv {a b : Rat} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 : 0 < (b - a) * (a⁻¹ * b⁻¹) :=
    Rat.mul_pos (by grind) (Rat.mul_pos (Rat.inv_pos.mpr ha) (Rat.inv_pos.mpr hb))
  have hca : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have hcb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have heq : (b - a) * (a⁻¹ * b⁻¹) = a⁻¹ - b⁻¹ := by
    have hL : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
      have : b * (a⁻¹ * b⁻¹) = (b * b⁻¹) * a⁻¹ := by grind
      rw [this, hcb]; grind
    have hR : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
      have : a * (a⁻¹ * b⁻¹) = (a * a⁻¹) * b⁻¹ := by grind
      rw [this, hca]; grind
    grind
  grind

private theorem dd_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  have hdiff : 0 ≤ (b - a) * c⁻¹ := Rat.mul_nonneg (by grind) hinv
  grind

private theorem dd_div_lt_div_of_lt_left {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a / c < b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have hdiff : 0 < (b - a) * c⁻¹ := Rat.mul_pos (by grind) hinv
  grind

private theorem dd_div_le_div_of_le_right {a b c : Rat} (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : c⁻¹ ≤ b⁻¹ := dd_inv_le_inv hb hbc
  have hdiff : 0 ≤ a * (b⁻¹ - c⁻¹) := Rat.mul_nonneg (Rat.le_of_lt ha) (by grind)
  grind

private theorem dd_div_lt_div_of_lt_right {a b c : Rat} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : c⁻¹ < b⁻¹ := dd_inv_lt_inv hb hbc
  have hdiff : 0 < a * (b⁻¹ - c⁻¹) := Rat.mul_pos ha (by grind)
  grind

private theorem dd_mul_le_mul_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have : 0 ≤ a * (c - b) := Rat.mul_nonneg ha (by grind)
  grind

private theorem dd_mul_lt_mul_left {a b c : Rat} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  have : 0 < a * (c - b) := Rat.mul_pos ha (by grind)
  grind

private theorem dd_natCast_pos {n : Nat} (hn : 1 ≤ n) : (0 : Rat) < (n : Rat) := by
  have h : (0 : Nat) < n := by omega
  exact_mod_cast h

/-! ### Part 0 — Sharp Derived Bounds on ExpModel (Zero Extra Axioms) -/

/-- Strict monotonicity of E : Rat → Rat, derived directly from E_pos and E_convex_tangent. -/
theorem ExpModel.E_strict_mono (E_mod : ExpModel) {x y : Rat} (hxy : x < y) :
    E_mod.E x < E_mod.E y := by
  have ht := E_mod.E_convex_tangent x y
  have hpos := E_mod.E_pos x
  have h1 : E_mod.E x < E_mod.E x * (1 + (y - x)) := by
    have hmul : 0 < E_mod.E x * (y - x) := Rat.mul_pos hpos (by grind)
    grind
  exact rat_lt_of_lt_of_le h1 ht

/-- Exact local rational upper bound for exp(x) on (-∞, 1):
    for every x < 1, E(x) ≤ 1 / (1 - x).
    Derived with ZERO extra axioms from 1 - x = 1 + (-x) ≤ E(-x) = E(x)⁻¹. -/
theorem ExpModel.E_le_inv_one_sub (E_mod : ExpModel) {x : Rat} (hx : x < 1) :
    E_mod.E x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ E_mod.E (-x) := by
    have h := E_mod.E_one_add_le (-x)
    grind
  rw [E_mod.E_neg] at h1
  have h1mx : 0 < 1 - x := by grind
  have hinv := dd_inv_le_inv h1mx h1
  have hEx : 0 < E_mod.E x := E_mod.E_pos x
  have hinv_inv : ((E_mod.E x)⁻¹)⁻¹ = E_mod.E x := by
    have hpos_inv : 0 < (E_mod.E x)⁻¹ := Rat.inv_pos.mpr hEx
    have hc1 : E_mod.E x * (E_mod.E x)⁻¹ = 1 := Rat.mul_inv_cancel (E_mod.E x) (by grind)
    have hc2 : (E_mod.E x)⁻¹ * ((E_mod.E x)⁻¹)⁻¹ = 1 :=
      Rat.mul_inv_cancel (E_mod.E x)⁻¹ (by grind)
    have hdiff : (E_mod.E x)⁻¹ * (((E_mod.E x)⁻¹)⁻¹ - E_mod.E x) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  rw [hinv_inv] at hinv
  rw [Rat.div_def]
  grind

/-- Explicit constructive action budget B(M) = (M - 1) / (2 M) for any disorder
    multiplicity M > 1. -/
def disorderBudget (M : Rat) : Rat := (M - 1) / (2 * M)

theorem disorderBudget_pos {M : Rat} (hM : 1 < M) : 0 < disorderBudget M := by
  unfold disorderBudget
  exact dd_div_pos (by grind) (by grind)

theorem disorderBudget_lt_one {M : Rat} (hM : 1 < M) : disorderBudget M < 1 := by
  unfold disorderBudget
  have h2M : 0 < 2 * M := by grind
  rw [Rat.div_def]
  have hc : (2 * M) * (2 * M)⁻¹ = 1 := Rat.mul_inv_cancel (2 * M) (by grind)
  have hpos : 0 < (M + 1) * (2 * M)⁻¹ := Rat.mul_pos (by grind) (Rat.inv_pos.mpr h2M)
  have heq : (M + 1) * (2 * M)⁻¹ = 1 - (M - 1) * (2 * M)⁻¹ := by
    have : (M + 1) * (2 * M)⁻¹ + (M - 1) * (2 * M)⁻¹ = (2 * M) * (2 * M)⁻¹ := by grind
    rw [hc] at this; grind
  grind

/-- Constructive Exponential Budget Bound: for ANY disorder multiplicity M > 1,
    the explicit rational budget B = disorderBudget M satisfies E(B) < M. -/
theorem ExpModel.E_disorderBudget_lt (E_mod : ExpModel) {M : Rat} (hM : 1 < M) :
    E_mod.E (disorderBudget M) < M := by
  have hBlt : disorderBudget M < 1 := disorderBudget_lt_one hM
  have hle : E_mod.E (disorderBudget M) ≤ 1 / (1 - disorderBudget M) :=
    E_mod.E_le_inv_one_sub hBlt
  have h2M : 0 < 2 * M := by grind
  have hMp1 : 0 < M + 1 := by grind
  have hc2M : (2 * M) * (2 * M)⁻¹ = 1 := Rat.mul_inv_cancel (2 * M) (by grind)
  have h1mB : 1 - disorderBudget M = (M + 1) / (2 * M) := by
    unfold disorderBudget
    rw [Rat.div_def, Rat.div_def]
    have : (M + 1) * (2 * M)⁻¹ + (M - 1) * (2 * M)⁻¹ = (2 * M) * (2 * M)⁻¹ := by grind
    rw [hc2M] at this; grind
  have hinv_eq : 1 / (1 - disorderBudget M) = (2 * M) / (M + 1) := by
    rw [h1mB]
    have hpos : 0 < (M + 1) / (2 * M) := dd_div_pos hMp1 h2M
    have hprod : ((M + 1) / (2 * M)) * ((2 * M) / (M + 1)) = 1 := by
      rw [Rat.div_def, Rat.div_def]
      have hcMp1 : (M + 1) * (M + 1)⁻¹ = 1 := Rat.mul_inv_cancel (M + 1) (by grind)
      have : ((M + 1) * (2 * M)⁻¹) * ((2 * M) * (M + 1)⁻¹) =
          ((M + 1) * (M + 1)⁻¹) * ((2 * M) * (2 * M)⁻¹) := by grind
      rw [this, hcMp1, hc2M]; grind
    have hc : ((M + 1) / (2 * M)) * (1 / ((M + 1) / (2 * M))) = 1 :=
      dd_mul_one_div_self hpos
    have hdiff : ((M + 1) / (2 * M)) * (1 / ((M + 1) / (2 * M)) - (2 * M) / (M + 1)) = 0 := by
      grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  have hlt : (2 * M) / (M + 1) < M := by
    rw [Rat.div_def]
    have hcMp1 : (M + 1) * (M + 1)⁻¹ = 1 := Rat.mul_inv_cancel (M + 1) (by grind)
    have hpos : 0 < (M * (M - 1)) * (M + 1)⁻¹ :=
      Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (Rat.inv_pos.mpr hMp1)
    have heq : (M * (M - 1)) * (M + 1)⁻¹ = M - (2 * M) * (M + 1)⁻¹ := by
      have : (M * (M - 1)) * (M + 1)⁻¹ + (2 * M) * (M + 1)⁻¹ =
          M * ((M + 1) * (M + 1)⁻¹) := by grind
      rw [hcMp1] at this; grind
    grind
  rw [hinv_eq] at hle
  exact rat_lt_of_le_of_lt hle hlt

/-! ### Part 1 — Entropy-vs-Energy ("Disorder > Stiffness") Partition Function Inequalities -/

/-- Closed-form disordered-sector fraction as a function of disorder multiplicity M > 0
    and interaction stiffness penalty βS:
      f(M, βS) = 1 / (1 + E(βS) / M). -/
def disorderFractionFn (E_mod : ExpModel) (M βS : Rat) : Rat :=
  1 / (1 + E_mod.E βS / M)

/-- Two-sector partition function competing an ordered/stiff sector (Z_order)
    against a disordered/irregular sector (multiplicity M > 0, Boltzmann penalty E(-β·S)):
      Z_disorder = M · E(-β·S) · Z_order. -/
structure TwoSectorPartition (E_mod : ExpModel) where
  Z_order : Rat
  Z_disorder : Rat
  multiplicity : Rat
  stiffness : Rat
  hZ_order_pos : 0 < Z_order
  hM_pos : 0 < multiplicity
  hWeight : Z_disorder = multiplicity * E_mod.E (-stiffness) * Z_order

/-- Total partition function Z_total = Z_order + Z_disorder. -/
def TwoSectorPartition.Z_total {E_mod : ExpModel} (P : TwoSectorPartition E_mod) : Rat :=
  P.Z_order + P.Z_disorder

/-- Disordered-sector probability Z_disorder / (Z_order + Z_disorder). -/
def TwoSectorPartition.disorderFraction {E_mod : ExpModel} (P : TwoSectorPartition E_mod) : Rat :=
  P.Z_disorder / P.Z_total

/-- Ordered-sector probability Z_order / (Z_order + Z_disorder). -/
def TwoSectorPartition.orderFraction {E_mod : ExpModel} (P : TwoSectorPartition E_mod) : Rat :=
  P.Z_order / P.Z_total

theorem TwoSectorPartition.Z_disorder_pos {E_mod : ExpModel} (P : TwoSectorPartition E_mod) :
    0 < P.Z_disorder := by
  rw [P.hWeight]
  exact Rat.mul_pos (Rat.mul_pos P.hM_pos (E_mod.E_pos (-P.stiffness))) P.hZ_order_pos

theorem TwoSectorPartition.Z_total_pos {E_mod : ExpModel} (P : TwoSectorPartition E_mod) :
    0 < P.Z_total := by
  unfold TwoSectorPartition.Z_total
  have h1 := P.hZ_order_pos
  have h2 := P.Z_disorder_pos
  grind

/-- Exact Partition-Fraction Formula:
    1. Z_disorder / (Z_order + Z_disorder) = 1 / (1 + E(β·S) / M)
    2. Strictly bounded in (0, 1)
    3. orderFraction + disorderFraction = 1. -/
theorem disorder_fraction_formula {E_mod : ExpModel} (P : TwoSectorPartition E_mod) :
    P.disorderFraction = disorderFractionFn E_mod P.multiplicity P.stiffness ∧
    0 < P.disorderFraction ∧ P.disorderFraction < 1 ∧
    P.orderFraction + P.disorderFraction = 1 := by
  have hZo : 0 < P.Z_order := P.hZ_order_pos
  have hZd : 0 < P.Z_disorder := P.Z_disorder_pos
  have hZt : 0 < P.Z_total := P.Z_total_pos
  have hM : 0 < P.multiplicity := P.hM_pos
  have hE : 0 < E_mod.E P.stiffness := E_mod.E_pos P.stiffness
  have hden_pos : 0 < 1 + E_mod.E P.stiffness / P.multiplicity := by
    have hq : 0 < E_mod.E P.stiffness / P.multiplicity := dd_div_pos hE hM
    grind
  have hratio : P.Z_order / P.Z_disorder = E_mod.E P.stiffness / P.multiplicity := by
    have hEc : E_mod.E P.stiffness * E_mod.E (-P.stiffness) = 1 := by
      rw [E_mod.E_neg]
      exact Rat.mul_inv_cancel (E_mod.E P.stiffness) (by grind)
    have hMc : P.multiplicity * P.multiplicity⁻¹ = 1 :=
      Rat.mul_inv_cancel P.multiplicity (by grind)
    have hZdc : P.Z_disorder * P.Z_disorder⁻¹ = 1 :=
      Rat.mul_inv_cancel P.Z_disorder (by grind)
    have hprod : P.Z_disorder * (E_mod.E P.stiffness / P.multiplicity) = P.Z_order := by
      rw [P.hWeight, Rat.div_def]
      have : (P.multiplicity * E_mod.E (-P.stiffness) * P.Z_order) *
          (E_mod.E P.stiffness * P.multiplicity⁻¹) =
          (P.multiplicity * P.multiplicity⁻¹) *
          (E_mod.E P.stiffness * E_mod.E (-P.stiffness)) * P.Z_order := by grind
      rw [this, hMc, hEc]; grind
    have hdiff : P.Z_disorder * (P.Z_order / P.Z_disorder - E_mod.E P.stiffness / P.multiplicity) = 0 := by
      have h1 : P.Z_disorder * (P.Z_order / P.Z_disorder) = P.Z_order := by
        rw [Rat.div_def]
        have : P.Z_disorder * (P.Z_order * P.Z_disorder⁻¹) =
            P.Z_order * (P.Z_disorder * P.Z_disorder⁻¹) := by grind
        rw [this, hZdc]; grind
      grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  have hformula : P.disorderFraction = disorderFractionFn E_mod P.multiplicity P.stiffness := by
    unfold TwoSectorPartition.disorderFraction disorderFractionFn TwoSectorPartition.Z_total
    have hZtc : (P.Z_order + P.Z_disorder) * (P.Z_order + P.Z_disorder)⁻¹ = 1 :=
      Rat.mul_inv_cancel (P.Z_order + P.Z_disorder) (by grind)
    have h1 : P.Z_order + P.Z_disorder =
        P.Z_disorder * (1 + E_mod.E P.stiffness / P.multiplicity) := by
      have hprod : P.Z_disorder * (E_mod.E P.stiffness / P.multiplicity) = P.Z_order := by
        rw [← hratio, Rat.div_def]
        have hZdc : P.Z_disorder * P.Z_disorder⁻¹ = 1 :=
          Rat.mul_inv_cancel P.Z_disorder (by grind)
        have : P.Z_disorder * (P.Z_order * P.Z_disorder⁻¹) =
            P.Z_order * (P.Z_disorder * P.Z_disorder⁻¹) := by grind
        rw [this, hZdc]; grind
      grind
    have hdc : (1 + E_mod.E P.stiffness / P.multiplicity) *
        (1 + E_mod.E P.stiffness / P.multiplicity)⁻¹ = 1 :=
      Rat.mul_inv_cancel (1 + E_mod.E P.stiffness / P.multiplicity) (by grind)
    have hdiff : (P.Z_order + P.Z_disorder) *
        (P.Z_disorder / (P.Z_order + P.Z_disorder) -
         1 / (1 + E_mod.E P.stiffness / P.multiplicity)) = 0 := by
      have hA : (P.Z_order + P.Z_disorder) * (P.Z_disorder / (P.Z_order + P.Z_disorder)) =
          P.Z_disorder := by
        rw [Rat.div_def]
        have : (P.Z_order + P.Z_disorder) * (P.Z_disorder * (P.Z_order + P.Z_disorder)⁻¹) =
            P.Z_disorder * ((P.Z_order + P.Z_disorder) * (P.Z_order + P.Z_disorder)⁻¹) := by grind
        rw [this, hZtc]; grind
      have hB : (P.Z_order + P.Z_disorder) * (1 / (1 + E_mod.E P.stiffness / P.multiplicity)) =
          P.Z_disorder := by
        rw [h1]
        have hself : (1 + E_mod.E P.stiffness / P.multiplicity) *
            (1 / (1 + E_mod.E P.stiffness / P.multiplicity)) = 1 :=
          dd_mul_one_div_self hden_pos
        have : P.Z_disorder * (1 + E_mod.E P.stiffness / P.multiplicity) *
            (1 / (1 + E_mod.E P.stiffness / P.multiplicity)) =
            P.Z_disorder * ((1 + E_mod.E P.stiffness / P.multiplicity) *
            (1 / (1 + E_mod.E P.stiffness / P.multiplicity))) := by grind
        rw [this, hself]; grind
      grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  have hpos : 0 < P.disorderFraction := dd_div_pos hZd hZt
  have hlt1 : P.disorderFraction < 1 := by
    unfold TwoSectorPartition.disorderFraction TwoSectorPartition.Z_total
    rw [Rat.div_def]
    have hZtc : (P.Z_order + P.Z_disorder) * (P.Z_order + P.Z_disorder)⁻¹ = 1 :=
      Rat.mul_inv_cancel (P.Z_order + P.Z_disorder) (by grind)
    have hdiff : 0 < P.Z_order * (P.Z_order + P.Z_disorder)⁻¹ :=
      Rat.mul_pos hZo (Rat.inv_pos.mpr hZt)
    have heq : P.Z_order * (P.Z_order + P.Z_disorder)⁻¹ =
        1 - P.Z_disorder * (P.Z_order + P.Z_disorder)⁻¹ := by
      have : P.Z_order * (P.Z_order + P.Z_disorder)⁻¹ +
          P.Z_disorder * (P.Z_order + P.Z_disorder)⁻¹ =
          (P.Z_order + P.Z_disorder) * (P.Z_order + P.Z_disorder)⁻¹ := by grind
      rw [hZtc] at this; grind
    grind
  have hsum : P.orderFraction + P.disorderFraction = 1 := by
    unfold TwoSectorPartition.orderFraction TwoSectorPartition.disorderFraction TwoSectorPartition.Z_total
    rw [Rat.div_def, Rat.div_def]
    have hZtc : (P.Z_order + P.Z_disorder) * (P.Z_order + P.Z_disorder)⁻¹ = 1 :=
      Rat.mul_inv_cancel (P.Z_order + P.Z_disorder) (by grind)
    have : P.Z_order * (P.Z_order + P.Z_disorder)⁻¹ +
        P.Z_disorder * (P.Z_order + P.Z_disorder)⁻¹ =
        (P.Z_order + P.Z_disorder) * (P.Z_order + P.Z_disorder)⁻¹ := by grind
    rw [this, hZtc]
  exact ⟨hformula, hpos, hlt1, hsum⟩

/-- Exact Disorder-Dominance Equivalence ("只要不规则大于相互作用力"):
    For any M > 0 and stiffness βS:
      E(βS) < M  ↔  1/2 < disorderFractionFn E_mod M βS. -/
theorem disorderFractionFn_gt_half_iff (E_mod : ExpModel) {M βS : Rat} (hM : 0 < M) :
    E_mod.E βS < M ↔ 1 / 2 < disorderFractionFn E_mod M βS := by
  unfold disorderFractionFn
  have hE : 0 < E_mod.E βS := E_mod.E_pos βS
  have hq_pos : 0 < E_mod.E βS / M := dd_div_pos hE hM
  have hden : 0 < 1 + E_mod.E βS / M := by grind
  have hMc : M * M⁻¹ = 1 := Rat.mul_inv_cancel M (by grind)
  constructor
  · intro hlt
    have hq_lt1 : E_mod.E βS / M < 1 := by
      rw [Rat.div_def]
      have hpos : 0 < (M - E_mod.E βS) * M⁻¹ := Rat.mul_pos (by grind) (Rat.inv_pos.mpr hM)
      have heq : (M - E_mod.E βS) * M⁻¹ = 1 - E_mod.E βS * M⁻¹ := by
        have : (M - E_mod.E βS) * M⁻¹ + E_mod.E βS * M⁻¹ = M * M⁻¹ := by grind
        rw [hMc] at this; grind
      grind
    have hden_lt2 : 1 + E_mod.E βS / M < 2 := by grind
    exact dd_div_lt_div_of_lt_right (by decide) hden hden_lt2
  · intro hgt
    have hden_lt2 : 1 + E_mod.E βS / M < 2 := by
      if hlt : 1 + E_mod.E βS / M < 2 then
        exact hlt
      else
        have h2le : 2 ≤ 1 + E_mod.E βS / M := by grind
        have hle : 1 / (1 + E_mod.E βS / M) ≤ 1 / 2 :=
          dd_div_le_div_of_le_right (by decide) (by decide) h2le
        grind
    have hq_lt1 : E_mod.E βS / M < 1 := by grind
    have hpos : 0 < M * (1 - E_mod.E βS / M) := Rat.mul_pos hM (by grind)
    have hcancel : M * (E_mod.E βS / M) = E_mod.E βS := by
      rw [Rat.div_def]
      have : M * (E_mod.E βS * M⁻¹) = E_mod.E βS * (M * M⁻¹) := by grind
      rw [this, hMc]; grind
    grind

/-- **Disorder Dominance Over Half ("只要不规则大于相互作用力")**:
    Whenever disorder multiplicity M strictly beats stiffness E(β·S),
    the disordered sector strictly dominates the partition function (> 1/2). -/
theorem disorder_dominance_over_half {E_mod : ExpModel} (P : TwoSectorPartition E_mod)
    (hdom : E_mod.E P.stiffness < P.multiplicity) :
    1 / 2 < P.disorderFraction := by
  rw [(disorder_fraction_formula P).1]
  exact (disorderFractionFn_gt_half_iff E_mod P.hM_pos).mp hdom

/-- Reverse direction: if stiffness strictly beats disorder (M < E(β·S)),
    the disordered fraction is strictly below 1/2. -/
theorem stiffness_beats_disorder_lt_half {E_mod : ExpModel} (P : TwoSectorPartition E_mod)
    (hstiff : P.multiplicity < E_mod.E P.stiffness) :
    P.disorderFraction < 1 / 2 := by
  rw [(disorder_fraction_formula P).1]
  unfold disorderFractionFn
  have hM : 0 < P.multiplicity := P.hM_pos
  have hMc : P.multiplicity * P.multiplicity⁻¹ = 1 := Rat.mul_inv_cancel P.multiplicity (by grind)
  have hq_gt1 : 1 < E_mod.E P.stiffness / P.multiplicity := by
    rw [Rat.div_def]
    have hpos : 0 < (E_mod.E P.stiffness - P.multiplicity) * P.multiplicity⁻¹ :=
      Rat.mul_pos (by grind) (Rat.inv_pos.mpr hM)
    have heq : (E_mod.E P.stiffness - P.multiplicity) * P.multiplicity⁻¹ =
        E_mod.E P.stiffness * P.multiplicity⁻¹ - 1 := by
      have : (E_mod.E P.stiffness - P.multiplicity) * P.multiplicity⁻¹ +
          P.multiplicity * P.multiplicity⁻¹ = E_mod.E P.stiffness * P.multiplicity⁻¹ := by grind
      rw [hMc] at this; grind
    grind
  exact dd_div_lt_div_of_lt_right (by decide) (by decide) (by grind)

/-- Exact threshold equality: when M = E(β·S), disordered and ordered sectors split 50/50. -/
theorem disorder_dominance_threshold_half {E_mod : ExpModel} (P : TwoSectorPartition E_mod)
    (heq : P.multiplicity = E_mod.E P.stiffness) :
    P.disorderFraction = 1 / 2 := by
  rw [(disorder_fraction_formula P).1]
  unfold disorderFractionFn
  have hM : 0 < P.multiplicity := P.hM_pos
  have hq : E_mod.E P.stiffness / P.multiplicity = 1 := by
    rw [← heq, Rat.div_def]
    exact Rat.mul_inv_cancel P.multiplicity (by grind)
  rw [hq]; grind

/-- **Monotonicity of Disorder Fraction**:
    1. Increasing disorder multiplicity M strictly increases disorderFractionFn.
    2. Decreasing interaction stiffness βS strictly increases disorderFractionFn.
    3. Combined non-strict monotonicity for TwoSectorPartition. -/
theorem disorderFractionFn_strict_mono_M (E_mod : ExpModel) {M₁ M₂ βS : Rat}
    (hM₁ : 0 < M₁) (hM : M₁ < M₂) :
    disorderFractionFn E_mod M₁ βS < disorderFractionFn E_mod M₂ βS := by
  unfold disorderFractionFn
  have hE : 0 < E_mod.E βS := E_mod.E_pos βS
  have hM₂ : 0 < M₂ := by grind
  have hq : E_mod.E βS / M₂ < E_mod.E βS / M₁ := dd_div_lt_div_of_lt_right hE hM₁ hM
  have hden₂ : 0 < 1 + E_mod.E βS / M₂ := by
    have : 0 < E_mod.E βS / M₂ := dd_div_pos hE hM₂
    grind
  exact dd_div_lt_div_of_lt_right (by decide) hden₂ (by grind)

theorem disorderFractionFn_strict_anti_stiffness (E_mod : ExpModel) {M βS₁ βS₂ : Rat}
    (hM : 0 < M) (hS : βS₂ < βS₁) :
    disorderFractionFn E_mod M βS₁ < disorderFractionFn E_mod M βS₂ := by
  unfold disorderFractionFn
  have hElt : E_mod.E βS₂ < E_mod.E βS₁ := E_mod.E_strict_mono hS
  have hq : E_mod.E βS₂ / M < E_mod.E βS₁ / M := dd_div_lt_div_of_lt_left hElt hM
  have hden₂ : 0 < 1 + E_mod.E βS₂ / M := by
    have : 0 < E_mod.E βS₂ / M := dd_div_pos (E_mod.E_pos βS₂) hM
    grind
  exact dd_div_lt_div_of_lt_right (by decide) hden₂ (by grind)

theorem disorder_dominance_ratio_monotone {E_mod : ExpModel}
    (P₁ P₂ : TwoSectorPartition E_mod)
    (hM : P₁.multiplicity ≤ P₂.multiplicity)
    (hS : P₂.stiffness ≤ P₁.stiffness) :
    P₁.disorderFraction ≤ P₂.disorderFraction := by
  rw [(disorder_fraction_formula P₁).1, (disorder_fraction_formula P₂).1]
  unfold disorderFractionFn
  have hE₂ : 0 < E_mod.E P₂.stiffness := E_mod.E_pos P₂.stiffness
  have hEle : E_mod.E P₂.stiffness ≤ E_mod.E P₁.stiffness := E_mod.E_mono hS
  have h1 : E_mod.E P₂.stiffness / P₂.multiplicity ≤ E_mod.E P₂.stiffness / P₁.multiplicity :=
    dd_div_le_div_of_le_right hE₂ P₁.hM_pos hM
  have h2 : E_mod.E P₂.stiffness / P₁.multiplicity ≤ E_mod.E P₁.stiffness / P₁.multiplicity :=
    dd_div_le_div_of_le_left hEle P₁.hM_pos
  have hden₂ : 0 < 1 + E_mod.E P₂.stiffness / P₂.multiplicity := by
    have : 0 < E_mod.E P₂.stiffness / P₂.multiplicity := dd_div_pos hE₂ P₂.hM_pos
    grind
  exact dd_div_le_div_of_le_right (by decide) hden₂ (by grind)

/-- **Stiffness Dominance Suppresses Disorder**:
    Whenever stiffness exceeds multiplicity by a factor K > 0 (K · M ≤ E(β·S)),
    the disordered fraction is suppressed below 1 / (1 + K). -/
theorem stiffness_dominance_suppresses_disorder {E_mod : ExpModel}
    (P : TwoSectorPartition E_mod) {K : Rat} (hK : 0 < K)
    (hsup : K * P.multiplicity ≤ E_mod.E P.stiffness) :
    P.disorderFraction ≤ 1 / (1 + K) := by
  rw [(disorder_fraction_formula P).1]
  unfold disorderFractionFn
  have hM : 0 < P.multiplicity := P.hM_pos
  have hMc : P.multiplicity * P.multiplicity⁻¹ = 1 := Rat.mul_inv_cancel P.multiplicity (by grind)
  have hq : K ≤ E_mod.E P.stiffness / P.multiplicity := by
    have h1 : (K * P.multiplicity) / P.multiplicity ≤ E_mod.E P.stiffness / P.multiplicity :=
      dd_div_le_div_of_le_left hsup hM
    have hcancel : (K * P.multiplicity) / P.multiplicity = K := by
      rw [Rat.div_def]
      have : K * P.multiplicity * P.multiplicity⁻¹ = K * (P.multiplicity * P.multiplicity⁻¹) := by
        grind
      rw [this, hMc]; grind
    rw [hcancel] at h1
    exact h1
  exact dd_div_le_div_of_le_right (by decide) (by grind) (by grind)

/-- **Strong Disorder Dominance**:
    Conversely, whenever disorder exceeds stiffness by a factor K > 0 (K · E(β·S) ≤ M),
    the disordered fraction is pushed at least to K / (1 + K). -/
theorem strong_disorder_dominance_floor {E_mod : ExpModel}
    (P : TwoSectorPartition E_mod) {K : Rat} (hK : 0 < K)
    (hdom : K * E_mod.E P.stiffness ≤ P.multiplicity) :
    K / (1 + K) ≤ P.disorderFraction := by
  rw [(disorder_fraction_formula P).1]
  unfold disorderFractionFn
  have hM : 0 < P.multiplicity := P.hM_pos
  have hE : 0 < E_mod.E P.stiffness := E_mod.E_pos P.stiffness
  have hKc : K * K⁻¹ = 1 := Rat.mul_inv_cancel K (by grind)
  have hq : E_mod.E P.stiffness / P.multiplicity ≤ 1 / K := by
    have h1 : E_mod.E P.stiffness / P.multiplicity ≤
        E_mod.E P.stiffness / (K * E_mod.E P.stiffness) :=
      dd_div_le_div_of_le_right hE (Rat.mul_pos hK hE) hdom
    have hsimp : E_mod.E P.stiffness / (K * E_mod.E P.stiffness) = 1 / K := by
      have hpos : 0 < K * E_mod.E P.stiffness := Rat.mul_pos hK hE
      have hc1 : (K * E_mod.E P.stiffness) * (E_mod.E P.stiffness / (K * E_mod.E P.stiffness)) =
          E_mod.E P.stiffness := by
        rw [Rat.div_def]
        have hcc : (K * E_mod.E P.stiffness) * (K * E_mod.E P.stiffness)⁻¹ = 1 :=
          Rat.mul_inv_cancel (K * E_mod.E P.stiffness) (by grind)
        have : (K * E_mod.E P.stiffness) * (E_mod.E P.stiffness * (K * E_mod.E P.stiffness)⁻¹) =
            E_mod.E P.stiffness * ((K * E_mod.E P.stiffness) * (K * E_mod.E P.stiffness)⁻¹) := by
          grind
        rw [this, hcc]; grind
      have hc2 : (K * E_mod.E P.stiffness) * (1 / K) = E_mod.E P.stiffness := by
        rw [Rat.div_def]
        have : (K * E_mod.E P.stiffness) * (1 * K⁻¹) =
            (K * K⁻¹) * E_mod.E P.stiffness := by grind
        rw [this, hKc]; grind
      have hdiff : (K * E_mod.E P.stiffness) *
          (E_mod.E P.stiffness / (K * E_mod.E P.stiffness) - 1 / K) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hdiff with hz | hz
      · exfalso; grind
      · grind
    rw [hsimp] at h1
    exact h1
  have hden : 0 < 1 + E_mod.E P.stiffness / P.multiplicity := by
    have : 0 < E_mod.E P.stiffness / P.multiplicity := dd_div_pos hE hM
    grind
  have hstep : 1 / (1 + 1 / K) ≤ 1 / (1 + E_mod.E P.stiffness / P.multiplicity) :=
    dd_div_le_div_of_le_right (by decide) hden (by grind)
  have hident : 1 / (1 + 1 / K) = K / (1 + K) := by
    have h1pK : 0 < 1 + K := by grind
    have h1p1K : 0 < 1 + 1 / K := by
      have : 0 < 1 / K := dd_div_pos (by decide) hK
      grind
    have hprod : (1 + 1 / K) * (K / (1 + K)) = 1 := by
      rw [Rat.div_def, Rat.div_def]
      have h1pKc : (1 + K) * (1 + K)⁻¹ = 1 := Rat.mul_inv_cancel (1 + K) (by grind)
      have : (1 + 1 * K⁻¹) * (K * (1 + K)⁻¹) =
          (K + K * K⁻¹) * (1 + K)⁻¹ := by grind
      rw [this, hKc]
      have : (K + 1) * (1 + K)⁻¹ = (1 + K) * (1 + K)⁻¹ := by grind
      rw [this, h1pKc]
    have hc : (1 + 1 / K) * (1 / (1 + 1 / K)) = 1 := dd_mul_one_div_self h1p1K
    have hdiff : (1 + 1 / K) * (1 / (1 + 1 / K) - K / (1 + K)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  rw [hident] at hstep
  exact hstep

/-! ### Part 2 — Microscopic vs. Macroscopic Inversion (L = 1 vs. Coarse-Grained L_cross(β)) -/

/-- **Microscopic Stiffness Beats Disorder (L = 1)**:
    At microscopic scale L = 1, for ANY thin m_c = -1 monopole cube c, ANY fixed disorder
    multiplicity M > 0, and ANY bare coupling β ≥ M:
    1. Stiffness strictly beats disorder: M < E(β · S_thin).
    2. The disordered fraction is strictly below 1/2: disorderFractionFn E_mod M (β · S_thin) < 1/2. -/
theorem micro_stiffness_beats_disorder (E_mod : ExpModel) (c : CubeConfig)
    (hm : monopoleCharge c = -1) {M β : Rat} (hM : 0 < M) (hβM : M ≤ β) :
    M < E_mod.E (β * cubeTotalAction c) ∧
    disorderFractionFn E_mod M (β * cubeTotalAction c) < 1 / 2 := by
  have hβ : 0 < β := by grind
  have hpen : β < β * cubeTotalAction c := thin_monopole_boltzmann_penalty_gt_beta c hm hβ
  have h1 : 1 + β * cubeTotalAction c ≤ E_mod.E (β * cubeTotalAction c) :=
    E_mod.E_one_add_le (β * cubeTotalAction c)
  have hMlt : M < E_mod.E (β * cubeTotalAction c) := by grind
  refine ⟨hMlt, ?_⟩
  unfold disorderFractionFn
  have hMc : M * M⁻¹ = 1 := Rat.mul_inv_cancel M (by grind)
  have hq_gt1 : 1 < E_mod.E (β * cubeTotalAction c) / M := by
    rw [Rat.div_def]
    have hpos : 0 < (E_mod.E (β * cubeTotalAction c) - M) * M⁻¹ :=
      Rat.mul_pos (by grind) (Rat.inv_pos.mpr hM)
    have heq : (E_mod.E (β * cubeTotalAction c) - M) * M⁻¹ =
        E_mod.E (β * cubeTotalAction c) * M⁻¹ - 1 := by
      have : (E_mod.E (β * cubeTotalAction c) - M) * M⁻¹ + M * M⁻¹ =
          E_mod.E (β * cubeTotalAction c) * M⁻¹ := by grind
      rw [hMc] at this; grind
    grind
  exact dd_div_lt_div_of_lt_right (by decide) (by decide) (by grind)

/-- Quantitative suppression of microscopic L = 1 monopoles at large bare β:
    for any K > 0, once β ≥ K · M, the microscopic disordered fraction is ≤ 1 / (1 + K). -/
theorem micro_stiffness_arbitrary_suppression (E_mod : ExpModel) (c : CubeConfig)
    (hm : monopoleCharge c = -1) {M K β : Rat} (hM : 0 < M) (hK : 0 < K)
    (hβKM : K * M ≤ β) :
    K * M < E_mod.E (β * cubeTotalAction c) ∧
    disorderFractionFn E_mod M (β * cubeTotalAction c) ≤ 1 / (1 + K) := by
  have hβ : 0 < β := by
    have : 0 < K * M := Rat.mul_pos hK hM
    grind
  have hpen : β < β * cubeTotalAction c := thin_monopole_boltzmann_penalty_gt_beta c hm hβ
  have h1 : 1 + β * cubeTotalAction c ≤ E_mod.E (β * cubeTotalAction c) :=
    E_mod.E_one_add_le (β * cubeTotalAction c)
  have hKMlt : K * M < E_mod.E (β * cubeTotalAction c) := by grind
  refine ⟨hKMlt, ?_⟩
  unfold disorderFractionFn
  have hMc : M * M⁻¹ = 1 := Rat.mul_inv_cancel M (by grind)
  have hq : K ≤ E_mod.E (β * cubeTotalAction c) / M := by
    have hstep : (K * M) / M ≤ E_mod.E (β * cubeTotalAction c) / M :=
      dd_div_le_div_of_le_left (Rat.le_of_lt hKMlt) hM
    have hcancel : (K * M) / M = K := by
      rw [Rat.div_def]
      have : K * M * M⁻¹ = K * (M * M⁻¹) := by grind
      rw [this, hMc]; grind
    rw [hcancel] at hstep
    exact hstep
  exact dd_div_le_div_of_le_right (by decide) (by grind) (by grind)

/-- Explicit constructive crossing scale L_cross(β, M) at which the thick m_c = -1
    monopole flips from stiffness-dominated to disorder-dominated. -/
def disorderCrossingScale (β M : Rat) : Nat :=
  matchedBlockingScale β (disorderBudget M)

theorem disorderCrossingScale_pos (β M : Rat) : 1 ≤ disorderCrossingScale β M :=
  matchedBlockingScale_pos β (disorderBudget M)

/-- **Macroscopic Disorder Beats Stiffness (Coarse-Grained L_cross(β, M))**:
    For ANY arbitrarily large bare coupling β > 0 and ANY disorder advantage M > 1,
    at the explicit constructive blocking scale L = disorderCrossingScale β M ≥ 1:
    1. The tiled coarse cube explicitThickMonopole L retains exact charge m_c = -1.
    2. Its Boltzmann stiffness penalty satisfies β · S_thick(L) < (M - 1) / (2 M) < 1.
    3. Macroscopic disorder strictly beats stiffness: E(β · S_thick(L)) < M.
    4. The disordered sector strictly dominates (> 1/2):
       1/2 < disorderFractionFn E_mod M (β · S_thick(L)).
    Proved with ZERO transcendental approximations and ZERO extra axioms on ExpModel. -/
theorem macro_disorder_beats_stiffness (E_mod : ExpModel) {β M : Rat}
    (hβ : 0 < β) (hM : 1 < M) :
    let L := disorderCrossingScale β M
    1 ≤ L ∧
    thickMonopoleCharge (explicitThickMonopole L) = -1 ∧
    β * thickCubeTotalAction (explicitThickMonopole L) < disorderBudget M ∧
    E_mod.E (β * thickCubeTotalAction (explicitThickMonopole L)) < M ∧
    1 / 2 < disorderFractionFn E_mod M (β * thickCubeTotalAction (explicitThickMonopole L)) := by
  intro L
  have hB_pos : 0 < disorderBudget M := disorderBudget_pos hM
  have ⟨hL, hchg, hpen⟩ := thick_monopole_scale_freedom hβ hB_pos
  have hE_lt_B : E_mod.E (β * thickCubeTotalAction (explicitThickMonopole L)) <
      E_mod.E (disorderBudget M) := E_mod.E_strict_mono hpen
  have hEB_lt_M : E_mod.E (disorderBudget M) < M := E_mod.E_disorderBudget_lt hM
  have hE_lt_M : E_mod.E (β * thickCubeTotalAction (explicitThickMonopole L)) < M :=
    rat_lt_trans hE_lt_B hEB_lt_M
  have hfrac : 1 / 2 < disorderFractionFn E_mod M
      (β * thickCubeTotalAction (explicitThickMonopole L)) :=
    (disorderFractionFn_gt_half_iff E_mod (by grind)).mp hE_lt_M
  exact ⟨hL, hchg, hpen, hE_lt_M, hfrac⟩

/-- **Master Micro-to-Macro Phase Inversion Theorem**:
    At ANY large bare coupling β ≥ M > 1:
    - Microscopically (L = 1), EVERY thin m_c = -1 monopole is stiffness-dominated
      (E(β·S_thin) > M, disorderFraction < 1/2).
    - Macroscopically (L = disorderCrossingScale β M), the thick m_c = -1 monopole
      is disorder-dominated (E(β·S_thick(L)) < M, disorderFraction > 1/2). -/
theorem micro_to_macro_inversion (E_mod : ExpModel) {β M : Rat}
    (hM : 1 < M) (hβM : M ≤ β) :
    (∀ c : CubeConfig, monopoleCharge c = -1 →
      M < E_mod.E (β * cubeTotalAction c) ∧
      disorderFractionFn E_mod M (β * cubeTotalAction c) < 1 / 2) ∧
    (let L := disorderCrossingScale β M
     1 ≤ L ∧
     thickMonopoleCharge (explicitThickMonopole L) = -1 ∧
     E_mod.E (β * thickCubeTotalAction (explicitThickMonopole L)) < M ∧
     1 / 2 < disorderFractionFn E_mod M (β * thickCubeTotalAction (explicitThickMonopole L))) := by
  have hMpos : 0 < M := by grind
  have hβpos : 0 < β := by grind
  refine ⟨fun c hm => micro_stiffness_beats_disorder E_mod c hm hMpos hβM, ?_⟩
  have ⟨hL, hchg, _, hElt, hfrac⟩ := macro_disorder_beats_stiffness E_mod hβpos hM
  exact ⟨hL, hchg, hElt, hfrac⟩

/-! ### Part 3 — Coarse-Grained Disorder Threshold → Continuum Mass Gap & SU(2) vs. U(1) Advantage -/

/-- **Coarse-Grained Disorder Threshold ⇒ Fine-Lattice Mass Gap**:
    Connected directly to LockingC1.lean's strong-coupling cluster certificate.
    If coarse-graining to blocking scale L ≥ 1 lowers the effective stiffness β_eff
    into the disorder-dominated strong-coupling window 0 < β_eff ≤ W.β_strong < β_crit,
    then the macro-lattice has explicit positive gap Δ_macro ≥ W.c_strong > 0,
    and block-spin rescaling Δ_lat ≥ Δ_macro / L yields the fine-lattice mass gap
      Δ_lat ≥ W.c_strong / L > 0. -/
theorem coarse_grained_disorder_gives_lattice_gap {Δ_macro : Rat → Nat → Rat}
    {eComb N L V : Nat} (he : 0 < eComb) (hN : 0 < N) (hL : 1 ≤ L)
    (hcert : ClusterGapCertificate Δ_macro eComb N)
    (W : StrongCouplingWindow eComb N)
    {β_eff Δ_lat : Rat} (hβ_pos : 0 < β_eff) (hβ_le : β_eff ≤ W.β_strong)
    (hrescale : Δ_macro β_eff V / (L : Rat) ≤ Δ_lat) :
    0 < W.c_strong ∧ W.c_strong / (L : Rat) ≤ Δ_lat := by
  have ⟨hc_le, hgap, hc_pos⟩ :=
    strong_coupling_white_box_lower_bound he hN hcert W β_eff V hβ_pos hβ_le
  have hLpos : (0 : Rat) < (L : Rat) := dd_natCast_pos hL
  have hdiv : W.c_strong / (L : Rat) ≤ Δ_macro β_eff V / (L : Rat) :=
    dd_div_le_div_of_le_left (Rat.le_trans hc_le hgap) hLpos
  exact ⟨hc_pos, Rat.le_trans hdiv hrescale⟩

/-- **Dimensional Transmutation ⇒ Uniform Continuum Mass Gap**:
    If at every n ≥ N₀ the coarse-grained disorder crossing scale L_cross(n) ≥ 1 satisfies:
      1. Fine-lattice disorder gap: c_disorder / L_cross(n) ≤ Δ_lat(n), and
      2. Dimensional transmutation (physical correlation radius bound):
         a(n) · L_cross(n) ≤ R_phys,
    then the physical mass gap Δ_phys(n) = Δ_lat(n) / a(n) is uniformly bounded below:
      c_disorder / R_phys ≤ Δ_phys(n)  for all n ≥ N₀,
    with c_disorder / R_phys > 0 independent of cutoff a(n) and volume V. -/
theorem dimensional_transmutation_gives_continuum_gap (L_seq : LatticeSequence)
    {c_disorder R_phys : Rat} (hc : 0 < c_disorder) (hR : 0 < R_phys)
    (L_cross : Nat → Nat) (N₀ : Nat)
    (hL_pos : ∀ n : Nat, N₀ ≤ n → 1 ≤ L_cross n)
    (hlat_gap : ∀ n : Nat, N₀ ≤ n → c_disorder / (L_cross n : Rat) ≤ L_seq.Δ_lat n)
    (hphys_radius : ∀ n : Nat, N₀ ≤ n → L_seq.a n * (L_cross n : Rat) ≤ R_phys) :
    0 < c_disorder / R_phys ∧
    ∀ n : Nat, N₀ ≤ n → c_disorder / R_phys ≤ L_seq.Δ_phys n := by
  refine ⟨dd_div_pos hc hR, ?_⟩
  intro n hn
  have ha : 0 < L_seq.a n := L_seq.a_pos n
  have hLn : (0 : Rat) < (L_cross n : Rat) := dd_natCast_pos (hL_pos n hn)
  have haL : 0 < L_seq.a n * (L_cross n : Rat) := Rat.mul_pos ha hLn
  have hstep1 : c_disorder / R_phys ≤ c_disorder / (L_seq.a n * (L_cross n : Rat)) :=
    dd_div_le_div_of_le_right hc haL (hphys_radius n hn)
  have hstep2 : c_disorder / (L_seq.a n * (L_cross n : Rat)) =
      (c_disorder / (L_cross n : Rat)) / L_seq.a n := by
    have hac : L_seq.a n * (L_seq.a n)⁻¹ = 1 := Rat.mul_inv_cancel (L_seq.a n) (by grind)
    have hLc : (L_cross n : Rat) * (L_cross n : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel (L_cross n : Rat) (by grind)
    have haLc : (L_seq.a n * (L_cross n : Rat)) * (L_seq.a n * (L_cross n : Rat))⁻¹ = 1 :=
      Rat.mul_inv_cancel (L_seq.a n * (L_cross n : Rat)) (by grind)
    have hdiff : (L_seq.a n * (L_cross n : Rat)) *
        (c_disorder / (L_seq.a n * (L_cross n : Rat)) -
         (c_disorder / (L_cross n : Rat)) / L_seq.a n) = 0 := by
      have hA : (L_seq.a n * (L_cross n : Rat)) *
          (c_disorder / (L_seq.a n * (L_cross n : Rat))) = c_disorder := by
        rw [Rat.div_def]
        have : (L_seq.a n * (L_cross n : Rat)) *
            (c_disorder * (L_seq.a n * (L_cross n : Rat))⁻¹) =
            c_disorder * ((L_seq.a n * (L_cross n : Rat)) *
            (L_seq.a n * (L_cross n : Rat))⁻¹) := by grind
        rw [this, haLc]; grind
      have hB : (L_seq.a n * (L_cross n : Rat)) *
          ((c_disorder / (L_cross n : Rat)) / L_seq.a n) = c_disorder := by
        rw [Rat.div_def, Rat.div_def]
        have : (L_seq.a n * (L_cross n : Rat)) *
            (c_disorder * (L_cross n : Rat)⁻¹ * (L_seq.a n)⁻¹) =
            c_disorder * (L_seq.a n * (L_seq.a n)⁻¹) *
            ((L_cross n : Rat) * (L_cross n : Rat)⁻¹) := by grind
        rw [this, hac, hLc]; grind
      grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  have hstep3 : (c_disorder / (L_cross n : Rat)) / L_seq.a n ≤ L_seq.Δ_lat n / L_seq.a n :=
    dd_div_le_div_of_le_left (hlat_gap n hn) ha
  unfold LatticeSequence.Δ_phys
  rw [hstep2] at hstep1
  exact Rat.le_trans hstep1 hstep3

/-- Direct Martin-Löf Σ-type UniformGapWitness constructed from dimensional transmutation. -/
def dimensional_transmutation_uniform_gap_witness (L_seq : LatticeSequence)
    {c_disorder R_phys : Rat} (hc : 0 < c_disorder) (hR : 0 < R_phys)
    (L_cross : Nat → Nat) (N₀ : Nat)
    (hL_pos : ∀ n : Nat, N₀ ≤ n → 1 ≤ L_cross n)
    (hlat_gap : ∀ n : Nat, N₀ ≤ n → c_disorder / (L_cross n : Rat) ≤ L_seq.Δ_lat n)
    (hphys_radius : ∀ n : Nat, N₀ ≤ n → L_seq.a n * (L_cross n : Rat) ≤ R_phys) :
    UniformGapWitness L_seq :=
  let h := dimensional_transmutation_gives_continuum_gap L_seq hc hR L_cross N₀
    hL_pos hlat_gap hphys_radius
  ⟨c_disorder / R_phys, N₀, ⟨h.1, h.2⟩⟩

/-- Footnote 2 Collapse Exclusion from Dimensional Transmutation:
    once coarse-grained disorder occurs at a uniformly bounded physical radius R_phys,
    continuum-limit gap collapse Δ_phys → 0 is impossible. -/
theorem dimensional_transmutation_rules_out_collapse (L_seq : LatticeSequence)
    {c_disorder R_phys : Rat} (hc : 0 < c_disorder) (hR : 0 < R_phys)
    (L_cross : Nat → Nat) (N₀ : Nat)
    (hL_pos : ∀ n : Nat, N₀ ≤ n → 1 ≤ L_cross n)
    (hlat_gap : ∀ n : Nat, N₀ ≤ n → c_disorder / (L_cross n : Rat) ≤ L_seq.Δ_lat n)
    (hphys_radius : ∀ n : Nat, N₀ ≤ n → L_seq.a n * (L_cross n : Rat) ≤ R_phys) :
    ¬ TendsToZero L_seq.Δ_phys := by
  have ⟨hpos, hbound⟩ := dimensional_transmutation_gives_continuum_gap L_seq hc hR L_cross N₀
    hL_pos hlat_gap hphys_radius
  intro h0
  exact tendsToZero_not_uniformContinuumGap h0 ⟨c_disorder / R_phys, hpos, N₀, hbound⟩

/-- Concrete SU(2) instance using LockingC1.su2Window (eComb = 16, N = 2, β_crit = 1/2,
    β_strong = 1/4, c_strong = 1/2): gives Δ_phys(n) ≥ 1 / (2 · R_phys) > 0. -/
theorem su2_coarse_disorder_continuum_gap (L_seq : LatticeSequence)
    {R_phys : Rat} (hR : 0 < R_phys)
    (L_cross : Nat → Nat) (N₀ : Nat)
    (hL_pos : ∀ n : Nat, N₀ ≤ n → 1 ≤ L_cross n)
    (hlat_gap : ∀ n : Nat, N₀ ≤ n → su2Window.c_strong / (L_cross n : Rat) ≤ L_seq.Δ_lat n)
    (hphys_radius : ∀ n : Nat, N₀ ≤ n → L_seq.a n * (L_cross n : Rat) ≤ R_phys) :
    0 < 1 / (2 * R_phys) ∧
    ∀ n : Nat, N₀ ≤ n → 1 / (2 * R_phys) ≤ L_seq.Δ_phys n := by
  have hc_eq : su2Window.c_strong = 1 / 2 := su2_c_strong_eq
  have hc_pos : 0 < su2Window.c_strong := by rw [hc_eq]; grind
  have ⟨_, hbound⟩ := dimensional_transmutation_gives_continuum_gap L_seq hc_pos hR L_cross N₀
    hL_pos hlat_gap hphys_radius
  have heq : su2Window.c_strong / R_phys = 1 / (2 * R_phys) := by
    rw [hc_eq, Rat.div_def, Rat.div_def]
    have h2R : 0 < 2 * R_phys := by grind
    have hc1 : (2 * R_phys) * (2 * R_phys)⁻¹ = 1 := Rat.mul_inv_cancel (2 * R_phys) (by grind)
    have hcR : R_phys * R_phys⁻¹ = 1 := Rat.mul_inv_cancel R_phys (by grind)
    have hdiff : (2 * R_phys) * ((1 / 2) * R_phys⁻¹ - 1 * (2 * R_phys)⁻¹) = 0 := by
      have hA : (2 * R_phys) * ((1 / 2) * R_phys⁻¹) = 1 := by
        have : (2 * R_phys) * ((1 / 2) * R_phys⁻¹) = (2 * (1 / 2)) * (R_phys * R_phys⁻¹) := by
          grind
        rw [this, hcR]; grind
      have hB : (2 * R_phys) * (1 * (2 * R_phys)⁻¹) = 1 := by
        have : (2 * R_phys) * (1 * (2 * R_phys)⁻¹) = (2 * R_phys) * (2 * R_phys)⁻¹ := by grind
        rw [this, hc1]
      grind
    rcases Rat.mul_eq_zero.mp hdiff with hz | hz
    · exfalso; grind
    · grind
  refine ⟨dd_div_pos (by decide) (by grind), ?_⟩
  intro n hn
  rw [← heq]
  exact hbound n hn

/-- **SU(2) vs. U(1) Disorder-Budget Advantage**:
    For ANY ExpModel, ANY bare coupling β > 0, ANY disorder multiplicity M > 0,
    and ANY positive U(1) background flux t > 0:
    1. In Abelian U(1), NO commutator can reduce the Wilson action wilsonAction (cayleyI t).
    2. In Non-Abelian SU(2), opening the transverse commutator [K_{s(t)}, J_{s(t)}]
       strictly reduces the stiffness penalty β · S_su2 < β · S_u1 and strictly increases
       the disordered fraction disorderFractionFn E_mod M (β · S_u1) < disorderFractionFn E_mod M (β · S_su2).
    3. There exists an explicit intermediate multiplicity M_mid = (E(β·S_su2) + E(β·S_u1)) / 2 > 0
       at which SU(2) is ALREADY disorder-dominated (> 1/2) while U(1) is STILL
       stiffness-dominated (< 1/2). -/
theorem su2_transverse_disorder_advantage (E_mod : ExpModel) {β M t : Rat}
    (hβ : 0 < β) (hM : 0 < M) (ht : 0 < t) :
    let s := screeningAmplitude t
    let S_u1 := wilsonAction (cayleyI t)
    let S_su2 := wilsonAction (cayleyI t ⋆ groupComm (cayleyK s) (cayleyJ s))
    let M_mid := (E_mod.E (β * S_su2) + E_mod.E (β * S_u1)) / 2
    (∀ a b : Rat, wilsonAction (cayleyI t ⋆ groupComm (cayleyI a) (cayleyI b)) = S_u1) ∧
    β * S_su2 < β * S_u1 ∧
    disorderFractionFn E_mod M (β * S_u1) < disorderFractionFn E_mod M (β * S_su2) ∧
    0 < M_mid ∧
    disorderFractionFn E_mod M_mid (β * S_u1) < 1 / 2 ∧
    1 / 2 < disorderFractionFn E_mod M_mid (β * S_su2) := by
  intro s S_u1 S_su2 M_mid
  have hS_lt : S_su2 < S_u1 := su2_transverse_strictly_lowers_u1_action ht
  have hβS_lt : β * S_su2 < β * S_u1 := dd_mul_lt_mul_left hβ hS_lt
  have hfrac_lt : disorderFractionFn E_mod M (β * S_u1) <
      disorderFractionFn E_mod M (β * S_su2) :=
    disorderFractionFn_strict_anti_stiffness E_mod hM hβS_lt
  have hE_lt : E_mod.E (β * S_su2) < E_mod.E (β * S_u1) := E_mod.E_strict_mono hβS_lt
  have hE_su2_pos : 0 < E_mod.E (β * S_su2) := E_mod.E_pos (β * S_su2)
  have hE_u1_pos : 0 < E_mod.E (β * S_u1) := E_mod.E_pos (β * S_u1)
  have hMmid_pos : 0 < M_mid := by
    dsimp only [M_mid]; grind
  have hsu2_lt_mid : E_mod.E (β * S_su2) < M_mid := by
    dsimp only [M_mid]; grind
  have hmid_lt_u1 : M_mid < E_mod.E (β * S_u1) := by
    dsimp only [M_mid]; grind
  have hsu2_dom : 1 / 2 < disorderFractionFn E_mod M_mid (β * S_su2) :=
    (disorderFractionFn_gt_half_iff E_mod hMmid_pos).mp hsu2_lt_mid
  have hu1_stiff : disorderFractionFn E_mod M_mid (β * S_u1) < 1 / 2 := by
    unfold disorderFractionFn
    have hMc : M_mid * M_mid⁻¹ = 1 := Rat.mul_inv_cancel M_mid (by grind)
    have hq_gt1 : 1 < E_mod.E (β * S_u1) / M_mid := by
      rw [Rat.div_def]
      have hpos : 0 < (E_mod.E (β * S_u1) - M_mid) * M_mid⁻¹ :=
        Rat.mul_pos (by grind) (Rat.inv_pos.mpr hMmid_pos)
      have heq : (E_mod.E (β * S_u1) - M_mid) * M_mid⁻¹ =
          E_mod.E (β * S_u1) * M_mid⁻¹ - 1 := by
        have : (E_mod.E (β * S_u1) - M_mid) * M_mid⁻¹ + M_mid * M_mid⁻¹ =
            E_mod.E (β * S_u1) * M_mid⁻¹ := by grind
        rw [hMc] at this; grind
      grind
    exact dd_div_lt_div_of_lt_right (by decide) (by decide) (by grind)
  exact ⟨fun a b => u1_plaquette_commutator_invariance (cayleyI t) (cayleyI_isU1 a) (cayleyI_isU1 b),
         hβS_lt, hfrac_lt, hMmid_pos, hu1_stiff, hsu2_dom⟩

/-- Concrete SU(2) vs. U(1) witness at t = 1/2, s = 1/4:
    SU(2) transverse screening cuts the stiffness penalty β·S by more than 50%
    (from (2/5)·β down to strictly below (1/5)·β). -/
theorem su2_vs_u1_stiffness_halving_witness {β : Rat} (hβ : 0 < β) :
    β * wilsonAction (cayleyI (1 / 2)) = (2 / 5) * β ∧
    β * wilsonAction (cayleyI (1 / 2) ⋆ groupComm (cayleyK (1 / 4)) (cayleyJ (1 / 4))) <
      (1 / 5) * β := by
  have ⟨hu1, hsu2⟩ := su2_transverse_screening_concrete_witness
  refine ⟨by rw [hu1]; grind, ?_⟩
  have h := dd_mul_lt_mul_left hβ hsu2
  grind

/-! ### Part 4 — Honest Continuum Frontier (DisorderDominanceFrontier) -/

/-- **Honest Non-Perturbative Frontier (DisorderDominanceFrontier)**:
    What this module proves unconditionally (zero sorry, zero custom axioms):
    1. Exact two-sector disorder-vs-stiffness partition inequalities:
       M > E(β·S) ↔ Z_disorder / (Z_order + Z_disorder) > 1/2, monotonicity, and suppression.
    2. Exact microscopic-to-macroscopic phase inversion: at L = 1 every thin m_c = -1
       monopole is frozen out by stiffness as β → ∞, whereas at the constructive scale
       L_cross(β, M) = matchedBlockingScale β ((M - 1)/(2 M)) the thick m_c = -1 monopole
       flips to disorder dominance (E(β·S_thick(L)) < M, disorderFraction > 1/2).
    3. Coarse-grained disorder threshold (β_eff(L) ≤ W.β_strong < β_crit) + dimensional
       transmutation (a · L_cross(a) ≤ R_phys) ⇒ uniform continuum mass gap
       Δ_phys ≥ W.c_strong / R_phys > 0, ruling out Footnote 2 collapse.
    4. Non-Abelian SU(2) transverse commutator screening strictly lowers stiffness below
       rigid Abelian U(1), opening an explicit disorder-dominance window unavailable to U(1).

    What remains OPEN for full 4D SU(2) Yang–Mills (Clay Jaffe–Witten problem):
    Proving from the full 4D SU(2) Wilson Haar measure that non-perturbative coarse-graining
    actually drives the effective stiffness β_eff(b) below the disorder threshold
    W.β_strong < β_crit at a crossing scale L_cross(a) with uniformly bounded physical
    radius a · L_cross(a) ≤ R_phys (dimensional transmutation) and without an interior valley. -/
structure DisorderDominanceFrontier (L_seq : LatticeSequence) where
  -- Strong-coupling disorder threshold (from LockingC1)
  eComb : Nat
  N : Nat
  he : 0 < eComb
  hN : 0 < N
  window : StrongCouplingWindow eComb N
  -- Coarse-grained dimensional transmutation data
  L_cross : Nat → Nat
  R_phys : Rat
  hR_phys_pos : 0 < R_phys
  -- Running coupling & softened Haar-shift / vortex bridge
  expModel : ExpModel
  shiftConst : Rat
  hC_pos : 0 < shiftConst
  β : Nat → Rat
  β_eff : Rat → Rat
  vortexRatioProfile : Rat → Rat
  scaleFactor : Rat
  hscale : 0 < scaleFactor
  β_strong : Rat
  β_weak : Rat
  N₀ : Nat
  in_window : ∀ n : Nat, N₀ ≤ n → β_strong ≤ β n ∧ β n ≤ β_weak
  L_cross_pos : ∀ n : Nat, N₀ ≤ n → 1 ≤ L_cross n
  β_eff_in_disorder_regime : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    0 < β_eff b ∧ β_eff b ≤ window.β_strong
  coarse_disorder_lattice_gap : ∀ n : Nat, N₀ ≤ n →
    window.c_strong / (L_cross n : Rat) ≤ L_seq.Δ_lat n
  dimensional_transmutation : ∀ n : Nat, N₀ ≤ n →
    L_seq.a n * (L_cross n : Rat) ≤ R_phys
  ratio_le_one : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak → vortexRatioProfile b ≤ 1
  softened_haar_shift_lower : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    expModel.E (-shiftConst * β_eff b) ≤ vortexRatioProfile b
  vortex_controls_phys_gap : ∀ n : Nat, N₀ ≤ n →
    scaleFactor * ((2 * vortexRatioProfile (β n)) / (1 + vortexRatioProfile (β n))) ≤
      L_seq.Δ_phys n
  ratio_no_interior_valley : NoInteriorValley vortexRatioProfile β_strong β_weak

/-- **Unconditional Reduction 1**: DisorderDominanceFrontier discharges
    HaarShiftNonAbelian.NonAbelianSofteningFrontier (with β_star := window.β_strong < β_crit). -/
def disorder_dominance_discharges_softening_frontier {L_seq : LatticeSequence}
    (D : DisorderDominanceFrontier L_seq) : NonAbelianSofteningFrontier L_seq where
  expModel := D.expModel
  shiftConst := D.shiftConst
  hC_pos := D.hC_pos
  β := D.β
  vortexRatioProfile := D.vortexRatioProfile
  β_eff := D.β_eff
  β_star := D.window.β_strong
  hβ_star_nonneg := Rat.le_of_lt D.window.hβ_strong_pos
  scaleFactor := D.scaleFactor
  hscale := D.hscale
  β_strong := D.β_strong
  β_weak := D.β_weak
  N₀ := D.N₀
  in_window := D.in_window
  ratio_le_one := D.ratio_le_one
  β_eff_bounded := fun b hlo hhi =>
    ⟨Rat.le_of_lt (D.β_eff_in_disorder_regime b hlo hhi).1,
     (D.β_eff_in_disorder_regime b hlo hhi).2⟩
  softened_haar_shift_lower := D.softened_haar_shift_lower
  vortex_controls_phys_gap := D.vortex_controls_phys_gap
  ratio_no_interior_valley := D.ratio_no_interior_valley

/-- **Unconditional Reduction 2**: DisorderDominanceFrontier discharges
    VortexFreeEnergy.VortexCondensationFrontier. -/
def disorder_dominance_discharges_vortex_frontier {L_seq : LatticeSequence}
    (D : DisorderDominanceFrontier L_seq) : VortexCondensationFrontier L_seq :=
  nonabelian_softening_discharges_vortex_frontier
    (disorder_dominance_discharges_softening_frontier D)

/-- **Unconditional Reduction 3**: DisorderDominanceFrontier discharges
    CenterGKS.SO3AveragedGapFrontier. -/
def disorder_dominance_discharges_so3_frontier {L_seq : LatticeSequence}
    (D : DisorderDominanceFrontier L_seq) : SO3AveragedGapFrontier L_seq :=
  nonabelian_softening_discharges_so3_frontier
    (disorder_dominance_discharges_softening_frontier D)

/-- **Direct Continuum Witness**: DisorderDominanceFrontier constructs an explicit
    ContinuumLimit.UniformGapWitness with δ = window.c_strong / R_phys > 0. -/
def disorder_dominance_uniform_gap_witness {L_seq : LatticeSequence}
    (D : DisorderDominanceFrontier L_seq) : UniformGapWitness L_seq :=
  dimensional_transmutation_uniform_gap_witness L_seq
    (D.window.c_strong_pos D.he D.hN) D.hR_phys_pos
    D.L_cross D.N₀ D.L_cross_pos D.coarse_disorder_lattice_gap D.dimensional_transmutation

/-- **End-to-End Footnote 2 Collapse Exclusion**: once DisorderDominanceFrontier holds
    for the 4D SU(2) Haar measure, continuum-limit mass-gap collapse is ruled out. -/
theorem disorder_dominance_rules_out_collapse {L_seq : LatticeSequence}
    (D : DisorderDominanceFrontier L_seq) : ¬ TendsToZero L_seq.Δ_phys :=
  dimensional_transmutation_rules_out_collapse L_seq
    (D.window.c_strong_pos D.he D.hN) D.hR_phys_pos
    D.L_cross D.N₀ D.L_cross_pos D.coarse_disorder_lattice_gap D.dimensional_transmutation

end YMNative
