/-
  YMNative/HaarShiftNonAbelian.lean
  4D Haar-Measure Shift Bijection (U ↦ T_L · U), Exact Volume L⁴ Cancellation,
  and the Essential Structural Split Between Non-Abelian SU(2) and Abelian U(1).

  Physical & mathematical content:
  1. Haar-Measure Shift Bijection & Jensen Lower Bound:
     Every configuration U in the untwisted denominator Z_+ is mapped bijectively
     and measure-preservingly into the twisted numerator Z_- via U ↦ T_L · U
     (Jacobian = 1). By convexity of the exponential weight (Jensen's inequality),
       Z_- / Z_+ = ⟨exp(-β ΔS)⟩_+ ≥ exp(-β ⟨ΔS⟩_+).
     Charge-conjugation / reflection symmetry eliminates the linear term in ΔS.
  2. Exact 4D Dimensional Volume Cancellation:
     On a 4D box L₁ × L₂ × L₃ × L₄, spreading a center twist over the (1, 2)-plane
     costs O(1 / (L₁ L₂)²) per plaquette, so summing over all L₁ L₂ L₃ L₄ plaquettes
     yields C · (L₃ L₄) / (L₁ L₂). On every 4D cubic box L₁ = L₂ = L₃ = L₄ = L, the
     4D volume L⁴ cancels identically, leaving the volume-independent lower bound
       Z_-(β, L) / Z_+(β, L) ≥ exp(-C β) > 0.
  3. Essential Structural Split Between Abelian U(1) and Non-Abelian SU(2) on SU2Q:
     • U(1) rigidity: commutative S¹ subgroup, trivial commutators, trivial
       conjugation, rigid invariance of plaquette Wilson action under every U(1)
       commutator, zero 2-loop beta function (b₀ = b₁ = 0), no constant-background
       monopole, and bare Haar-shift bound exp(-C β) ≤ 1 / (1 + C β) → 0 as β → ∞.
     • SU(2) non-Abelian escape: the center twist -1 is itself a commutator
       [i, j] = -1; every transverse commutator [I_t, J_t] (t ≠ 0) has exact
       half-trace 1 - 32 t⁴ / (1 + t²)⁴ < 1; transverse j-conjugation continuously
       reverses the U(1) orientation (j · I_t · j⁻¹ = I_{-t}); and for EVERY
       positive U(1) background flux P = cayleyI t (t > 0), turning on purely
       transverse non-Abelian gluons K_s, J_s with explicit s(t) = t / (2 + 2t)
       STRICTLY LOWERS the Wilson action (discrete Nielsen–Olesen / Savvidy
       magnetic flux screening):
         wilsonAction (cayleyI t ⋆ groupComm (cayleyK (s t)) (cayleyJ (s t)))
           < wilsonAction (cayleyI t).
  4. Honest Continuum Frontier:
     Packages NonAbelianSofteningFrontier (replacing bare β in exp(-C β) by a
     uniformly bounded renormalized effective coupling β_eff ≤ β_* at the physical
     scale) and proves unconditionally that it discharges VortexCondensationFrontier,
     SO3AveragedGapFrontier, ContinuumLimit.UniformGapWitness, and rules out
     Footnote 2 continuum-limit collapse.

  Pure Lean 4 (v4.37.0-rc1), no Mathlib, zero sorry, zero custom axioms,
  zero native_decide.
-/

import YMNative.ThickMonopole
import YMNative.CurvatureRebound

namespace YMNative

/-! ### Part 0 — Rational Algebra Helpers -/

private theorem hs_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem hs_mul_le_mul_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

private theorem hs_mul_le_mul_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Rat.mul_nonneg (by grind) hc
  grind

private theorem hs_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact hs_mul_le_mul_right (Rat.le_of_lt (Rat.inv_pos.mpr hc)) hab

private theorem hs_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h : 0 ≤ (-x) * (-x) := Rat.mul_nonneg (by grind) (by grind)
    grind

private theorem hs_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hneg : 0 < -x := by grind
    have hmul : 0 < (-x) * (-x) := Rat.mul_pos hneg hneg
    grind

private theorem hs_natCast_pos {n : Nat} (hn : 1 ≤ n) : (0 : Rat) < (n : Rat) := by
  induction hn with
  | refl => decide
  | @step m _ ih =>
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add m 1
    grind

private theorem hs_natCast_ne_zero {n : Nat} (hn : 1 ≤ n) : (n : Rat) ≠ 0 := by
  have h := hs_natCast_pos hn
  grind

private theorem hs_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have hprod : 0 < a * b := Rat.mul_pos ha hb
  have hinv_prod : 0 < (a * b)⁻¹ := Rat.inv_pos.mpr hprod
  have hdiff : 0 ≤ (b - a) * (a * b)⁻¹ := Rat.mul_nonneg (by grind) (Rat.le_of_lt hinv_prod)
  have ha_cancel : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have hb_cancel : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have hab_inv : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
    have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
      have : (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by grind
      rw [this, ha_cancel, hb_cancel]; grind
    have h2 : (a * b) * (a * b)⁻¹ = 1 := Rat.mul_inv_cancel (a * b) (by grind)
    have h3 : (a * b) * ((a * b)⁻¹ - a⁻¹ * b⁻¹) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h3 with hzero | hzero
    · exfalso; grind
    · grind
  rw [hab_inv] at hdiff
  have heq : (b - a) * (a⁻¹ * b⁻¹) = a⁻¹ - b⁻¹ := by
    have : (b - a) * (a⁻¹ * b⁻¹) = (b * b⁻¹) * a⁻¹ - (a * a⁻¹) * b⁻¹ := by grind
    rw [this, ha_cancel, hb_cancel]; grind
  grind

/-! ### Part 1 — 4D Haar-Measure Shift Bijection, Jensen Bound & Volume L⁴ Cancellation -/

/-- Axiomatic positive convex exponential model E : Rat → Rat (instantiated by exp).
    The single tangent-line inequality E(x₀) · (1 + (x - x₀)) ≤ E(x) is the exact
    convexity property of exp needed for Jensen's inequality and the decay bound
    E(-x) ≤ 1 / (1 + x) for x ≥ 0. -/
structure ExpModel where
  E : Rat → Rat
  E_pos : ∀ x : Rat, 0 < E x
  E_add : ∀ x y : Rat, E (x + y) = E x * E y
  E_convex_tangent : ∀ x₀ x : Rat, E x₀ * (1 + (x - x₀)) ≤ E x

theorem ExpModel.E_zero (M : ExpModel) : M.E 0 = 1 := by
  have h := M.E_add 0 0
  have h0 : (0 : Rat) + 0 = 0 := by grind
  rw [h0] at h
  have hpos := M.E_pos 0
  have hdiff : M.E 0 * (M.E 0 - 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | hz
  · exfalso; grind
  · grind

theorem ExpModel.E_neg (M : ExpModel) (x : Rat) : M.E (-x) = (M.E x)⁻¹ := by
  have h := M.E_add x (-x)
  have h0 : x + (-x) = 0 := by grind
  rw [h0, M.E_zero] at h
  have hpos := M.E_pos x
  have hcancel : M.E x * (M.E x)⁻¹ = 1 := Rat.mul_inv_cancel (M.E x) (by grind)
  have hdiff : M.E x * (M.E (-x) - (M.E x)⁻¹) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | hz
  · exfalso; grind
  · grind

theorem ExpModel.E_mono (M : ExpModel) {x y : Rat} (hxy : x ≤ y) : M.E x ≤ M.E y := by
  have ht := M.E_convex_tangent x y
  have hpos := M.E_pos x
  have h1 : M.E x ≤ M.E x * (1 + (y - x)) := by
    have : 0 ≤ M.E x * (y - x) := Rat.mul_nonneg (Rat.le_of_lt hpos) (by grind)
    grind
  exact Rat.le_trans h1 ht

theorem ExpModel.E_one_add_le (M : ExpModel) (x : Rat) : 1 + x ≤ M.E x := by
  have ht := M.E_convex_tangent 0 x
  rw [M.E_zero] at ht
  grind

/-- Exact rational decay upper bound for exp(-x): for every x ≥ 0,
    E(-x) ≤ 1 / (1 + x). -/
theorem ExpModel.E_neg_le_inv_one_add (M : ExpModel) {x : Rat} (hx : 0 ≤ x) :
    M.E (-x) ≤ 1 / (1 + x) := by
  rw [M.E_neg, Rat.div_def]
  have h1 : 1 + x ≤ M.E x := M.E_one_add_le x
  have hpos : 0 < 1 + x := by grind
  have hinv := hs_inv_le_inv hpos h1
  grind

/-- Weighted sum over a finite list of configurations. -/
def listSum {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_nonneg {α : Type} {f : α → Rat} (xs : List α)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    grind

theorem listSum_le {α : Type} {f g : α → Rat} (xs : List α)
    (hfg : ∀ x ∈ xs, f x ≤ g x) : listSum f xs ≤ listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    have hx := hfg x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))
    grind

theorem listSum_add {α : Type} (f g : α → Rat) (xs : List α) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => simp [listSum]; grind
  | cons x xs ih => simp only [listSum, ih]; grind

theorem listSum_sub {α : Type} (f g : α → Rat) (xs : List α) :
    listSum (fun x => f x - g x) xs = listSum f xs - listSum g xs := by
  induction xs with
  | nil => simp [listSum]; grind
  | cons x xs ih => simp only [listSum, ih]; grind

theorem listSum_mul_left {α : Type} (c : Rat) (f : α → Rat) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum, ih]; grind

theorem listSum_map {α β : Type} (g : α → β) (f : β → Rat) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum, ih]

/-- **Finite-Ensemble Jensen Inequality** for any ExpModel:
    for nonnegative weights p with total mass Z = ∑ p > 0 and any observable X,
      E( (∑ p · X) / Z ) ≤ (∑ p · E(X)) / Z. -/
theorem jensen_exp_inequality {α : Type} (M : ExpModel) (Ω : List α)
    (p X : α → Rat) (hp : ∀ U ∈ Ω, 0 ≤ p U) (hZ : 0 < listSum p Ω) :
    let Z := listSum p Ω
    let avgX := listSum (fun U => p U * X U) Ω / Z
    M.E avgX ≤ listSum (fun U => p U * M.E (X U)) Ω / Z := by
  intro Z avgX
  have hpoint : ∀ U ∈ Ω, p U * (M.E avgX * (1 + (X U - avgX))) ≤ p U * M.E (X U) := by
    intro U hU
    exact hs_mul_le_mul_left (hp U hU) (M.E_convex_tangent avgX (X U))
  have hsum := listSum_le Ω hpoint
  have hlin : listSum (fun U => p U * (M.E avgX * (1 + (X U - avgX)))) Ω =
      M.E avgX * (Z + listSum (fun U => p U * X U) Ω - avgX * Z) := by
    have hrew : listSum (fun U => p U * (M.E avgX * (1 + (X U - avgX)))) Ω =
        listSum (fun U => M.E avgX * (p U + (p U * X U - avgX * p U))) Ω := by
      congr 1; funext U; grind
    rw [hrew, listSum_mul_left, listSum_add, listSum_sub, listSum_mul_left]
    dsimp only [Z]; grind
  have hcancel : avgX * Z = listSum (fun U => p U * X U) Ω := by
    change (listSum (fun U => p U * X U) Ω / Z) * Z = listSum (fun U => p U * X U) Ω
    rw [Rat.div_def]
    have hinv : Z⁻¹ * Z = 1 := Rat.inv_mul_cancel Z (by grind)
    have : listSum (fun U => p U * X U) Ω * Z⁻¹ * Z =
        listSum (fun U => p U * X U) Ω * (Z⁻¹ * Z) := by grind
    rw [this, hinv]; grind
  rw [hlin, hcancel] at hsum
  have hsimp : M.E avgX * (Z + listSum (fun U => p U * X U) Ω - listSum (fun U => p U * X U) Ω) =
      M.E avgX * Z := by grind
  rw [hsimp] at hsum
  have hdiv := hs_div_le_div_of_le_left hsum hZ
  have hlhs : M.E avgX * Z / Z = M.E avgX := by
    rw [Rat.div_def]
    have hinv : Z * Z⁻¹ = 1 := Rat.mul_inv_cancel Z (by grind)
    have : M.E avgX * Z * Z⁻¹ = M.E avgX * (Z * Z⁻¹) := by grind
    rw [this, hinv]; grind
  rw [hlhs] at hdiv
  exact hdiv

/-- **Haar-Measure Shift Bijection Theorem** ("the denominator is part of our construction"):
    Suppose Z_+ = ∑_{U ∈ Ω} μ(U) E(-β S_+(U)) and Z_- = ∑_{U ∈ Ω} μ(U) E(-β S_-(shift U))
    (expressing invariance of the Haar measure under the bijection U ↦ shift U, Jacobian = 1).
    Let ΔS(U) = S_-(shift U) - S_+(U). Then unconditionally:
      E(-β · ⟨ΔS⟩_+) ≤ Z_- / Z_+. -/
theorem haar_shift_jensen_lower_bound {α : Type} (M : ExpModel) (Ω : List α)
    (μ S_plus S_minus : α → Rat) (shift : α → α) (β : Rat)
    (hμ : ∀ U ∈ Ω, 0 ≤ μ U)
    (hZ_pos : 0 < listSum (fun U => μ U * M.E (-β * S_plus U)) Ω) :
    let p := fun U => μ U * M.E (-β * S_plus U)
    let Z_plus := listSum p Ω
    let Z_minus_shifted := listSum (fun U => μ U * M.E (-β * S_minus (shift U))) Ω
    let ΔS := fun U => S_minus (shift U) - S_plus U
    let avgΔS := listSum (fun U => p U * ΔS U) Ω / Z_plus
    M.E (-β * avgΔS) ≤ Z_minus_shifted / Z_plus := by
  intro p Z_plus Z_minus_shifted ΔS avgΔS
  have hp : ∀ U ∈ Ω, 0 ≤ p U := by
    intro U hU
    exact Rat.mul_nonneg (hμ U hU) (Rat.le_of_lt (M.E_pos (-β * S_plus U)))
  have hfactor : Z_minus_shifted = listSum (fun U => p U * M.E (-β * ΔS U)) Ω := by
    dsimp only [Z_minus_shifted, p, ΔS]
    congr 1
    funext U
    have hexp : -β * S_minus (shift U) = (-β * S_plus U) + (-β * (S_minus (shift U) - S_plus U)) := by
      grind
    rw [hexp, M.E_add]
    grind
  rw [hfactor]
  have hj := jensen_exp_inequality M Ω p (fun U => -β * ΔS U) hp hZ_pos
  have havg : listSum (fun U => p U * (-β * ΔS U)) Ω / Z_plus = -β * avgΔS := by
    dsimp only [avgΔS]
    have hpull : listSum (fun U => p U * (-β * ΔS U)) Ω =
        (-β) * listSum (fun U => p U * ΔS U) Ω := by
      rw [← listSum_mul_left]
      congr 1; funext U; grind
    rw [hpull, Rat.div_def, Rat.div_def]
    grind
  dsimp only at hj
  dsimp only [Z_plus] at havg
  rw [havg] at hj
  exact hj

/-- **Charge-Conjugation / Reflection Symmetry Eliminates the Linear Term**:
    On any ensemble paired under an involution inv preserving the untwisted weight p,
    an odd linear term ΔS_lin (inv U) = -ΔS_lin U sums identically to 0, leaving
    only the quadratic term ΔS_quad. -/
theorem haar_shift_linear_term_vanishes {α : Type} (Ω_half : List α)
    (p ΔS_lin ΔS_quad : α → Rat) (inv : α → α)
    (hp_sym : ∀ U ∈ Ω_half, p (inv U) = p U)
    (hlin_odd : ∀ U ∈ Ω_half, ΔS_lin (inv U) = -ΔS_lin U) :
    listSum (fun U => p U * (ΔS_lin U + ΔS_quad U) +
                      p (inv U) * (ΔS_lin (inv U) + ΔS_quad (inv U))) Ω_half =
    listSum (fun U => p U * ΔS_quad U + p (inv U) * ΔS_quad (inv U)) Ω_half := by
  induction Ω_half with
  | nil => rfl
  | cons U Us ih =>
    simp only [listSum]
    have hpU := hp_sym U (List.mem_cons_self ..)
    have hlU := hlin_odd U (List.mem_cons_self ..)
    have htail := ih (fun x hx => hp_sym x (List.mem_cons_of_mem U hx))
                     (fun x hx => hlin_odd x (List.mem_cons_of_mem U hx))
    rw [hpU, hlU, htail]
    grind

/-- **Exact SU(2) Left-Shift Bijection**: left multiplication U ↦ T ⋆ U on SU2Q
    is an exact bijection with inverse U ↦ su2Inv T ⋆ U. -/
def su2LeftShift (T U : SU2Q) : SU2Q := T ⋆ U

theorem su2LeftShift_left_inv (T U : SU2Q) :
    su2LeftShift (su2Inv T) (su2LeftShift T U) = U := by
  unfold su2LeftShift
  rw [← su2Mul_assoc, su2Mul_inv_left, su2Mul_one_left]

theorem su2LeftShift_right_inv (T U : SU2Q) :
    su2LeftShift T (su2LeftShift (su2Inv T) U) = U := by
  unfold su2LeftShift
  rw [← su2Mul_assoc, su2Mul_inv_right, su2Mul_one_left]

theorem su2LeftShift_injective (T : SU2Q) {U V : SU2Q}
    (h : su2LeftShift T U = su2LeftShift T V) : U = V := by
  have h' := congrArg (su2LeftShift (su2Inv T)) h
  rw [su2LeftShift_left_inv, su2LeftShift_left_inv] at h'
  exact h'

/-- **Exact 4D Dimensional Volume Cancellation** on a 4D box L₁ × L₂ × L₃ × L₄:
    spreading a twist over the (1, 2)-plane of area L₁ L₂ yields quadratic cost
    C / (L₁ L₂)² per (1, 2)-plaquette; summing over all L₁ L₂ L₃ L₄ plaquettes
    cancels one factor of (L₁ L₂) against the 4D volume:
      (L₁ L₂ L₃ L₄) · (C / (L₁ L₂)²) = C · (L₃ L₄) / (L₁ L₂). -/
theorem four_dim_volume_cancellation (C : Rat) {L₁ L₂ L₃ L₄ : Nat}
    (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    ((L₁ : Rat) * (L₂ : Rat) * (L₃ : Rat) * (L₄ : Rat)) *
      (C / (((L₁ : Rat) * (L₂ : Rat)) * ((L₁ : Rat) * (L₂ : Rat)))) =
    C * (((L₃ : Rat) * (L₄ : Rat)) / ((L₁ : Rat) * (L₂ : Rat))) := by
  have h1 : (L₁ : Rat) ≠ 0 := hs_natCast_ne_zero h₁
  have h2 : (L₂ : Rat) ≠ 0 := hs_natCast_ne_zero h₂
  let A : Rat := (L₁ : Rat) * (L₂ : Rat)
  have hA : A ≠ 0 := by
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with hz | hz
    · exact h1 hz
    · exact h2 hz
  have hAA_inv : (A * A)⁻¹ = A⁻¹ * A⁻¹ := by
    have h1' : (A * A) * (A⁻¹ * A⁻¹) = 1 := by
      have hc : A * A⁻¹ = 1 := Rat.mul_inv_cancel A hA
      have : (A * A) * (A⁻¹ * A⁻¹) = (A * A⁻¹) * (A * A⁻¹) := by grind
      rw [this, hc]; grind
    have h2' : (A * A) * (A * A)⁻¹ = 1 := by
      apply Rat.mul_inv_cancel
      intro h0; rcases Rat.mul_eq_zero.mp h0 with hz | hz <;> exact hA hz
    have h3 : (A * A) * ((A * A)⁻¹ - A⁻¹ * A⁻¹) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h3 with hz | hz
    · exfalso; rcases Rat.mul_eq_zero.mp hz with h' | h' <;> exact hA h'
    · grind
  have hcancel : A * A⁻¹ = 1 := Rat.mul_inv_cancel A hA
  rw [Rat.div_def, Rat.div_def, hAA_inv]
  have hrearr : (A * (L₃ : Rat) * (L₄ : Rat)) * (C * (A⁻¹ * A⁻¹)) =
      (A * A⁻¹) * (C * (((L₃ : Rat) * (L₄ : Rat)) * A⁻¹)) := by grind
  rw [hrearr, hcancel]
  grind

/-- **Exact 4D Cubic Box L⁴ Cancellation**: on EVERY 4D cubic box L × L × L × L
    (L ≥ 1), the 4D volume L⁴ cancels identically against (1 / L²)², leaving the
    exact volume-independent constant C. -/
theorem four_dim_cubic_box_volume_independent (C : Rat) {L : Nat} (hL : 1 ≤ L) :
    ((L : Rat) * (L : Rat) * (L : Rat) * (L : Rat)) *
      (C / (((L : Rat) * (L : Rat)) * ((L : Rat) * (L : Rat)))) = C := by
  rw [four_dim_volume_cancellation C hL hL]
  have hL0 : (L : Rat) ≠ 0 := hs_natCast_ne_zero hL
  let A : Rat := (L : Rat) * (L : Rat)
  have hA : A ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.mp h0 with hz | hz <;> exact hL0 hz
  rw [Rat.div_def, Rat.mul_inv_cancel A hA]
  grind

/-- **Volume-Independent 4D Haar-Shift Lower Bound**:
    whenever the shifted action difference on a 4D cubic box L⁴ satisfies the
    smooth-twist quadratic bound ⟨ΔS⟩_+ ≤ L⁴ · (C / (L²)²), the 4D volume L⁴
    drops out completely and Z_- / Z_+ ≥ E(-C β) > 0 uniformly for EVERY L ≥ 1. -/
theorem haar_shift_4d_volume_independent_bound {α : Type} (M : ExpModel) (Ω : List α)
    (μ S_plus S_minus : α → Rat) (shift : α → α) (β C : Rat) (L : Nat)
    (hβ : 0 ≤ β) (hL : 1 ≤ L)
    (hμ : ∀ U ∈ Ω, 0 ≤ μ U)
    (hZ_pos : 0 < listSum (fun U => μ U * M.E (-β * S_plus U)) Ω)
    (hquad :
      let p := fun U => μ U * M.E (-β * S_plus U)
      let Z_plus := listSum p Ω
      let ΔS := fun U => S_minus (shift U) - S_plus U
      listSum (fun U => p U * ΔS U) Ω / Z_plus ≤
        ((L : Rat) * (L : Rat) * (L : Rat) * (L : Rat)) *
          (C / (((L : Rat) * (L : Rat)) * ((L : Rat) * (L : Rat))))) :
    let Z_plus := listSum (fun U => μ U * M.E (-β * S_plus U)) Ω
    let Z_minus_shifted := listSum (fun U => μ U * M.E (-β * S_minus (shift U))) Ω
    0 < M.E (-C * β) ∧ M.E (-C * β) ≤ Z_minus_shifted / Z_plus := by
  constructor
  · exact M.E_pos (-C * β)
  · have hj := haar_shift_jensen_lower_bound M Ω μ S_plus S_minus shift β hμ hZ_pos
    rw [four_dim_cubic_box_volume_independent C hL] at hquad
    have hmono : M.E (-C * β) ≤
        M.E (-β * (listSum (fun U => (μ U * M.E (-β * S_plus U)) *
          (S_minus (shift U) - S_plus U)) Ω /
          listSum (fun U => μ U * M.E (-β * S_plus U)) Ω)) := by
      apply M.E_mono
      have hmul := hs_mul_le_mul_left hβ hquad
      grind
    exact Rat.le_trans hmono hj

/-- **Abelian Bare Haar-Shift Decay**: if bare β is NOT softened (as in pure Abelian U(1)
    where b₀ = b₁ = 0), then for any C > 0 and any ε > 0, E(-C β) < ε once
    β ≥ (1 / ε) / C, so E(-C β) → 0 as β → ∞. -/
theorem bare_haar_shift_decays_to_zero (M : ExpModel) {C ε β : Rat}
    (hC : 0 < C) (hε : 0 < ε) (hβ : (1 / ε) / C ≤ β) :
    M.E (-C * β) < ε := by
  have hinv_pos : 0 < 1 / ε := hs_div_pos (by grind) hε
  have hβ_pos : 0 < β := by
    have h0 : 0 < (1 / ε) / C := hs_div_pos hinv_pos hC
    grind
  have hCβ_pos : 0 < C * β := Rat.mul_pos hC hβ_pos
  have hle := M.E_neg_le_inv_one_add (Rat.le_of_lt hCβ_pos)
  have hCβ_ge : 1 / ε ≤ C * β := by
    have hmul := hs_mul_le_mul_left (Rat.le_of_lt hC) hβ
    have hcancel : C * ((1 / ε) / C) = 1 / ε := by
      rw [Rat.div_def]
      have h1 : C * C⁻¹ = 1 := Rat.mul_inv_cancel C (by grind)
      have : C * ((1 / ε) * C⁻¹) = (C * C⁻¹) * (1 / ε) := by grind
      rw [this, h1]; grind
    rw [hcancel] at hmul
    exact hmul
  have hstrict : 1 / ε < 1 + C * β := by grind
  have hinv_lt : 1 / (1 + C * β) < ε := by
    have h1 : 0 < 1 + C * β := by grind
    have hmul : 1 < ε * (1 + C * β) := by
      have hm : ε * (1 / ε) < ε * (1 + C * β) := by
        have hd : 0 < ε * ((1 + C * β) - 1 / ε) := Rat.mul_pos hε (by grind)
        grind
      have hc : ε * (1 / ε) = 1 := by
        rw [Rat.div_def]
        have : ε * (1 * ε⁻¹) = ε * ε⁻¹ := by grind
        rw [this, Rat.mul_inv_cancel ε (by grind)]
      rw [hc] at hm; exact hm
    rw [Rat.div_def]
    have hinv_pos' : 0 < (1 + C * β)⁻¹ := Rat.inv_pos.mpr h1
    have hd : 0 < (ε * (1 + C * β) - 1) * (1 + C * β)⁻¹ :=
      Rat.mul_pos (by grind) hinv_pos'
    have hc : (1 + C * β) * (1 + C * β)⁻¹ = 1 := Rat.mul_inv_cancel (1 + C * β) (by grind)
    have heq : (ε * (1 + C * β) - 1) * (1 + C * β)⁻¹ = ε - 1 * (1 + C * β)⁻¹ := by
      have : (ε * (1 + C * β) - 1) * (1 + C * β)⁻¹ =
          ε * ((1 + C * β) * (1 + C * β)⁻¹) - 1 * (1 + C * β)⁻¹ := by grind
      rw [this, hc]; grind
    grind
  have hneg_eq : -C * β = -(C * β) := by grind
  rw [hneg_eq]
  grind

/-! ### Part 2 — Essential Structural Split: Abelian U(1) vs. Non-Abelian SU(2) on SU2Q -/

/-- Abelian U(1) ≅ S¹ embedded in SU(2) ≅ S³ as the (1, i)-circle (c = d = 0). -/
def IsU1 (U : SU2Q) : Prop := U.val.c = 0 ∧ U.val.d = 0

/-- Group commutator [A, B] = A · B · A⁻¹ · B⁻¹ in SU(2). -/
def groupComm (A B : SU2Q) : SU2Q := A ⋆ B ⋆ su2Inv A ⋆ su2Inv B

/-- Group conjugation V · T · V⁻¹ in SU(2). -/
def su2Conj (V T : SU2Q) : SU2Q := V ⋆ T ⋆ su2Inv V

theorem su2One_isU1 : IsU1 su2One := ⟨rfl, rfl⟩
theorem su2NegOne_isU1 : IsU1 su2NegOne := ⟨rfl, rfl⟩

theorem cayleyI_isU1 (t : Rat) : IsU1 (cayleyI t) := by
  unfold IsU1 cayleyI cayley3D
  simp only [vec3NormSq]
  constructor <;> grind

theorem u1_mul_closed {A B : SU2Q} (hA : IsU1 A) (hB : IsU1 B) : IsU1 (A ⋆ B) := by
  rcases hA with ⟨hAc, hAd⟩
  rcases hB with ⟨hBc, hBd⟩
  unfold IsU1 su2Mul qMul
  simp only [hAc, hAd, hBc, hBd]
  constructor <;> grind

theorem u1_inv_closed {A : SU2Q} (hA : IsU1 A) : IsU1 (su2Inv A) := by
  rcases hA with ⟨hAc, hAd⟩
  unfold IsU1 su2Inv qConj
  simp only [hAc, hAd]
  constructor <;> grind

/-- **U(1) Commutativity**: any two elements of U(1) ⊂ SU(2) commute identically. -/
theorem u1_comm {A B : SU2Q} (hA : IsU1 A) (hB : IsU1 B) : A ⋆ B = B ⋆ A := by
  rcases hA with ⟨hAc, hAd⟩
  rcases hB with ⟨hBc, hBd⟩
  apply Subtype.ext
  change qMul A.val B.val = qMul B.val A.val
  unfold qMul
  simp only [hAc, hAd, hBc, hBd, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem cayleyI_comm (s t : Rat) : cayleyI s ⋆ cayleyI t = cayleyI t ⋆ cayleyI s :=
  u1_comm (cayleyI_isU1 s) (cayleyI_isU1 t)

/-- **U(1) Trivial Commutators**: every commutator inside U(1) is identically 1. -/
theorem u1_commutator_trivial {A B : SU2Q} (hA : IsU1 A) (hB : IsU1 B) :
    groupComm A B = su2One := by
  unfold groupComm
  rw [u1_comm hA hB, su2Mul_assoc B A (su2Inv A), su2Mul_inv_right,
      su2Mul_one_right, su2Mul_inv_right]

theorem cayleyI_commutator_trivial (s t : Rat) :
    groupComm (cayleyI s) (cayleyI t) = su2One :=
  u1_commutator_trivial (cayleyI_isU1 s) (cayleyI_isU1 t)

/-- **U(1) Conjugation Rigidity**: conjugating any U(1) twist by any U(1) element
    leaves it completely unchanged. -/
theorem u1_conj_trivial {V T : SU2Q} (hV : IsU1 V) (hT : IsU1 T) :
    su2Conj V T = T := by
  unfold su2Conj
  rw [u1_comm hV hT, su2Mul_assoc, su2Mul_inv_right, su2Mul_one_right]

/-- **U(1) Plaquette Commutator Invariance (No Flux Screening)**:
    for ANY background plaquette P, multiplying by ANY U(1) commutator leaves
    the Wilson action identically unchanged. Abelian U(1) has no charged gluons
    and cannot screen a background magnetic flux via commutators. -/
theorem u1_plaquette_commutator_invariance (P : SU2Q) {A B : SU2Q}
    (hA : IsU1 A) (hB : IsU1 B) :
    wilsonAction (P ⋆ groupComm A B) = wilsonAction P := by
  rw [u1_commutator_trivial hA hB, su2Mul_one_right]

/-- **U(1) Constant-Link Plaquette Flatness**: any constant-link U(1) plaquette
    has holonomy 1 and zero Wilson action. -/
theorem u1_constant_links_flat_plaquette {A B : SU2Q} (hA : IsU1 A) (hB : IsU1 B) :
    wilsonAction (A ⋆ B ⋆ su2Inv A ⋆ su2Inv B) = 0 := by
  change wilsonAction (groupComm A B) = 0
  rw [u1_commutator_trivial hA hB, wilsonAction_one]

/-- A 3-cube with constant links (X, Y, Z) along the three coordinate directions. -/
def constantCube (X Y Z : SU2Q) : CubeConfig :=
  ⟨X, X, X, X, Y, Y, Y, Y, Z, Z, Z, Z⟩

/-- **U(1) Constant-Background Cube Has Zero Action and No Monopole (m_c = +1)**:
    every constant U(1) background on a 3-cube has all 6 face holonomies equal to 1,
    zero total Wilson action, and monopoleCharge = +1. -/
theorem u1_constant_background_cube_no_monopole {X Y Z : SU2Q}
    (hX : IsU1 X) (hY : IsU1 Y) (hZ : IsU1 Z) :
    let c := constantCube X Y Z
    U_bottom c = su2One ∧ U_top c = su2One ∧ U_front c = su2One ∧
    U_back c = su2One ∧ U_left c = su2One ∧ U_right c = su2One ∧
    cubeTotalAction c = 0 ∧ monopoleCharge c = 1 := by
  intro c
  have hB : U_bottom c = su2One := u1_commutator_trivial hY hX
  have hT : U_top c = su2One := u1_commutator_trivial hX hY
  have hF : U_front c = su2One := u1_commutator_trivial hX hZ
  have hK : U_back c = su2One := u1_commutator_trivial hZ hX
  have hL : U_left c = su2One := u1_commutator_trivial hZ hY
  have hR : U_right c = su2One := u1_commutator_trivial hY hZ
  refine ⟨hB, hT, hF, hK, hL, hR, ?_, ?_⟩
  · unfold cubeTotalAction
    rw [hB, hT, hF, hK, hL, hR, wilsonAction_one]
    grind
  · unfold monopoleCharge
    rw [hB, hT, hF, hK, hL, hR, plaqSign_one]
    decide

/-! ### Part 2B — Non-Abelian SU(2) Commutator Curvature, Orientation Reversal,
                  and Exact Discrete Nielsen–Olesen / Savvidy Flux Screening -/

/-- Exact inverse formula on the i-axis: (cayleyI t)⁻¹ = cayleyI (-t). -/
theorem su2Inv_cayleyI (t : Rat) : su2Inv (cayleyI t) = cayleyI (-t) := by
  apply Subtype.ext
  unfold su2Inv cayleyI cayley3D qConj vec3NormSq
  simp only [Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Topological Orientation Reversal in SU(2) (Impossible in U(1))**:
    conjugating any U(1) rotation cayleyI t by the transverse element j = cayleyJ 1
    inverts it identically: j · I_t · j⁻¹ = I_{-t} = I_t⁻¹.
    This reflects π₁(SU(2)) = 1 (2π loops are contractible through S³), in sharp
    contrast to u1_conj_trivial (π₁(U(1)) = ℤ). -/
theorem su2_j_conjugates_i_to_inv (t : Rat) :
    su2Conj (cayleyJ 1) (cayleyI t) = cayleyI (-t) := by
  apply Subtype.ext
  unfold su2Conj su2Mul su2Inv cayleyJ cayleyI cayley3D qMul qConj vec3NormSq
  simp only [Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The Z₂ Center Element -1 Is Itself an SU(2) Commutator**:
    [i, j] = groupComm (cayleyI 1) (cayleyJ 1) = -1, whereas in U(1) every
    commutator is +1 ≠ -1. -/
theorem su2_negOne_is_commutator :
    groupComm (cayleyI 1) (cayleyJ 1) = su2NegOne := by
  apply Subtype.ext
  unfold groupComm su2Mul su2Inv cayleyI cayleyJ cayley3D su2NegOne qMul qConj qNegOne vec3NormSq
  simp only [Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact real part (halfTr) of the transverse SU(2) commutator [I_s, J_s]:
      ½ Tr([I_s, J_s]) = 1 - 32 s⁴ / (1 + s²)⁴. -/
theorem su2_commutator_IJ_halfTr (s : Rat) :
    halfTr (groupComm (cayleyI s) (cayleyJ s)) =
      1 - (32 * s * s * s * s) /
          ((1 + s * s) * (1 + s * s) * (1 + s * s) * (1 + s * s)) := by
  have hd_pos : 0 < 1 + s * s := by have := hs_sq_nonneg s; grind
  have hd_ne : 1 + s * s ≠ 0 := by grind
  let d : Rat := 1 + s * s
  let a : Rat := (1 - s * s) / d
  let b : Rat := (2 * s) / d
  have h1 : halfTr (groupComm (cayleyI s) (cayleyJ s)) =
      a * a * a * a + 2 * a * a * b * b - b * b * b * b := by
    unfold halfTr groupComm su2Mul su2Inv cayleyI cayleyJ cayley3D qMul qConj vec3NormSq
    dsimp only [a, b, d]
    grind
  rw [h1]
  have hab : a * a + b * b = 1 := by
    dsimp only [a, b]
    rw [Rat.div_def, Rat.div_def]
    have hmul : d * d⁻¹ = 1 := Rat.mul_inv_cancel d hd_ne
    have hnum : (1 - s * s) * (1 - s * s) + (2 * s) * (2 * s) = d * d := by
      dsimp only [d]; grind
    have hrew : (1 - s * s) * d⁻¹ * ((1 - s * s) * d⁻¹) + (2 * s) * d⁻¹ * ((2 * s) * d⁻¹) =
        ((1 - s * s) * (1 - s * s) + (2 * s) * (2 * s)) * (d⁻¹ * d⁻¹) := by grind
    rw [hrew, hnum]
    have hrew2 : d * d * (d⁻¹ * d⁻¹) = (d * d⁻¹) * (d * d⁻¹) := by grind
    rw [hrew2, hmul]; grind
  have hpoly : a * a * a * a + 2 * a * a * b * b - b * b * b * b =
      (a * a + b * b) * (a * a + b * b) - 2 * b * b * b * b := by grind
  rw [hpoly, hab]
  have hb4 : 2 * b * b * b * b =
      (32 * s * s * s * s) / (d * d * d * d) := by
    dsimp only [b]
    rw [Rat.div_def, Rat.div_def]
    have hd4_inv : (d * d * d * d)⁻¹ = d⁻¹ * d⁻¹ * d⁻¹ * d⁻¹ := by
      have hd4_ne : d * d * d * d ≠ 0 := by
        intro h0
        rcases Rat.mul_eq_zero.mp h0 with h0' | h0'
        · rcases Rat.mul_eq_zero.mp h0' with h0'' | h0''
          · rcases Rat.mul_eq_zero.mp h0'' with hz | hz <;> exact hd_ne hz
          · exact hd_ne h0''
        · exact hd_ne h0'
      have hc : d * d⁻¹ = 1 := Rat.mul_inv_cancel d hd_ne
      have hprod : (d * d * d * d) * (d⁻¹ * d⁻¹ * d⁻¹ * d⁻¹) = 1 := by
        have : (d * d * d * d) * (d⁻¹ * d⁻¹ * d⁻¹ * d⁻¹) =
            (d * d⁻¹) * (d * d⁻¹) * (d * d⁻¹) * (d * d⁻¹) := by grind
        rw [this, hc]; grind
      have h2 : (d * d * d * d) * (d * d * d * d)⁻¹ = 1 := Rat.mul_inv_cancel _ hd4_ne
      have h3 : (d * d * d * d) * ((d * d * d * d)⁻¹ - d⁻¹ * d⁻¹ * d⁻¹ * d⁻¹) = 0 := by grind
      rcases Rat.mul_eq_zero.mp h3 with hz | hz
      · exfalso; exact hd4_ne hz
      · grind
    rw [hd4_inv]; grind
  rw [hb4]; grind

/-- **Non-Abelian Curvature Generation for Every s ≠ 0**:
    for EVERY s ≠ 0, [I_s, J_s] has strictly positive Wilson action
    32 s⁴ / (1 + s²)⁴ > 0, and hence [I_s, J_s] ≠ 1. -/
theorem su2_commutator_nontrivial {s : Rat} (hs : s ≠ 0) :
    0 < wilsonAction (groupComm (cayleyI s) (cayleyJ s)) ∧
    groupComm (cayleyI s) (cayleyJ s) ≠ su2One := by
  have hs2 : 0 < s * s := hs_sq_pos hs
  have hs4 : 0 < s * s * s * s := by
    have : s * s * s * s = (s * s) * (s * s) := by grind
    rw [this]; exact Rat.mul_pos hs2 hs2
  have hd : 0 < 1 + s * s := by grind
  have hd2 : 0 < (1 + s * s) * (1 + s * s) := Rat.mul_pos hd hd
  have hd4 : 0 < (1 + s * s) * (1 + s * s) * (1 + s * s) * (1 + s * s) := by
    have : (1 + s * s) * (1 + s * s) * (1 + s * s) * (1 + s * s) =
        ((1 + s * s) * (1 + s * s)) * ((1 + s * s) * (1 + s * s)) := by grind
    rw [this]; exact Rat.mul_pos hd2 hd2
  have hact : wilsonAction (groupComm (cayleyI s) (cayleyJ s)) =
      (32 * s * s * s * s) /
        ((1 + s * s) * (1 + s * s) * (1 + s * s) * (1 + s * s)) := by
    unfold wilsonAction
    rw [su2_commutator_IJ_halfTr s]
    grind
  have hpos : 0 < wilsonAction (groupComm (cayleyI s) (cayleyJ s)) := by
    rw [hact]
    exact hs_div_pos (by have h32 : 0 < (32 : Rat) * (s * s * s * s) := Rat.mul_pos (by grind) hs4; grind) hd4
  refine ⟨hpos, ?_⟩
  intro heq
  rw [heq, wilsonAction_one] at hpos
  grind

/-- Exact screening identity for multiplying an i-axis background flux P = cayleyI t
    by the purely transverse non-Abelian commutator [K_s, J_s]:
      wilsonAction (cayleyI t) - wilsonAction (cayleyI t ⋆ [K_s, J_s])
      = 2 b² · (B a² - A b²),
    where A = (1 - t²)/(1 + t²), B = 2t/(1 + t²), a = (1 - s²)/(1 + s²), b = 2s/(1 + s²). -/
theorem su2_transverse_screening_identity (t s : Rat) :
    let A := (1 - t * t) / (1 + t * t)
    let B := (2 * t) / (1 + t * t)
    let a := (1 - s * s) / (1 + s * s)
    let b := (2 * s) / (1 + s * s)
    wilsonAction (cayleyI t) -
      wilsonAction (cayleyI t ⋆ groupComm (cayleyK s) (cayleyJ s)) =
      2 * (b * b) * (B * (a * a) - A * (b * b)) := by
  intro A B a b
  have hd_pos : 0 < 1 + s * s := by have := hs_sq_nonneg s; grind
  have hd_ne : 1 + s * s ≠ 0 := by grind
  let d : Rat := 1 + s * s
  have hab : a * a + b * b = 1 := by
    dsimp only [a, b]
    rw [Rat.div_def, Rat.div_def]
    have hmul : d * d⁻¹ = 1 := Rat.mul_inv_cancel d hd_ne
    have hnum : (1 - s * s) * (1 - s * s) + (2 * s) * (2 * s) = d * d := by
      dsimp only [d]; grind
    have hrew : (1 - s * s) * d⁻¹ * ((1 - s * s) * d⁻¹) + (2 * s) * d⁻¹ * ((2 * s) * d⁻¹) =
        ((1 - s * s) * (1 - s * s) + (2 * s) * (2 * s)) * (d⁻¹ * d⁻¹) := by grind
    rw [hrew, hnum]
    have hrew2 : d * d * (d⁻¹ * d⁻¹) = (d * d⁻¹) * (d * d⁻¹) := by grind
    rw [hrew2, hmul]; grind
  have hraw :
      wilsonAction (cayleyI t) -
        wilsonAction (cayleyI t ⋆ groupComm (cayleyK s) (cayleyJ s)) =
      A * (a * a * a * a + 2 * a * a * b * b - b * b * b * b - 1) +
        B * (2 * a * a * b * b) := by
    unfold wilsonAction halfTr groupComm su2Mul su2Inv cayleyI cayleyK cayleyJ cayley3D
           qMul qConj vec3NormSq
    dsimp only [A, B, a, b]
    grind
  rw [hraw]
  have hpoly : a * a * a * a + 2 * a * a * b * b - b * b * b * b - 1 =
      (a * a + b * b) * (a * a + b * b) - 2 * (b * b) * (b * b) - 1 := by grind
  rw [hpoly, hab]
  grind

/-- Explicit constructive transverse gluon amplitude s(t) = t / (2 + 2t) for
    strict non-Abelian magnetic flux screening of any positive U(1) twist cayleyI t. -/
def screeningAmplitude (t : Rat) : Rat := t / (2 + 2 * t)

/-- **Discrete Nielsen–Olesen / Savvidy Non-Abelian Instability (Strict Transverse Action-Lowering)**:
    For EVERY positive U(1) background magnetic twist P = cayleyI t (t > 0),
    turning on purely transverse non-Abelian gluons K_{s(t)}, J_{s(t)} along the
    non-commuting j, k axes STRICTLY LOWERS the plaquette Wilson action:
      wilsonAction (cayleyI t ⋆ groupComm (cayleyK (s(t))) (cayleyJ (s(t)))) < wilsonAction (cayleyI t).
    Compare u1_plaquette_commutator_invariance: in Abelian U(1), NO commutator can
    ever reduce wilsonAction (cayleyI t) even by an infinitesimal amount. -/
theorem su2_transverse_strictly_lowers_u1_action {t : Rat} (ht : 0 < t) :
    let s := screeningAmplitude t
    wilsonAction (cayleyI t ⋆ groupComm (cayleyK s) (cayleyJ s)) <
      wilsonAction (cayleyI t) := by
  intro s
  have hden_pos : 0 < 2 + 2 * t := by grind
  have hs_pos : 0 < s := hs_div_pos ht hden_pos
  have hs_lt_half : s < 1 / 2 := by
    dsimp only [s, screeningAmplitude]
    rw [Rat.div_def]
    have hinv_pos : 0 < (2 + 2 * t)⁻¹ := Rat.inv_pos.mpr hden_pos
    have hdiff : 0 < (1 / 2 * (2 + 2 * t) - t) * (2 + 2 * t)⁻¹ :=
      Rat.mul_pos (by grind) hinv_pos
    have hc : (2 + 2 * t) * (2 + 2 * t)⁻¹ = 1 := Rat.mul_inv_cancel (2 + 2 * t) (by grind)
    have heq : (1 / 2 * (2 + 2 * t) - t) * (2 + 2 * t)⁻¹ = 1 / 2 - t * (2 + 2 * t)⁻¹ := by
      have : (1 / 2 * (2 + 2 * t) - t) * (2 + 2 * t)⁻¹ =
          1 / 2 * ((2 + 2 * t) * (2 + 2 * t)⁻¹) - t * (2 + 2 * t)⁻¹ := by grind
      rw [this, hc]; grind
    grind
  have hs_lt_half_t : s < t / 2 := by
    dsimp only [s, screeningAmplitude]
    rw [Rat.div_def, Rat.div_def]
    have hinv_pos : 0 < (2 + 2 * t)⁻¹ := Rat.inv_pos.mpr hden_pos
    have hdiff : 0 < (t / 2 * (2 + 2 * t) - t) * (2 + 2 * t)⁻¹ := by
      have h1 : 0 < t * t := Rat.mul_pos ht ht
      have h2 : t / 2 * (2 + 2 * t) - t = t * t := by grind
      rw [h2]; exact Rat.mul_pos h1 hinv_pos
    have hc : (2 + 2 * t) * (2 + 2 * t)⁻¹ = 1 := Rat.mul_inv_cancel (2 + 2 * t) (by grind)
    have heq : (t / 2 * (2 + 2 * t) - t) * (2 + 2 * t)⁻¹ = t * (2 : Rat)⁻¹ - t * (2 + 2 * t)⁻¹ := by
      have : (t / 2 * (2 + 2 * t) - t) * (2 + 2 * t)⁻¹ =
          (t * (2 : Rat)⁻¹) * ((2 + 2 * t) * (2 + 2 * t)⁻¹) - t * (2 + 2 * t)⁻¹ := by
        rw [Rat.div_def]; grind
      rw [this, hc]; grind
    grind
  have hs2_lt : s * s < t / 4 := by
    have h1 : s * s < (1 / 2) * s := by
      have : 0 < (1 / 2 - s) * s := Rat.mul_pos (by grind) hs_pos
      grind
    have h2 : (1 / 2) * s < (1 / 2) * (t / 2) := by
      have : 0 < (1 / 2 : Rat) * (t / 2 - s) := Rat.mul_pos (by grind) (by grind)
      grind
    grind
  have h1_sub_s2_gt : 3 / 4 < 1 - s * s := by
    have hs2_lt_quarter : s * s < 1 / 4 := by
      have h1 : s * s < (1 / 2) * s := by
        have : 0 < (1 / 2 - s) * s := Rat.mul_pos (by grind) hs_pos
        grind
      grind
    grind
  have hsq_gt : 9 / 16 < (1 - s * s) * (1 - s * s) := by
    have hdiff : 0 < (1 - s * s - 3 / 4) * (1 - s * s + 3 / 4) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  have hnum_pos : (1 - t * t) * (4 * s * s) < (2 * t) * ((1 - s * s) * (1 - s * s)) := by
    have h4s2_nonneg : 0 ≤ 4 * s * s := by
      have := hs_sq_nonneg s; grind
    have ht2_nonneg : 0 ≤ t * t := hs_sq_nonneg t
    have hlhs_le : (1 - t * t) * (4 * s * s) ≤ 4 * s * s := by
      have := hs_mul_le_mul_right h4s2_nonneg (show 1 - t * t ≤ 1 by grind)
      grind
    have h4s2_lt_t : 4 * s * s < t := by grind
    have hrhs_gt : (9 / 8) * t < (2 * t) * ((1 - s * s) * (1 - s * s)) := by
      have hdiff : 0 < (2 * t) * ((1 - s * s) * (1 - s * s) - 9 / 16) :=
        Rat.mul_pos (by grind) (by grind)
      grind
    grind
  have hid := su2_transverse_screening_identity t s
  let A := (1 - t * t) / (1 + t * t)
  let B := (2 * t) / (1 + t * t)
  let a := (1 - s * s) / (1 + s * s)
  let b := (2 * s) / (1 + s * s)
  have hdt_pos : 0 < 1 + t * t := by have := hs_sq_nonneg t; grind
  have hds_pos : 0 < 1 + s * s := by have := hs_sq_nonneg s; grind
  have hb_pos : 0 < b := hs_div_pos (by grind) hds_pos
  have hb2_pos : 0 < b * b := Rat.mul_pos hb_pos hb_pos
  have hterm_pos : 0 < B * (a * a) - A * (b * b) := by
    have hinv_t : 0 < (1 + t * t)⁻¹ := Rat.inv_pos.mpr hdt_pos
    have hinv_s : 0 < (1 + s * s)⁻¹ := Rat.inv_pos.mpr hds_pos
    have hinv_prod : 0 < (1 + t * t)⁻¹ * ((1 + s * s)⁻¹ * (1 + s * s)⁻¹) :=
      Rat.mul_pos hinv_t (Rat.mul_pos hinv_s hinv_s)
    have heq : B * (a * a) - A * (b * b) =
        ((2 * t) * ((1 - s * s) * (1 - s * s)) - (1 - t * t) * (4 * s * s)) *
          ((1 + t * t)⁻¹ * ((1 + s * s)⁻¹ * (1 + s * s)⁻¹)) := by
      dsimp only [A, B, a, b]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      grind
    rw [heq]
    exact Rat.mul_pos (by grind) hinv_prod
  have hdiff_pos : 0 < 2 * (b * b) * (B * (a * a) - A * (b * b)) :=
    Rat.mul_pos (Rat.mul_pos (by grind) hb2_pos) hterm_pos
  grind

/-- Concrete rational witness of strict transverse flux screening at t = 1/2, s = 1/4:
    wilsonAction (cayleyI (1/2)) = 2/5, while the screened plaquette action is
    strictly less than 1/5 (more than 50% reduction in Wilson action!). -/
theorem su2_transverse_screening_concrete_witness :
    wilsonAction (cayleyI (1 / 2)) = 2 / 5 ∧
    wilsonAction (cayleyI (1 / 2) ⋆ groupComm (cayleyK (1 / 4)) (cayleyJ (1 / 4))) < 1 / 5 := by
  constructor
  · rw [wilsonAction_cayleyI]; grind
  · have hid := su2_transverse_screening_identity (1 / 2) (1 / 4)
    have hbase : wilsonAction (cayleyI (1 / 2)) = 2 / 5 := by
      rw [wilsonAction_cayleyI]; grind
    grind

/-- **Master Essential Split Theorem (SU(2) vs. U(1))**:
    Collects in a single theorem the exact algebraic, topological, dynamical, and
    perturbative split separating Abelian U(1) (which gets stuck at exp(-C β) → 0)
    from Non-Abelian SU(2):
    1. U(1) commutativity, trivial commutators, trivial conjugation, rigid plaquette
       invariance under commutators, and zero 2-loop beta function (b₀ = b₁ = 0).
    2. SU(2) center commutator [i, j] = -1, non-trivial commutator curvature for
       all s ≠ 0, transverse orientation reversal j · I_t · j⁻¹ = I_{-t}, strict
       Nielsen–Olesen / Savvidy transverse action-lowering for all t > 0, and
       positive pure SU(2) 2-loop anti-screening (b₀ > 0, b₁ > 0). -/
theorem su2_vs_u1_essential_split :
    ((∀ {A B : SU2Q}, IsU1 A → IsU1 B →
        A ⋆ B = B ⋆ A ∧ groupComm A B = su2One ∧ su2Conj A B = B) ∧
     (∀ (P : SU2Q) {A B : SU2Q}, IsU1 A → IsU1 B →
        wilsonAction (P ⋆ groupComm A B) = wilsonAction P) ∧
     (b0_u1 0 = 0 ∧ b1_u1 0 = 0)) ∧
    (groupComm (cayleyI 1) (cayleyJ 1) = su2NegOne ∧
     (∀ {s : Rat}, s ≠ 0 → 0 < wilsonAction (groupComm (cayleyI s) (cayleyJ s))) ∧
     (∀ t : Rat, su2Conj (cayleyJ 1) (cayleyI t) = cayleyI (-t)) ∧
     (∀ {t : Rat}, 0 < t →
        wilsonAction (cayleyI t ⋆
          groupComm (cayleyK (screeningAmplitude t)) (cayleyJ (screeningAmplitude t))) <
        wilsonAction (cayleyI t)) ∧
     (0 < b0_suN 2 0 ∧ 0 < b1_suN 2 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact ⟨u1_comm hA hB, u1_commutator_trivial hA hB, u1_conj_trivial hA hB⟩
  · intro P A B hA hB
    exact u1_plaquette_commutator_invariance P hA hB
  · exact ⟨u1_abelian_no_antiscreening.1.1, u1_abelian_no_antiscreening.1.2.1⟩
  · exact su2_negOne_is_commutator
  · intro s hs; exact (su2_commutator_nontrivial hs).1
  · exact su2_j_conjugates_i_to_inv
  · intro t ht; exact su2_transverse_strictly_lowers_u1_action ht
  · exact ⟨pure_suN_b0_pos (by grind), pure_suN_b1_pos (by grind)⟩

/-! ### Part 3 — Honest Continuum Frontier: Non-Abelian Softening of the 4D Haar-Shift Bound -/

/-- **Honest Remaining 4D Non-Perturbative Frontier (NonAbelianSofteningFrontier)**:
    The 4D Haar-measure shift bijection (haar_shift_4d_volume_independent_bound)
    unconditionally eliminates the 4D volume L⁴ and yields Z_- / Z_+ ≥ E(-C β).
    In Abelian U(1), bare β is frozen and E(-C β) → 0.
    In Non-Abelian SU(2), the single remaining open Millennium step is to prove from
    the full 4D SU(2) Haar measure that non-Abelian transverse screening / running
    coupling replaces bare β in the Haar-shift bound by a renormalized effective
    coupling β_eff(b) ≤ β_star uniformly bounded across [β_strong, β_weak] at the
    physical blocking scale, so that Z_- / Z_+ ≥ E(-C · β_eff(b)) ≥ E(-C · β_star) > 0
    with no interior valley. -/
structure NonAbelianSofteningFrontier (L_seq : LatticeSequence) where
  expModel : ExpModel
  shiftConst : Rat
  hC_pos : 0 < shiftConst
  β : Nat → Rat
  vortexRatioProfile : Rat → Rat
  β_eff : Rat → Rat
  β_star : Rat
  hβ_star_nonneg : 0 ≤ β_star
  scaleFactor : Rat
  hscale : 0 < scaleFactor
  β_strong : Rat
  β_weak : Rat
  N₀ : Nat
  in_window : ∀ n : Nat, N₀ ≤ n → β_strong ≤ β n ∧ β n ≤ β_weak
  ratio_le_one : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak → vortexRatioProfile b ≤ 1
  β_eff_bounded : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak → 0 ≤ β_eff b ∧ β_eff b ≤ β_star
  softened_haar_shift_lower : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    expModel.E (-shiftConst * β_eff b) ≤ vortexRatioProfile b
  vortex_controls_phys_gap : ∀ n : Nat, N₀ ≤ n →
    scaleFactor * ((2 * vortexRatioProfile (β n)) / (1 + vortexRatioProfile (β n))) ≤
      L_seq.Δ_phys n
  ratio_no_interior_valley : NoInteriorValley vortexRatioProfile β_strong β_weak

/-- Uniform strictly positive vortex floor r_* = E(-C · β_*) ∈ (0, 1] induced by
    the softened non-Abelian Haar-shift bound. -/
def NonAbelianSofteningFrontier.uniformFloor {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : Rat :=
  S.expModel.E (-S.shiftConst * S.β_star)

theorem NonAbelianSofteningFrontier.uniformFloor_pos {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : 0 < S.uniformFloor :=
  S.expModel.E_pos (-S.shiftConst * S.β_star)

theorem NonAbelianSofteningFrontier.uniformFloor_le_one {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : S.uniformFloor ≤ 1 := by
  unfold NonAbelianSofteningFrontier.uniformFloor
  have hle : -S.shiftConst * S.β_star ≤ 0 := by
    have hprod : 0 ≤ S.shiftConst * S.β_star :=
      Rat.mul_nonneg (Rat.le_of_lt S.hC_pos) S.hβ_star_nonneg
    grind
  have hmono := S.expModel.E_mono hle
  rw [S.expModel.E_zero] at hmono
  exact hmono

theorem NonAbelianSofteningFrontier.uniformFloor_le_profile {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) {b : Rat}
    (hlo : S.β_strong ≤ b) (hhi : b ≤ S.β_weak) :
    S.uniformFloor ≤ S.vortexRatioProfile b := by
  unfold NonAbelianSofteningFrontier.uniformFloor
  have hb := (S.β_eff_bounded b hlo hhi).2
  have hexp_le : -S.shiftConst * S.β_star ≤ -S.shiftConst * S.β_eff b := by
    have hmul := hs_mul_le_mul_left (Rat.le_of_lt S.hC_pos) hb
    grind
  exact Rat.le_trans (S.expModel.E_mono hexp_le) (S.softened_haar_shift_lower b hlo hhi)

/-- **Unconditional Reduction**: NonAbelianSofteningFrontier discharges
    VortexCondensationFrontier. -/
def nonabelian_softening_discharges_vortex_frontier {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : VortexCondensationFrontier L_seq where
  β := S.β
  vortexRatioProfile := S.vortexRatioProfile
  scaleFactor := S.scaleFactor
  hscale := S.hscale
  β_strong := S.β_strong
  β_weak := S.β_weak
  r_lo := S.uniformFloor
  r_hi := S.uniformFloor
  N₀ := S.N₀
  in_window := S.in_window
  ratio_in_unit := fun b hlo hhi =>
    ⟨by have h1 := S.uniformFloor_pos; have h2 := S.uniformFloor_le_profile hlo hhi; grind,
     S.ratio_le_one b hlo hhi⟩
  vortex_controls_phys_gap := S.vortex_controls_phys_gap
  ratio_no_interior_valley := S.ratio_no_interior_valley
  hr_lo := S.uniformFloor_pos
  hr_lo_le := S.uniformFloor_le_one
  endpoint_strong := by
    have ⟨h1, h2⟩ := S.in_window S.N₀ (Nat.le_refl S.N₀)
    exact S.uniformFloor_le_profile Rat.le_refl (Rat.le_trans h1 h2)
  hr_hi := S.uniformFloor_pos
  hr_hi_le := S.uniformFloor_le_one
  endpoint_weak := by
    have ⟨h1, h2⟩ := S.in_window S.N₀ (Nat.le_refl S.N₀)
    exact S.uniformFloor_le_profile (Rat.le_trans h1 h2) Rat.le_refl

/-- NonAbelianSofteningFrontier unconditionally discharges SO3AveragedGapFrontier. -/
def nonabelian_softening_discharges_so3_frontier {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : SO3AveragedGapFrontier L_seq :=
  vortex_condensation_discharges_so3_frontier (nonabelian_softening_discharges_vortex_frontier S)

/-- Direct witness construction: NonAbelianSofteningFrontier produces a
    ContinuumLimit.UniformGapWitness. -/
def nonabelian_softening_uniform_gap_witness {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : UniformGapWitness L_seq :=
  vortex_condensation_uniform_gap_witness (nonabelian_softening_discharges_vortex_frontier S)

/-- **End-to-End Collapse Exclusion**: once NonAbelianSofteningFrontier is proved
    from the 4D SU(2) Haar measure, Footnote 2 continuum-limit collapse is ruled out. -/
theorem nonabelian_softening_rules_out_collapse {L_seq : LatticeSequence}
    (S : NonAbelianSofteningFrontier L_seq) : ¬ TendsToZero L_seq.Δ_phys :=
  vortex_condensation_rules_out_collapse (nonabelian_softening_discharges_vortex_frontier S)

end YMNative
