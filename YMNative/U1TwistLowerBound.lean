import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue
import YMNative.TwistEaterLowerBound

namespace YMNative
namespace U1TwistLowerBound

open Finset Real Complex
open TwistEaterLowerBound

/-- Abelian gauge group U(1) = { z ∈ ℂ | ‖z‖ = 1 }. -/
@[ext]
structure U1 where
  val : ℂ
  norm_eq_one : ‖val‖ = 1

namespace U1

def one : U1 := ⟨1, by simp⟩
def negOne : U1 := ⟨-1, by simp⟩

def mul (z w : U1) : U1 :=
  ⟨z.val * w.val, by simp [z.norm_eq_one, w.norm_eq_one]⟩

noncomputable def inv (z : U1) : U1 :=
  ⟨z.val⁻¹, by simp [z.norm_eq_one]⟩

def re (z : U1) : ℝ := z.val.re

theorem val_ne_zero (z : U1) : z.val ≠ 0 := by
  intro h
  have := z.norm_eq_one
  simp [h] at this

theorem re_le_one (z : U1) : z.re ≤ 1 := by
  have h := Complex.re_le_norm z.val
  rw [z.norm_eq_one] at h
  exact h

theorem neg_one_le_re (z : U1) : -1 ≤ z.re := by
  have h := Complex.abs_re_le_norm z.val
  rw [z.norm_eq_one] at h
  exact (abs_le.mp h).1

end U1

/-- A U(1) link configuration on the 4D torus (Fin L)^4. -/
abbrev U1LinkConfig (L : ℕ) := Site L → Dir → U1

/-- U(1) plaquette holonomy U_{μν}(x) = U_μ(x) U_ν(x+μ̂) U_μ(x+ν̂)⁻¹ U_ν(x)⁻¹. -/
noncomputable def plaqHolonomyU1 {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x : Site L) (μ ν : Dir) : U1 :=
  ((U x μ).mul (U (shiftSite hL x μ) ν)).mul
    (((U (shiftSite hL x ν) μ).inv).mul ((U x ν).inv))

/-- Local twisted U(1) Wilson plaquette action 1 - z_p Re(U_p). -/
noncomputable def twistedPlaqActionU1 {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x : Site L) (μ ν : Dir) : ℝ :=
  1 - SU2.twistSign (isTwistedPlaq x μ ν) * (plaqHolonomyU1 hL U x μ ν).re

/-- Total twisted U(1) Wilson action on (Fin L)^4. -/
noncomputable def totalTwistedActionU1 {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then twistedPlaqActionU1 hL U x μ ν else 0

theorem twistedPlaqActionU1_nonneg {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x : Site L) (μ ν : Dir) :
    0 ≤ twistedPlaqActionU1 hL U x μ ν := by
  unfold twistedPlaqActionU1 SU2.twistSign
  have h1 := (plaqHolonomyU1 hL U x μ ν).re_le_one
  have h2 := (plaqHolonomyU1 hL U x μ ν).neg_one_le_re
  split_ifs <;> linarith

/-! ### Step 1: Abelian telescoping on each 2D (0,1)-torus -/

private def incFin {L : ℕ} (hL : 0 < L) (c : Fin L) : Fin L :=
  ⟨(c.val + 1) % L, Nat.mod_lt _ hL⟩

private def decFin {L : ℕ} (hL : 0 < L) (c : Fin L) : Fin L :=
  ⟨(c.val + L - 1) % L, Nat.mod_lt _ hL⟩

private def incEquiv {L : ℕ} (hL : 0 < L) : Fin L ≃ Fin L where
  toFun := incFin hL
  invFun := decFin hL
  left_inv c := by
    ext
    simp only [incFin, decFin]
    by_cases hc : c.val + 1 < L
    · rw [Nat.mod_eq_of_lt hc]
      have : c.val + 1 + L - 1 = c.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
    · have hceq : c.val + 1 = L := by omega
      rw [hceq, Nat.mod_self]
      have : 0 + L - 1 = c.val := by omega
      rw [this, Nat.mod_eq_of_lt c.isLt]
  right_inv c := by
    ext
    simp only [incFin, decFin]
    by_cases hc : c.val = 0
    · rw [hc]
      have h1 : 0 + L - 1 = L - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      have h2 : L - 1 + 1 = L := by omega
      rw [h2, Nat.mod_self]
    · have h1 : c.val + L - 1 = (c.val - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.val - 1 < L)]
      have h2 : c.val - 1 + 1 = c.val := by omega
      rw [h2, Nat.mod_eq_of_lt c.isLt]

/-- Because U(1) is abelian, the product of all untwisted plaquette holonomies
    around any 2D (0,1)-torus (x₂, x₃) telescopes to 1. -/
theorem prod_plaqHolonomyU1_plane_eq_one {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x₂ x₃ : Fin L) :
    ∏ p : Fin L × Fin L,
      (plaqHolonomyU1 hL U (p.1, p.2, x₂, x₃) 0 1).val = 1 := by
  have hterm : ∀ p : Fin L × Fin L,
      (plaqHolonomyU1 hL U (p.1, p.2, x₂, x₃) 0 1).val =
        ((U (p.1, p.2, x₂, x₃) 0).val * (U (p.1, incFin hL p.2, x₂, x₃) 0).val⁻¹) *
        ((U (incFin hL p.1, p.2, x₂, x₃) 1).val * (U (p.1, p.2, x₂, x₃) 1).val⁻¹) := by
    intro p
    simp [plaqHolonomyU1, U1.mul, U1.inv, shiftSite, incFin]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have h0 :
      (∏ p : Fin L × Fin L, (U (p.1, p.2, x₂, x₃) 0).val) *
      (∏ p : Fin L × Fin L, (U (p.1, incFin hL p.2, x₂, x₃) 0).val⁻¹) = 1 := by
    let e0 : Fin L × Fin L ≃ Fin L × Fin L := Equiv.prodCongr (Equiv.refl _) (incEquiv hL)
    have hshift :
        ∏ p : Fin L × Fin L, (U (p.1, incFin hL p.2, x₂, x₃) 0).val⁻¹ =
        ∏ p : Fin L × Fin L, (U (p.1, p.2, x₂, x₃) 0).val⁻¹ :=
      Fintype.prod_equiv e0 _ _ (fun _ => rfl)
    rw [hshift, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun p _ => ?_)
    exact mul_inv_cancel₀ (U (p.1, p.2, x₂, x₃) 0).val_ne_zero
  have h1 :
      (∏ p : Fin L × Fin L, (U (incFin hL p.1, p.2, x₂, x₃) 1).val) *
      (∏ p : Fin L × Fin L, (U (p.1, p.2, x₂, x₃) 1).val⁻¹) = 1 := by
    let e1 : Fin L × Fin L ≃ Fin L × Fin L := Equiv.prodCongr (incEquiv hL) (Equiv.refl _)
    have hshift :
        ∏ p : Fin L × Fin L, (U (incFin hL p.1, p.2, x₂, x₃) 1).val =
        ∏ p : Fin L × Fin L, (U (p.1, p.2, x₂, x₃) 1).val :=
      Fintype.prod_equiv e1 _ _ (fun _ => rfl)
    rw [hshift, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun p _ => ?_)
    exact mul_inv_cancel₀ (U (p.1, p.2, x₂, x₃) 1).val_ne_zero
  rw [h0, h1, mul_one]

/-! ### Step 2: Twisted holonomy product equals -1 and sum of angles ≥ π -/

private noncomputable def twistedVal {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x₂ x₃ : Fin L) (p : Fin L × Fin L) : ℂ :=
  ((SU2.twistSign (isTwistedPlaq (p.1, p.2, x₂, x₃) 0 1) : ℝ) : ℂ) *
    (plaqHolonomyU1 hL U (p.1, p.2, x₂, x₃) 0 1).val

private theorem norm_twistedVal {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x₂ x₃ : Fin L) (p : Fin L × Fin L) :
    ‖twistedVal hL U x₂ x₃ p‖ = 1 := by
  unfold twistedVal SU2.twistSign
  rw [norm_mul, Complex.norm_real, (plaqHolonomyU1 hL U (p.1, p.2, x₂, x₃) 0 1).norm_eq_one]
  split_ifs <;> simp

private theorem prod_twistedVal_eq_neg_one {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x₂ x₃ : Fin L) :
    ∏ p : Fin L × Fin L, twistedVal hL U x₂ x₃ p = -1 := by
  unfold twistedVal
  rw [Finset.prod_mul_distrib, prod_plaqHolonomyU1_plane_eq_one, mul_one]
  let p0 : Fin L × Fin L := (⟨0, hL⟩, ⟨0, hL⟩)
  have hsign : ∀ p : Fin L × Fin L,
      ((SU2.twistSign (isTwistedPlaq (p.1, p.2, x₂, x₃) 0 1) : ℝ) : ℂ) =
        if p = p0 then (-1 : ℂ) else (1 : ℂ) := by
    intro p
    unfold SU2.twistSign isTwistedPlaq
    by_cases hp : p = p0
    · subst hp; simp [p0]
    · have hnot : ¬ (p.1.val = 0 ∧ p.2.val = 0) := by
        rintro ⟨h1, h2⟩
        apply hp
        ext <;> simp [p0, h1, h2]
      by_cases h1 : p.1.val = 0
      · have h2 : p.2.val ≠ 0 := fun h2 => hnot ⟨h1, h2⟩
        simp [hp, h1, h2]
      · simp [hp, h1]
  simp_rw [hsign]
  rw [Finset.prod_ite_eq']
  simp

private theorem sum_abs_arg_ge_pi {L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x₂ x₃ : Fin L) :
    Real.pi ≤ ∑ p : Fin L × Fin L, |Complex.arg (twistedVal hL U x₂ x₃ p)| := by
  let S : ℝ := ∑ p : Fin L × Fin L, Complex.arg (twistedVal hL U x₂ x₃ p)
  have hexp : Complex.exp ((S : ℂ) * Complex.I) = -1 := by
    have hprod :
        ∏ p : Fin L × Fin L, Complex.exp ((Complex.arg (twistedVal hL U x₂ x₃ p) : ℂ) * Complex.I) =
          Complex.exp ((S : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [S, Complex.ofReal_sum, Finset.sum_mul]
    rw [← hprod]
    have harg : ∀ p : Fin L × Fin L,
        Complex.exp ((Complex.arg (twistedVal hL U x₂ x₃ p) : ℂ) * Complex.I) =
          twistedVal hL U x₂ x₃ p := by
      intro p
      have hn := norm_twistedVal hL U x₂ x₃ p
      have h := Complex.norm_mul_exp_arg_mul_I (twistedVal hL U x₂ x₃ p)
      rw [hn] at h
      simpa using h
    simp_rw [harg]
    exact prod_twistedVal_eq_neg_one hL U x₂ x₃
  have hcos : Real.cos S = -1 := by
    have hre := congrArg Complex.re hexp
    rw [Complex.exp_ofReal_mul_I_re] at hre
    simpa using hre
  have habsS : Real.pi ≤ |S| := by
    by_contra hlt
    push Not at hlt
    have hcos_abs : Real.cos |S| = -1 := by
      rw [Real.cos_abs, hcos]
    have hstrict : Real.cos Real.pi < Real.cos |S| :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg S, le_of_lt hlt⟩)
        (Set.mem_Icc.mpr ⟨le_of_lt Real.pi_pos, le_rfl⟩) hlt
    rw [Real.cos_pi, hcos_abs] at hstrict
    linarith
  exact le_trans habsS (Finset.abs_sum_le_sum_abs _ _)

/-! ### Step 3: Elementary tangent-line lower bound for 1 - cos t on [0, π] -/

private theorem end_val_pos_at_pi_div_four :
    0 < 1 + Real.cos (Real.pi / 4) - (Real.pi - Real.pi / 4) * Real.sin (Real.pi / 4) := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsqrt_le : Real.sqrt 2 < 1.4143 := by
    have h2 : (2 : ℝ) < (1.4143 : ℝ) ^ 2 := by norm_num
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : 1 - 3 * Real.pi / 4 < 0 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  nlinarith

private theorem end_val_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 4) :
    0 ≤ 1 + Real.cos a - (Real.pi - a) * Real.sin a := by
  let h : ℝ → ℝ := fun x => 1 + Real.cos x - (Real.pi - x) * Real.sin x
  have hderiv : ∀ x, HasDerivAt h (-(Real.pi - x) * Real.cos x) x := by
    intro x
    have h1 : HasDerivAt (fun y => 1 + Real.cos y) (-Real.sin x) x :=
      (Real.hasDerivAt_cos x).const_add 1
    have h2 : HasDerivAt (fun y => Real.pi - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub Real.pi
    have h3 : HasDerivAt (fun y => (Real.pi - y) * Real.sin y)
        ((-1) * Real.sin x + (Real.pi - x) * Real.cos x) x :=
      h2.mul (Real.hasDerivAt_sin x)
    convert h1.sub h3 using 1
    ring
  have hanti : AntitoneOn h (Set.Icc 0 (Real.pi / 4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(hderiv x).deriv]
      rw [interior_Icc] at hx
      have hcos : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      have hpi : 0 ≤ Real.pi - x := by linarith [hx.2, Real.pi_pos]
      nlinarith
  have hle : h (Real.pi / 4) ≤ h a :=
    hanti (Set.mem_Icc.mpr ⟨ha0, ha⟩)
      (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩) ha
  exact le_trans (le_of_lt end_val_pos_at_pi_div_four) hle

/-- Tangent-line lower bound: for any a ∈ [0, π/4] and any t ∈ [0, π],
    1 - cos t ≥ (1 - cos a) + (t - a) * sin a. -/
theorem one_sub_cos_ge_tangent {a t : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 4)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi) :
    (1 - Real.cos a) + (t - a) * Real.sin a ≤ 1 - Real.cos t := by
  let g : ℝ → ℝ := fun x => (1 - Real.cos x) - (1 - Real.cos a) - (x - a) * Real.sin a
  suffices hg : 0 ≤ g t by
    dsimp [g] at hg
    linarith
  have hderiv : ∀ x, HasDerivAt g (Real.sin x - Real.sin a) x := by
    intro x
    have h1 : HasDerivAt (fun y => 1 - Real.cos y) (Real.sin x) x := by
      have := (Real.hasDerivAt_cos x).const_sub 1
      simpa using this
    have h2 : HasDerivAt (fun y => (1 - Real.cos y) - (1 - Real.cos a)) (Real.sin x) x :=
      h1.sub_const _
    have h3 : HasDerivAt (fun y => (y - a) * Real.sin a) (1 * Real.sin a) x :=
      ((hasDerivAt_id x).sub_const a).mul_const _
    convert h2.sub h3 using 1
    ring
  have hga : g a = 0 := by simp [g]
  by_cases h1 : t ≤ a
  · have hanti : AntitoneOn g (Set.Icc 0 a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv x).deriv]
        rw [interior_Icc] at hx
        have hsin : Real.sin x ≤ Real.sin a :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [hx.1, Real.pi_pos]) (by linarith [ha, Real.pi_pos]) (le_of_lt hx.2)
        linarith
    have := hanti (Set.mem_Icc.mpr ⟨ht0, h1⟩) (Set.mem_Icc.mpr ⟨ha0, le_rfl⟩) h1
    linarith
  · push Not at h1
    by_cases h2 : t ≤ Real.pi - a
    · have hmono : MonotoneOn g (Set.Icc a (Real.pi - a)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv x).deriv]
          rw [interior_Icc] at hx
          have hsin : Real.sin a ≤ Real.sin x := by
            by_cases hx2 : x ≤ Real.pi / 2
            · exact Real.sin_le_sin_of_le_of_le_pi_div_two
                (by linarith [ha0, Real.pi_pos]) hx2 (le_of_lt hx.1)
            · push Not at hx2
              rw [← Real.sin_pi_sub x]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two
                (by linarith [ha0, Real.pi_pos]) (by linarith) (by linarith [hx.2])
          linarith
      have := hmono (Set.mem_Icc.mpr ⟨le_rfl, by linarith [ha, Real.pi_pos]⟩)
        (Set.mem_Icc.mpr ⟨le_of_lt h1, h2⟩) (le_of_lt h1)
      linarith
    · push Not at h2
      have hanti : AntitoneOn g (Set.Icc (Real.pi - a) Real.pi) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv x).deriv]
          rw [interior_Icc] at hx
          have hsin : Real.sin x ≤ Real.sin a := by
            rw [← Real.sin_pi_sub x]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [hx.2, Real.pi_pos]) (by linarith [ha, Real.pi_pos]) (by linarith [hx.1])
          linarith
      have hle : g Real.pi ≤ g t :=
        hanti (Set.mem_Icc.mpr ⟨le_of_lt h2, ht⟩)
          (Set.mem_Icc.mpr ⟨by linarith [ha0], le_rfl⟩) ht
      have hgpi : g Real.pi = 1 + Real.cos a - (Real.pi - a) * Real.sin a := by
        dsimp [g]
        rw [Real.cos_pi]
        ring
      have hnonneg : 0 ≤ g Real.pi := by
        rw [hgpi]
        exact end_val_nonneg ha0 ha
      exact le_trans hnonneg hle

/-! ### Step 4: Plane and full 4D torus U(1) twisted action lower bound -/

/-- On every 2D (0,1)-plane (x₂, x₃) of a lattice with L ≥ 2, the U(1) twisted action
    is at least L² (1 - cos(π / L²)). -/
theorem u1_plane_twisted_action_lower_bound {L : ℕ} (hL : 2 ≤ L) (U : U1LinkConfig L)
    (x₂ x₃ : Fin L) :
    ((L : ℝ) ^ 2) * (1 - Real.cos (Real.pi / ((L : ℝ) ^ 2))) ≤
      ∑ p : Fin L × Fin L,
        twistedPlaqActionU1 (lt_of_lt_of_le (by decide : 0 < 2) hL) U (p.1, p.2, x₂, x₃) 0 1 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) hL
  have hLreal : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hNge4 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hNpos : (0 : ℝ) < (L : ℝ) ^ 2 := by linarith
  let a : ℝ := Real.pi / ((L : ℝ) ^ 2)
  have ha0 : 0 ≤ a := div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hNpos)
  have ha : a ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hNge4
  have hsin_nonneg : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [ha, Real.pi_pos])
  have hterm : ∀ p : Fin L × Fin L,
      (1 - Real.cos a) + (|Complex.arg (twistedVal hLpos U x₂ x₃ p)| - a) * Real.sin a ≤
        twistedPlaqActionU1 hLpos U (p.1, p.2, x₂, x₃) 0 1 := by
    intro p
    have hre : twistedPlaqActionU1 hLpos U (p.1, p.2, x₂, x₃) 0 1 =
        1 - Real.cos |Complex.arg (twistedVal hLpos U x₂ x₃ p)| := by
      unfold twistedPlaqActionU1
      rw [Real.cos_abs]
      have hcos_arg := Complex.cos_arg (by
        intro h0
        have := norm_twistedVal hLpos U x₂ x₃ p
        simp [h0] at this : twistedVal hLpos U x₂ x₃ p ≠ 0)
      rw [norm_twistedVal hLpos U x₂ x₃ p, div_one] at hcos_arg
      rw [hcos_arg]
      simp [twistedVal, U1.re]
    rw [hre]
    have hle_pi : |Complex.arg (twistedVal hLpos U x₂ x₃ p)| ≤ Real.pi := by
      have h1 := Complex.neg_pi_lt_arg (twistedVal hLpos U x₂ x₃ p)
      have h2 := Complex.arg_le_pi (twistedVal hLpos U x₂ x₃ p)
      exact abs_le.mpr ⟨le_of_lt h1, h2⟩
    exact one_sub_cos_ge_tangent ha0 ha (abs_nonneg _) hle_pi
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hterm p)
  have hcard : ((Finset.univ : Finset (Fin L × Fin L)).card : ℝ) = (L : ℝ) ^ 2 := by
    simp [sq]
  have hcalc :
      ∑ p : Fin L × Fin L,
        ((1 - Real.cos a) + (|Complex.arg (twistedVal hLpos U x₂ x₃ p)| - a) * Real.sin a) =
      ((L : ℝ) ^ 2) * (1 - Real.cos a) +
        ((∑ p : Fin L × Fin L, |Complex.arg (twistedVal hLpos U x₂ x₃ p)|) - Real.pi) * Real.sin a := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have hNa : (L : ℝ) ^ 2 * a = Real.pi := by
      dsimp [a]
      field_simp [ne_of_gt hNpos]
    rw [hNa]
  rw [hcalc] at hsum
  have hpi_le := sum_abs_arg_ge_pi hLpos U x₂ x₃
  have hrem : 0 ≤ ((∑ p : Fin L × Fin L, |Complex.arg (twistedVal hLpos U x₂ x₃ p)|) - Real.pi) * Real.sin a :=
    mul_nonneg (by linarith) hsin_nonneg
  linarith

/-- **Proved U(1) twisted action lower bound for EVERY L ≥ 2 and EVERY U(1) gauge configuration.**
    S_-^{U(1)}(U) ≥ L⁴ (1 - cos(π / L²)). -/
theorem u1_totalTwistedAction_ge_floor {L : ℕ} (hL : 2 ≤ L) (U : U1LinkConfig L) :
    ((L : ℝ) ^ 4) * (1 - Real.cos (Real.pi / ((L : ℝ) ^ 2))) ≤
      totalTwistedActionU1 (lt_of_lt_of_le (by decide : 0 < 2) hL) U := by
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) hL
  have h01 : ∀ x : Site L,
      twistedPlaqActionU1 hLpos U x 0 1 ≤
        ∑ μ : Dir, ∑ ν : Dir,
          if μ.val < ν.val then twistedPlaqActionU1 hLpos U x μ ν else 0 := by
    intro x
    have hinner :
        twistedPlaqActionU1 hLpos U x 0 1 ≤
          ∑ ν : Dir, if (0 : Dir).val < ν.val then twistedPlaqActionU1 hLpos U x 0 ν else 0 := by
      have hmem : (1 : Dir) ∈ (Finset.univ : Finset Dir) := Finset.mem_univ _
      have hle := Finset.single_le_sum (f := fun ν : Dir =>
          if (0 : Dir).val < ν.val then twistedPlaqActionU1 hLpos U x 0 ν else 0)
        (fun ν _ => by split_ifs; exact twistedPlaqActionU1_nonneg hLpos U x 0 ν; exact le_rfl) hmem
      simpa using hle
    have houter :
        (∑ ν : Dir, if (0 : Dir).val < ν.val then twistedPlaqActionU1 hLpos U x 0 ν else 0) ≤
          ∑ μ : Dir, ∑ ν : Dir,
            if μ.val < ν.val then twistedPlaqActionU1 hLpos U x μ ν else 0 := by
      have hmem : (0 : Dir) ∈ (Finset.univ : Finset Dir) := Finset.mem_univ _
      exact Finset.single_le_sum (f := fun μ : Dir =>
          ∑ ν : Dir, if μ.val < ν.val then twistedPlaqActionU1 hLpos U x μ ν else 0)
        (fun μ _ => Finset.sum_nonneg (fun ν _ => by
          split_ifs; exact twistedPlaqActionU1_nonneg hLpos U x μ ν; exact le_rfl)) hmem
    exact le_trans hinner houter
  have hsum_all :
      (∑ x : Site L, twistedPlaqActionU1 hLpos U x 0 1) ≤ totalTwistedActionU1 hLpos U := by
    unfold totalTwistedActionU1
    exact Finset.sum_le_sum (fun x _ => h01 x)
  let eSite : (Fin L × Fin L) × (Fin L × Fin L) ≃ Site L :=
    { toFun := fun q => (q.2.1, q.2.2, q.1.1, q.1.2)
      invFun := fun x => ((x.2.2.1, x.2.2.2), (x.1, x.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hsplit :
      ∑ x : Site L, twistedPlaqActionU1 hLpos U x 0 1 =
        ∑ q : Fin L × Fin L, ∑ p : Fin L × Fin L,
          twistedPlaqActionU1 hLpos U (p.1, p.2, q.1, q.2) 0 1 := by
    rw [← Fintype.sum_equiv eSite _ _ (fun _ => rfl), Fintype.sum_prod_type]; rfl
  have hplanes :
      ((L : ℝ) ^ 4) * (1 - Real.cos (Real.pi / ((L : ℝ) ^ 2))) ≤
        ∑ q : Fin L × Fin L, ∑ p : Fin L × Fin L,
          twistedPlaqActionU1 hLpos U (p.1, p.2, q.1, q.2) 0 1 := by
    have hle := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (Fin L × Fin L))) =>
      u1_plane_twisted_action_lower_bound hL U q.1 q.2)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : ((Finset.univ : Finset (Fin L × Fin L)).card : ℝ) = (L : ℝ) ^ 2 := by
      simp [sq]
    rw [hcard] at hle
    have hpow : (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (1 - Real.cos (Real.pi / ((L : ℝ) ^ 2)))) =
        (L : ℝ) ^ 4 * (1 - Real.cos (Real.pi / ((L : ℝ) ^ 2))) := by ring
    linarith
  linarith

/-- On L = 2, EVERY U(1) gauge configuration has twisted action ≥ 16 (1 - cos(π/4)). -/
theorem u1_totalTwistedAction_two_ge (U : U1LinkConfig 2) :
    16 * (1 - Real.cos (Real.pi / 4)) ≤
      totalTwistedActionU1 (by decide : 0 < 2) U := by
  have h := u1_totalTwistedAction_ge_floor (by decide : 2 ≤ 2) U
  norm_num at h
  rw [Real.cos_pi_div_four]
  exact h

/-- On L = 2, EVERY U(1) gauge configuration has twisted action strictly greater than 4.686. -/
theorem u1_totalTwistedAction_two_gt (U : U1LinkConfig 2) :
    (4.686 : ℝ) < totalTwistedActionU1 (by decide : 0 < 2) U := by
  have hge := u1_totalTwistedAction_two_ge U
  rw [Real.cos_pi_div_four] at hge
  have hsqrt : Real.sqrt 2 < 1.41422 := by
    have h2 : (2 : ℝ) < (1.41422 : ℝ) ^ 2 := by norm_num
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

end U1TwistLowerBound
end YMNative
