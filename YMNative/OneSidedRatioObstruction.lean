/-
  YMNative/OneSidedRatioObstruction.lean
  One-sided ratio obstruction and algebraic sign lemmas.

  Integrated from the verified standalone file
  ym_research/onesided_monotonicity/lean/OneSidedRatioObstruction.lean, with every use of
  automated decision tactics replaced by explicit ordered-field reasoning.

  Pure Lean 4 (v4.37.0-rc1), no Mathlib, no placeholders, no custom axioms,
  no compiler-trusting evaluation, no automated decision tactics.
-/

namespace YMNative
namespace OneSidedRatioObstruction

/-! ### Ordered-field helpers for `Rat` -/

theorem le_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b ≤ a :=
  (Rat.le_total (a := a) (b := b)).resolve_left h

theorem nonneg_of_not_neg {x : Rat} (h : ¬ x < 0) : 0 ≤ x :=
  Rat.not_lt.mp h

/-- If `0 ≤ x * y` and `0 < y`, then `0 ≤ x`. -/
theorem nonneg_of_mul_nonneg_right {x y : Rat} (h : 0 ≤ x * y) (hy : 0 < y) : 0 ≤ x := by
  apply nonneg_of_not_neg
  intro hx
  have h1 : x * y < 0 * y := Rat.mul_lt_mul_of_pos_right hx hy
  rw [Rat.zero_mul] at h1
  exact Rat.not_le.mpr h1 h

/-- `0 ≤ b - a` from `a ≤ b`. -/
theorem sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a :=
  (Rat.le_iff_sub_nonneg a b).mp h

/-- `a ≤ b` from `0 ≤ b - a`. -/
theorem le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b :=
  (Rat.le_iff_sub_nonneg a b).mpr h

theorem div_sub_div (a b c : Rat) : b / c - a / c = (b - a) * c⁻¹ := by
  rw [Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

theorem div_sub_div' (a b c : Rat) : a / b - a / c = a * (b⁻¹ - c⁻¹) := by
  rw [Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem div_le_div_left' {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  apply le_of_sub_nonneg
  rw [div_sub_div]
  exact Rat.mul_nonneg (sub_nonneg_of_le hab) (Rat.le_of_lt (Rat.inv_pos.mpr hc))

theorem pos_of_pos_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 0 < b := by
  apply Rat.not_le.mp
  intro hb
  exact Rat.not_le.mpr ha (Rat.le_trans hab hb)

theorem inv_le_inv' {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := pos_of_pos_of_le ha hab
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right (y := a * b)
  · have e : (a⁻¹ - b⁻¹) * (a * b) = b - a := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul,
        ← Rat.mul_assoc a⁻¹ a b, Rat.inv_mul_cancel a (Rat.ne_of_gt ha),
        Rat.one_mul, Rat.mul_comm b⁻¹ (a * b), Rat.mul_assoc a b b⁻¹,
        Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.mul_one]
    rw [e]
    exact sub_nonneg_of_le hab
  · exact Rat.mul_pos ha hb

theorem div_le_div_right' {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) : a / c ≤ a / b := by
  apply le_of_sub_nonneg
  rw [div_sub_div']
  exact Rat.mul_nonneg ha (sub_nonneg_of_le (inv_le_inv' hb hbc))

/-! ### 1. Same-direction upper bounds on numerator and denominator do NOT control the ratio.
   (a) numerator 1 ≤ 10, denominator 2 ≤ 4, but exact ratio 1/2 < 10/4 (bound ratio).
   (b) numerator 1 ≤ 1,  denominator 2 ≤ 4, but exact ratio 1/2 > 1/4 (bound ratio). -/

/-- Cross-multiplication form of a strict inequality of quotients, positive denominators. -/
theorem div_lt_div_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm d⁻¹ b, ← Rat.mul_assoc]
  rw [e, Rat.lt_div_iff hd]
  exact h

theorem ratio_can_be_below_of_upper_bounds :
    (1 : Rat) ≤ 10 ∧ (2 : Rat) ≤ 4 ∧ (1 : Rat) / 2 < 10 / 4 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · exact Rat.le_trans (by decide : (1 : Rat) ≤ 2) (by decide +kernel)
  · exact div_lt_div_cross (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ratio_can_be_above_of_upper_bounds :
    (1 : Rat) ≤ 1 ∧ (2 : Rat) ≤ 4 ∧ (1 : Rat) / 4 < 1 / 2 :=
  ⟨Rat.le_refl, by decide +kernel, div_lt_div_cross (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ### 2. Opposite-direction bounds DO control the ratio:
   0 < Zp ≤ ZpB (upper bound on untwisted denominator), 0 ≤ ZmB ≤ Zm (LOWER bound on twisted numerator)
   ==>  ZmB / ZpB ≤ Zm / Zp. -/

theorem ratio_lower_of_opposite_bounds {Zp ZpB Zm ZmB : Rat}
    (hZp : 0 < Zp) (hZmB : 0 ≤ ZmB) (hden : Zp ≤ ZpB) (hnum : ZmB ≤ Zm) :
    ZmB / ZpB ≤ Zm / Zp := by
  have h1 : ZmB / ZpB ≤ ZmB / Zp := div_le_div_right' hZmB hZp hden
  have h2 : ZmB / Zp ≤ Zm / Zp := div_le_div_left' hnum hZp
  exact Rat.le_trans h1 h2

/-- Opposite-direction bounds also give a nonnegative lower bound when the bounding ratio is. -/
theorem ratio_lower_of_opposite_bounds_nonneg {Zp ZpB Zm ZmB : Rat}
    (hZp : 0 < Zp) (hZmB : 0 ≤ ZmB) (hden : Zp ≤ ZpB) (hnum : ZmB ≤ Zm) (hZpB : 0 < ZpB) :
    ZmB / ZpB ≤ Zm / Zp ∧ 0 ≤ ZmB / ZpB :=
  ⟨ratio_lower_of_opposite_bounds hZp hZmB hden hnum,
    by rw [Rat.div_def]; exact Rat.mul_nonneg hZmB (Rat.le_of_lt (Rat.inv_pos.mpr hZpB))⟩

/-! ### 3. Centre sign of SU(2) characters chi_k = U_k(cos θ), k = 2j:  U_k(-x) = (-1)^k U_k(x). -/

def chebU : Nat → Rat → Rat
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

def csign : Nat → Rat
  | 0 => 1
  | n + 1 => - csign n

theorem csign_add_two (n : Nat) : csign (n + 2) = csign n := by
  show - - csign n = csign n
  exact Rat.neg_neg _

theorem chebU_neg : ∀ (k : Nat) (x : Rat), chebU k (-x) = csign k * chebU k x
  | 0, _ => by
    show (1 : Rat) = 1 * 1
    rw [Rat.one_mul]
  | 1, x => by
    show 2 * -x = -1 * (2 * x)
    rw [Rat.mul_neg, Rat.neg_mul, Rat.one_mul]
  | n + 2, x => by
    have h1 := chebU_neg (n + 1) x
    have h0 := chebU_neg n x
    have hs1 : csign (n + 1) = - csign n := rfl
    show 2 * (-x) * chebU (n + 1) (-x) - chebU n (-x) = csign (n + 2) * (2 * x * chebU (n + 1) x - chebU n x)
    rw [h1, h0, hs1, csign_add_two, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    simp only [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, Rat.mul_add, Rat.mul_assoc]
    rw [Rat.add_comm (2 * (x * (csign n * chebU (n + 1) x))), Rat.add_comm (csign n * (2 * (x * chebU (n + 1) x)))]
    congr 1
    calc 2 * (x * (csign n * chebU (n + 1) x))
        = 2 * (csign n * (x * chebU (n + 1) x)) := by
          rw [← Rat.mul_assoc x, Rat.mul_comm x (csign n), Rat.mul_assoc]
      _ = csign n * (2 * (x * chebU (n + 1) x)) := by
          rw [← Rat.mul_assoc, Rat.mul_comm 2 (csign n), Rat.mul_assoc]

/-! ### 4. For 0 ≤ c ≤ 1, c^n is antitone in the exponent n (softening c -> c^(1+eps), eps > 0, lowers c). -/

def rpow (c : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rpow c n * c

theorem rpow_nonneg {c : Rat} (h0 : 0 ≤ c) : ∀ n, 0 ≤ rpow c n
  | 0 => by show (0 : Rat) ≤ 1; decide +kernel
  | n + 1 => Rat.mul_nonneg (rpow_nonneg h0 n) h0

theorem rpow_antitone_exponent {c : Rat} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∀ (a d : Nat), rpow c (a + d) ≤ rpow c a
  | a, 0 => by simp [Nat.add_zero]
  | a, d + 1 => by
    have ih := rpow_antitone_exponent h0 h1 a d
    have hstep : rpow c (a + d) * c ≤ rpow c (a + d) := by
      have := Rat.mul_le_mul_of_nonneg_left h1 (rpow_nonneg h0 (a + d))
      simpa using this
    exact Rat.le_trans hstep ih

end OneSidedRatioObstruction
end YMNative
