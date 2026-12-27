import YMNative.ThickMonopole

namespace YMNative
namespace TwistEaterSO3Average

theorem ac_step (x y z : Rat) : x + (y + z) = y + (x + z) := Rat.add_left_comm x y z

theorem mul_rot (x y z : Rat) : x * (y * z) = y * (x * z) := by
  rw [← Rat.mul_assoc, Rat.mul_comm x y, Rat.mul_assoc]

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  cases Rat.nonneg_total x with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have e : (-x) * (-x) = x * x := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← e]
    exact Rat.mul_nonneg h h

theorem c1 (a b : Rat) : a + (b + -a) = b := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
theorem p1 (a x : Rat) : a + (-a + x) = x := by
  rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
theorem c2 (a b c : Rat) : a + (b + (c + -a)) = b + c := by
  have h : b + (c + -a) = -a + (b + c) := by
    rw [← Rat.add_assoc, Rat.add_comm (b + c) (-a)]
  rw [h, p1]
theorem c3 (a b c d : Rat) : a + (b + (c + (d + -a))) = b + c + d := by
  have h : b + (c + (d + -a)) = -a + (b + c + d) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc]; exact Rat.add_comm _ _
  rw [h, p1]
theorem c4 (a b c d e : Rat) : a + (b + (c + (d + (e + -a)))) = b + c + d + e := by
  have h : b + (c + (d + (e + -a))) = -a + (b + c + d + e) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]; exact Rat.add_comm _ _
  rw [h, p1]
theorem c5 (a b c d e f : Rat) : a + (b + (c + (d + (e + (f + -a))))) = b + c + d + e + f := by
  have h : b + (c + (d + (e + (f + -a)))) = -a + (b + c + d + e + f) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]; exact Rat.add_comm _ _
  rw [h, p1]
theorem c6 (a b c d e f g : Rat) :
    a + (b + (c + (d + (e + (f + (g + -a)))))) = b + c + d + e + f + g := by
  have h : b + (c + (d + (e + (f + (g + -a))))) = -a + (b + c + d + e + f + g) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]
    exact Rat.add_comm _ _
  rw [h, p1]
theorem swap_cancel (x y : Rat) : x + y + -x = y := by
  rw [Rat.add_assoc, Rat.add_comm y (-x), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
theorem cancel_last (x y : Rat) : x + y + -y = x := by
  rw [← Rat.sub_eq_add_neg]; exact Rat.add_sub_cancel
theorem mid (x y z : Rat) : x + (y + (-x + z)) = y + z := by
  rw [Rat.add_left_comm, p1]
theorem mid2 (x y z w : Rat) : x + (y + (z + (-x + w))) = y + (z + w) := by
  rw [Rat.add_left_comm x y, Rat.add_left_comm x z, p1]
theorem mid3 (x y z w v : Rat) : x + (y + (z + (w + (-x + v)))) = y + (z + (w + v)) := by
  rw [Rat.add_left_comm x y, Rat.add_left_comm x z, Rat.add_left_comm x w, p1]

macro "so3_ring" : tactic =>
  `(tactic| simp [Rat.mul_add, Rat.add_mul, Rat.mul_one, Rat.one_mul, Rat.mul_comm,
    Rat.add_comm, Rat.sub_eq_add_neg, Rat.mul_neg, Rat.neg_mul, Rat.add_assoc, Rat.mul_assoc,
    Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add, Rat.mul_zero,
    Rat.zero_mul, Rat.neg_neg, Rat.neg_add, Rat.neg_zero,
    Rat.add_left_comm, Rat.sub_self, Rat.neg_sub, p1, mid, mid2, mid3, c1, c2, c3, c4, c5, c6,
    swap_cancel, cancel_last,
    show (2 : Rat) = 1 + 1 from by rw [Rat.add_def]; rfl,
    show (3 : Rat) = 1 + 1 + 1 from by simp only [Rat.add_def]; rfl,
    show (4 : Rat) = 1 + 1 + 1 + 1 from by simp only [Rat.add_def]; rfl,
    show (6 : Rat) = 1 + 1 + 1 + 1 + 1 + 1 from by simp only [Rat.add_def]; rfl,
    show (7 : Rat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 from by simp only [Rat.add_def]; rfl,
    show (8 : Rat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by simp only [Rat.add_def]; rfl])

/-! ### The six axes ±i, ±j, ±k ⊂ SU(2) -/

def axisI : SU2Q := ⟨⟨0, 1, 0, 0⟩, by simp [qNormSq]; decide +kernel⟩
def axisJ : SU2Q := ⟨⟨0, 0, 1, 0⟩, by simp [qNormSq]; decide +kernel⟩
def axisK : SU2Q := ⟨⟨0, 0, 0, 1⟩, by simp [qNormSq]; decide +kernel⟩

/-- The conjugated twist H P H⁻¹. -/
def conjTwist (H P : SU2Q) : SU2Q := H ⋆ P ⋆ su2Inv H

/-- Reduced covariant twist-eater holonomy U · P · (H P H⁻¹)⁻¹. -/
def twistEaterHol (P U H : SU2Q) : SU2Q := U ⋆ P ⋆ su2Inv (conjTwist H P)

/-- ΔS(P, U, H) = S_W(U · P · (H P H⁻¹)⁻¹) − S_W(U), with S_W(Q) = 1 − Re Q. -/
def deltaS (P U H : SU2Q) : Rat := wilsonAction (twistEaterHol P U H) - wilsonAction U

/-- Average of ΔS(P, U, H) over the three axes {i, j, k}. -/
def avgAxes3 (U H : SU2Q) : Rat := (deltaS axisI U H + deltaS axisJ U H + deltaS axisK U H) / 3

/-- Average of ΔS(P, U, H) over the six directed axes {±i, ±j, ±k}. -/
def avgSO3 (U H : SU2Q) : Rat :=
  (deltaS axisI U H + deltaS axisJ U H + deltaS axisK U H +
    deltaS (su2Neg axisI) U H + deltaS (su2Neg axisJ) U H + deltaS (su2Neg axisK) U H) / 6


theorem deltaS_eq (P U H : SU2Q) : deltaS P U H =
    U.val.a - (qMul (qMul U.val P.val) (qConj (qMul (qMul H.val P.val) (qConj H.val)))).a := by
  unfold deltaS wilsonAction halfTr twistEaterHol conjTwist su2Inv su2Mul
  so3_ring

set_option maxHeartbeats 4000000 in
theorem deltaS_axisI (U H : SU2Q) : deltaS axisI U H =
    U.val.a - H.val.a * H.val.a * U.val.a - 2 * H.val.a * H.val.c * U.val.c
    - 2 * H.val.a * H.val.d * U.val.d - H.val.b * H.val.b * U.val.a
    - 2 * H.val.b * H.val.c * U.val.d + 2 * H.val.b * H.val.d * U.val.c
    + H.val.c * H.val.c * U.val.a + H.val.d * H.val.d * U.val.a := by
  rw [deltaS_eq]
  simp only [axisI, qMul, qConj]
  simp only [Rat.mul_zero, Rat.mul_one,
    Rat.add_zero, Rat.zero_add, Rat.neg_zero, Rat.sub_eq_add_neg]
  so3_ring


set_option maxHeartbeats 4000000 in
theorem deltaS_axisJ (U H : SU2Q) : deltaS axisJ U H =
    U.val.a - H.val.a * H.val.a * U.val.a - 2 * H.val.a * H.val.b * U.val.b
    - 2 * H.val.a * H.val.d * U.val.d + H.val.b * H.val.b * U.val.a
    + 2 * H.val.b * H.val.c * U.val.d - H.val.c * H.val.c * U.val.a
    - 2 * H.val.c * H.val.d * U.val.b + H.val.d * H.val.d * U.val.a := by
  rw [deltaS_eq]
  simp only [axisJ, qMul, qConj]
  simp only [Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.neg_zero, Rat.sub_eq_add_neg]
  so3_ring

set_option maxHeartbeats 4000000 in
theorem deltaS_axisK (U H : SU2Q) : deltaS axisK U H =
    U.val.a - H.val.a * H.val.a * U.val.a - 2 * H.val.a * H.val.b * U.val.b
    - 2 * H.val.a * H.val.c * U.val.c + H.val.b * H.val.b * U.val.a
    - 2 * H.val.b * H.val.d * U.val.c + H.val.c * H.val.c * U.val.a
    + 2 * H.val.c * H.val.d * U.val.b - H.val.d * H.val.d * U.val.a := by
  rw [deltaS_eq]
  simp only [axisK, qMul, qConj]
  simp only [Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.neg_zero, Rat.sub_eq_add_neg]
  so3_ring

theorem qMul_neg_neg (p q : Quat) : qMul (qNeg p) (qNeg q) = qMul p q := by
  cases p; cases q
  simp only [qMul, qNeg, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> so3_ring

theorem qConj_neg (q : Quat) : qConj (qNeg q) = qNeg (qConj q) := by
  cases q; rfl

theorem qMul_neg_left (p q : Quat) : qMul (qNeg p) q = qNeg (qMul p q) := by
  cases p; cases q
  simp only [qMul, qNeg, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> so3_ring

theorem qMul_neg_right (p q : Quat) : qMul p (qNeg q) = qNeg (qMul p q) := by
  cases p; cases q
  simp only [qMul, qNeg, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> so3_ring

set_option maxHeartbeats 4000000 in
/-- Sign invariance: ΔS(−P, U, H) = ΔS(P, U, H) for every P ∈ SU(2). -/
theorem deltaS_neg (P U H : SU2Q) : deltaS (su2Neg P) U H = deltaS P U H := by
  rw [deltaS_eq, deltaS_eq]
  have hP : (su2Neg P).val = qNeg P.val := rfl
  have hconj : (qMul (qMul H.val (qNeg P.val)) (qConj H.val)) =
      qNeg (qMul (qMul H.val P.val) (qConj H.val)) := by
    rw [qMul_neg_right, qMul_neg_left]
  rw [hP, hconj, qConj_neg]
  rw [show qMul U.val (qNeg P.val) = qNeg (qMul U.val P.val) from qMul_neg_right _ _]
  rw [qMul_neg_neg]


theorem norm_H (H : SU2Q) :
    H.val.a * H.val.a + H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d = 1 :=
  H.property

theorem norm_U (U : SU2Q) :
    U.val.a * U.val.a + U.val.b * U.val.b + U.val.c * U.val.c + U.val.d * U.val.d = 1 :=
  U.property


set_option maxHeartbeats 4000000 in
/-- Axis i, grouped by the components of U (linear form). -/
theorem deltaS_axisI_lin (U H : SU2Q) : deltaS axisI U H =
    (1 - H.val.a * H.val.a - H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d) * U.val.a
    + (-2 * H.val.a * H.val.c + 2 * H.val.b * H.val.d) * U.val.c
    + (-2 * H.val.a * H.val.d - 2 * H.val.b * H.val.c) * U.val.d := by
  rw [deltaS_axisI]
  so3_ring

set_option maxHeartbeats 4000000 in
/-- Axis j, grouped by the components of U (linear form). -/
theorem deltaS_axisJ_lin (U H : SU2Q) : deltaS axisJ U H =
    (1 - H.val.a * H.val.a + H.val.b * H.val.b - H.val.c * H.val.c + H.val.d * H.val.d) * U.val.a
    + (-2 * H.val.a * H.val.b - 2 * H.val.c * H.val.d) * U.val.b
    + (-2 * H.val.a * H.val.d + 2 * H.val.b * H.val.c) * U.val.d := by
  rw [deltaS_axisJ]
  so3_ring

set_option maxHeartbeats 4000000 in
/-- Axis k, grouped by the components of U (linear form). -/
theorem deltaS_axisK_lin (U H : SU2Q) : deltaS axisK U H =
    (1 - H.val.a * H.val.a + H.val.b * H.val.b + H.val.c * H.val.c - H.val.d * H.val.d) * U.val.a
    + (-2 * H.val.a * H.val.b + 2 * H.val.c * H.val.d) * U.val.b
    + (-2 * H.val.a * H.val.c - 2 * H.val.b * H.val.d) * U.val.c := by
  rw [deltaS_axisK]
  so3_ring


set_option maxHeartbeats 4000000 in
/-- Coefficient of `U.a` in the three-axis sum. -/
theorem coeff_u0 (a b c d : Rat) (hn : a * a + b * b + c * c + d * d = 1) :
    (1 - a * a - b * b + c * c + d * d) + (1 - a * a + b * b - c * c + d * d) +
      (1 - a * a + b * b + c * c - d * d) = 4 * (1 - a * a) := by
  have e : ((1 - a * a - b * b + c * c + d * d) + (1 - a * a + b * b - c * c + d * d) +
      (1 - a * a + b * b + c * c - d * d)) - 4 * (1 - a * a) =
      (a * a + b * b + c * c + d * d) - 1 := by so3_ring
  rw [hn, Rat.sub_self] at e
  rw [Rat.sub_eq_add_neg] at e
  have h1 : _ + 4 * (1 - a * a) = 0 + 4 * (1 - a * a) := congrArg (· + 4 * (1 - a * a)) e
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
  exact h1

set_option maxHeartbeats 4000000 in
/-- Coefficient of `U.b` in the three-axis sum. -/
theorem coeff_u1 (a b c d : Rat) :
    (-2 * a * b - 2 * c * d) + (-2 * a * b + 2 * c * d) = -4 * a * b := by so3_ring

set_option maxHeartbeats 4000000 in
/-- Coefficient of `U.c` in the three-axis sum. -/
theorem coeff_u2 (a b c d : Rat) :
    (-2 * a * c + 2 * b * d) + (-2 * a * c - 2 * b * d) = -4 * a * c := by so3_ring

set_option maxHeartbeats 4000000 in
/-- Coefficient of `U.d` in the three-axis sum. -/
theorem coeff_u3 (a b c d : Rat) :
    (-2 * a * d - 2 * b * c) + (-2 * a * d + 2 * b * c) = -4 * a * d := by so3_ring


set_option maxHeartbeats 4000000 in
/-- Regrouping nine products by the four components of U (atoms are opaque). -/
theorem regroup9 (A0 A2 A3 B0 B1 B3 C0 C1 C2 u0 u1 u2 u3 : Rat) :
    ((A0 * u0 + A2 * u2 + A3 * u3) + (B0 * u0 + B1 * u1 + B3 * u3) +
      (C0 * u0 + C1 * u1 + C2 * u2)) =
    (A0 + B0 + C0) * u0 + (B1 + C1) * u1 + (A2 + C2) * u2 + (A3 + B3) * u3 := by so3_ring

set_option maxHeartbeats 4000000 in
/-- Expanding the closed form into four products. -/
theorem closed_expand (a b c d u0 u1 u2 u3 : Rat) :
    4 * (u0 * (1 - a * a) - a * (b * u1 + c * u2 + d * u3)) =
    4 * (1 - a * a) * u0 + (-4 * a * b) * u1 + (-4 * a * c) * u2 + (-4 * a * d) * u3 := by
  so3_ring
  simp only [mul_rot, Rat.mul_comm]
  ac_rfl

set_option maxHeartbeats 4000000 in
/-- The sum of ΔS over the three axes {i, j, k}, in closed form. -/
theorem deltaS_sum_axes3 (U H : SU2Q) :
    deltaS axisI U H + deltaS axisJ U H + deltaS axisK U H =
      4 * (U.val.a * (1 - H.val.a * H.val.a) -
        H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)) := by
  rw [deltaS_axisI_lin, deltaS_axisJ_lin, deltaS_axisK_lin]
  have hn := norm_H H
  generalize hA : H.val.a = a, hB : H.val.b = b, hC : H.val.c = c, hD : H.val.d = d,
    h0 : U.val.a = u0, h1 : U.val.b = u1, h2 : U.val.c = u2, h3 : U.val.d = u3 at hn ⊢
  have k0 := coeff_u0 a b c d hn
  have k1 := coeff_u1 a b c d
  have k2 := coeff_u2 a b c d
  have k3 := coeff_u3 a b c d
  generalize hA0 : (1 - a * a - b * b + c * c + d * d) = A0,
    hA2 : (-2 * a * c + 2 * b * d) = A2, hA3 : (-2 * a * d - 2 * b * c) = A3,
    hB0 : (1 - a * a + b * b - c * c + d * d) = B0,
    hB1 : (-2 * a * b - 2 * c * d) = B1, hB3 : (-2 * a * d + 2 * b * c) = B3,
    hC0 : (1 - a * a + b * b + c * c - d * d) = C0,
    hC1 : (-2 * a * b + 2 * c * d) = C1, hC2 : (-2 * a * c - 2 * b * d) = C2 at k0 k1 k2 k3 ⊢
  have e0 : A0 + B0 + C0 = 4 * (1 - a * a) := k0
  have e1 : B1 + C1 = -4 * a * b := k1
  have e2 : A2 + C2 = -4 * a * c := k2
  have e3 : A3 + B3 = -4 * a * d := k3
  rw [regroup9, e0, e1, e2, e3, closed_expand]

/-! ### Six-axis average and exact closed form -/

set_option maxHeartbeats 4000000 in
/-- The six-axis average equals the three-axis average, by sign invariance. -/
theorem avgSO3_eq_avgAxes3 (U H : SU2Q) : avgSO3 U H = avgAxes3 U H := by
  unfold avgSO3 avgAxes3
  rw [deltaS_neg axisI U H, deltaS_neg axisJ U H, deltaS_neg axisK U H]
  generalize deltaS axisI U H = x, deltaS axisJ U H = y, deltaS axisK U H = z
  have hre : x + y + z + x + y + z = (x + y + z) + (x + y + z) := by
    simp only [Rat.add_assoc]
  rw [hre]
  generalize x + y + z = s
  rw [Rat.div_def, Rat.div_def]
  have h6 : (6 : Rat)⁻¹ = (3 : Rat)⁻¹ * (2 : Rat)⁻¹ := by
    rw [← Rat.inv_mul_rev]
    congr 1
    simp only [Rat.mul_def]; rfl
  rw [h6]
  have e : (s + s) * ((3 : Rat)⁻¹ * (2 : Rat)⁻¹) = s * (3 : Rat)⁻¹ * ((2 * (2 : Rat)⁻¹)) := by
    rw [show (2 : Rat) = 1 + 1 from by rw [Rat.add_def]; rfl]
    simp only [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_assoc]
  rw [e, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]

set_option maxHeartbeats 4000000 in
/-- `1 − a² = w (2 − w)` with `w = 1 − a`. -/
theorem one_sub_sq_wilson (a : Rat) : 1 - a * a = (1 - a) * (2 - (1 - a)) := by so3_ring

set_option maxHeartbeats 4000000 in
/-- Exact closed form of the SO(3)-axis average in terms of `wH = S_W(H) = 1 − Re H`. -/
theorem avgSO3_closed (U H : SU2Q) :
    avgSO3 U H = (4 / 3) * (U.val.a * (2 * wilsonAction H - wilsonAction H * wilsonAction H) -
      (1 - wilsonAction H) *
        (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)) := by
  rw [avgSO3_eq_avgAxes3]
  unfold avgAxes3
  rw [deltaS_sum_axes3]
  unfold wilsonAction halfTr
  rw [one_sub_sq_wilson]
  have hw : 1 - (1 - H.val.a) = H.val.a := by
    rw [Rat.sub_eq_add_neg, Rat.add_comm, Rat.neg_sub, Rat.sub_eq_add_neg, Rat.add_assoc,
      Rat.neg_add_cancel, Rat.add_zero]
  rw [hw, Rat.div_def, Rat.div_def]
  generalize U.val.a = u0, H.val.a = a, H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d = t
  rw [Rat.mul_comm (_ * _) 3⁻¹, ← Rat.mul_assoc]
  congr 1
  · exact Rat.mul_comm _ _
  · congr 1
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.mul_add, Rat.mul_neg,
      Rat.mul_comm (1 + -a) 2, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_neg]
    simp only [Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.mul_one, Rat.add_assoc]


/-! ### Order lemmas on ℚ -/

theorem add_le_add' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem le_add_nonneg_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := (Rat.add_le_add_left (c := a) (a := 0) (b := b)).mpr hb
  rwa [Rat.add_zero] at h

theorem nonneg_add' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb
  rwa [Rat.add_zero] at h

theorem nonpos_of_neg_nonneg {a : Rat} (h : 0 ≤ -a) : a ≤ 0 := by
  have := Rat.neg_le_neg h
  rwa [Rat.neg_neg, Rat.neg_zero] at this

theorem le_abs_self' (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs
  split
  · exact Rat.le_refl
  · rename_i h
    have hx : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have h2 := Rat.neg_le_neg hx
    rw [Rat.neg_zero] at h2
    exact Rat.le_trans hx h2

theorem neg_le_abs_self' (x : Rat) : -x ≤ x.abs := by
  have h := le_abs_self' (-x)
  rwa [Rat.abs_neg] at h

theorem abs_mul' (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (Rat.mul_nonneg hx hy)]
  · have hy' : 0 ≤ -y := by
      have := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp hy))
      rwa [Rat.neg_zero] at this
    have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg hx hy'
      rw [Rat.mul_neg] at h
      exact nonpos_of_neg_nonneg h
    rw [ite_eq_left hx, ite_eq_right hy]
    by_cases h0 : 0 ≤ x * y
    · have : x * y = 0 := Rat.le_antisymm hxy h0
      rw [ite_eq_left h0, Rat.mul_neg, this, Rat.neg_zero]
    · rw [ite_eq_right h0, Rat.mul_neg]
  · have hx' : 0 ≤ -x := by
      have := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp hx))
      rwa [Rat.neg_zero] at this
    have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg hx' hy
      rw [Rat.neg_mul] at h
      exact nonpos_of_neg_nonneg h
    rw [ite_eq_right hx, ite_eq_left hy]
    by_cases h0 : 0 ≤ x * y
    · have : x * y = 0 := Rat.le_antisymm hxy h0
      rw [ite_eq_left h0, Rat.neg_mul, this, Rat.neg_zero]
    · rw [ite_eq_right h0, Rat.neg_mul]
  · have hx' : 0 ≤ -x := by
      have := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp hx))
      rwa [Rat.neg_zero] at this
    have hy' : 0 ≤ -y := by
      have := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp hy))
      rwa [Rat.neg_zero] at this
    have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg hx' hy'
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
    rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hxy, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem mul_le_mul_nonneg {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)

/-! ### Component bounds on SU(2) -/

theorem comp_sq_le_one_H (H : SU2Q) : H.val.a * H.val.a ≤ 1 := by
  have hn := norm_H H
  have h := add_le_add' (add_le_add' (le_add_nonneg_right (a := H.val.a * H.val.a) (sq_nonneg H.val.b))
    (sq_nonneg H.val.c)) (sq_nonneg H.val.d)
  rw [hn] at h
  simpa only [Rat.add_zero] using h

theorem comp_sq_le_one_U (U : SU2Q) : U.val.a * U.val.a ≤ 1 := by
  have hn := norm_U U
  have h := add_le_add' (add_le_add' (le_add_nonneg_right (a := U.val.a * U.val.a) (sq_nonneg U.val.b))
    (sq_nonneg U.val.c)) (sq_nonneg U.val.d)
  rw [hn] at h
  simpa only [Rat.add_zero] using h

theorem le_one_of_sq_le_one {x : Rat} (h : x * x ≤ 1) : x ≤ 1 := by
  cases (Rat.le_total (a := x) (b := 1)) with
  | inl h1 => exact h1
  | inr h1 =>
    have h0 : 0 ≤ x := Rat.le_trans (by decide) h1
    have h2 : 1 * x ≤ x * x := Rat.mul_le_mul_of_nonneg_right h1 h0
    rw [Rat.one_mul] at h2
    exact Rat.le_trans h2 h

theorem neg_one_le_of_sq_le_one {x : Rat} (h : x * x ≤ 1) : -1 ≤ x := by
  cases (Rat.le_total (a := (-1 : Rat)) (b := x)) with
  | inl h1 => exact h1
  | inr h1 =>
    have h0 : 0 ≤ -x := by
      have := Rat.neg_le_neg h1
      rw [Rat.neg_neg] at this
      exact Rat.le_trans (by decide) this
    have h1' : 1 ≤ -x := by
      have := Rat.neg_le_neg h1
      rwa [Rat.neg_neg] at this
    have h2 : 1 * (-x) ≤ (-x) * (-x) := Rat.mul_le_mul_of_nonneg_right h1' h0
    rw [Rat.one_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h2
    have h4 : -x ≤ 1 := Rat.le_trans h2 h
    have h5 := Rat.neg_le_neg h4
    rw [Rat.neg_neg] at h5
    exact h5

theorem halfTr_le_one_H (H : SU2Q) : H.val.a ≤ 1 := le_one_of_sq_le_one (comp_sq_le_one_H H)
theorem neg_one_le_halfTr_H (H : SU2Q) : -1 ≤ H.val.a := neg_one_le_of_sq_le_one (comp_sq_le_one_H H)
theorem halfTr_le_one_U (U : SU2Q) : U.val.a ≤ 1 := le_one_of_sq_le_one (comp_sq_le_one_U U)
theorem neg_one_le_halfTr_U (U : SU2Q) : -1 ≤ U.val.a := neg_one_le_of_sq_le_one (comp_sq_le_one_U U)

theorem abs_halfTr_le_one_H (H : SU2Q) : H.val.a.abs ≤ 1 := by
  unfold Rat.abs
  split
  · exact halfTr_le_one_H H
  · have := Rat.neg_le_neg (neg_one_le_halfTr_H H)
    rwa [Rat.neg_neg] at this

theorem wilsonAction_H_eq (H : SU2Q) : wilsonAction H = 1 - H.val.a := rfl
theorem wilsonAction_U_eq (U : SU2Q) : wilsonAction U = 1 - U.val.a := rfl

theorem wilson_nonneg_H (H : SU2Q) : 0 ≤ wilsonAction H := by
  rw [wilsonAction_H_eq, Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero,
    Rat.sub_eq_add_neg]
  have h := add_le_add' (Rat.le_refl (a := (1 : Rat))) (Rat.neg_le_neg (halfTr_le_one_H H))
  rw [Rat.add_neg_cancel] at h
  exact h

theorem wilson_nonneg_U (U : SU2Q) : 0 ≤ wilsonAction U := by
  rw [wilsonAction_U_eq, Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero,
    Rat.sub_eq_add_neg]
  have h := add_le_add' (Rat.le_refl (a := (1 : Rat))) (Rat.neg_le_neg (halfTr_le_one_U U))
  rw [Rat.add_neg_cancel] at h
  exact h

theorem sub_le_self_of_nonneg {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_eq_add_neg]
  have hn : -b ≤ 0 := by
    have := Rat.neg_le_neg hb
    rwa [Rat.neg_zero] at this
  have h2 := add_le_add' (Rat.le_refl (a := a)) hn
  rwa [Rat.add_zero] at h2

theorem one_sub_sq_le_two_wilson_H (H : SU2Q) :
    1 - H.val.a * H.val.a ≤ 2 * wilsonAction H := by
  rw [one_sub_sq_wilson, ← wilsonAction_H_eq]
  have hw := wilson_nonneg_H H
  have h2 : 2 - wilsonAction H ≤ 2 := sub_le_self_of_nonneg hw
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 hw
  rw [Rat.mul_comm (wilsonAction H) 2] at h3
  exact h3

theorem one_sub_sq_le_two_wilson_U (U : SU2Q) :
    1 - U.val.a * U.val.a ≤ 2 * wilsonAction U := by
  rw [one_sub_sq_wilson, ← wilsonAction_U_eq]
  have hw := wilson_nonneg_U U
  have h2 : 2 - wilsonAction U ≤ 2 := sub_le_self_of_nonneg hw
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 hw
  rw [Rat.mul_comm (wilsonAction U) 2] at h3
  exact h3


/-! ### Dot-product bound -/

/-- Cancelling a positive factor 2 on the left of an inequality. -/
theorem le_of_two_mul_le_two_mul {x y : Rat} (h : 2 * x ≤ 2 * y) : x ≤ y :=
  Rat.le_of_mul_le_mul_left h (by decide)

theorem neg_mul_le_abs_mul (x y : Rat) : -(x * y) ≤ x.abs * y.abs := by
  have h := neg_le_abs_self' (x * y)
  rwa [abs_mul'] at h

theorem two_mul_half (x : Rat) : 2 * (x * (2 : Rat)⁻¹) = x := by
  rw [← Rat.mul_assoc, Rat.mul_comm 2 x, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide),
    Rat.mul_one]

set_option maxHeartbeats 4000000 in
/-- Expansion of the squared norm of h + u. -/
theorem expand_plus (h1 h2 h3 u1 u2 u3 : Rat) :
    (h1 + u1) * (h1 + u1) + (h2 + u2) * (h2 + u2) + (h3 + u3) * (h3 + u3) =
      ((h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3)) +
        2 * (h1 * u1 + h2 * u2 + h3 * u3) := by
  so3_ring

set_option maxHeartbeats 4000000 in
/-- Expansion of the squared norm of h − u. -/
theorem expand_minus (h1 h2 h3 u1 u2 u3 : Rat) :
    (h1 - u1) * (h1 - u1) + (h2 - u2) * (h2 - u2) + (h3 - u3) * (h3 - u3) =
      ((h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3)) +
        -(2 * (h1 * u1 + h2 * u2 + h3 * u3)) := by
  so3_ring

/-- −h·u ≤ (‖h‖² + ‖u‖²)/2. -/
theorem neg_dot_le (h1 h2 h3 u1 u2 u3 : Rat) :
    -(h1 * u1 + h2 * u2 + h3 * u3) ≤
      ((h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3)) * (2 : Rat)⁻¹ := by
  apply le_of_two_mul_le_two_mul
  rw [two_mul_half]
  have hp := nonneg_add' (nonneg_add' (sq_nonneg (h1 + u1)) (sq_nonneg (h2 + u2)))
    (sq_nonneg (h3 + u3))
  rw [expand_plus] at hp
  generalize hS : (h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3) = S at hp ⊢
  generalize hD : h1 * u1 + h2 * u2 + h3 * u3 = D at hp ⊢
  rw [Rat.le_iff_sub_nonneg] at hp ⊢
  have e1 : S + 2 * D - 0 = S + 2 * D := by
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  rw [e1] at hp
  rw [show (2 : Rat) * -D = -(2 * D) from Rat.mul_neg 2 D, Rat.sub_eq_add_neg, Rat.neg_neg]
  exact hp

/-- h·u ≤ (‖h‖² + ‖u‖²)/2. -/
theorem dot_le (h1 h2 h3 u1 u2 u3 : Rat) :
    h1 * u1 + h2 * u2 + h3 * u3 ≤
      ((h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3)) * (2 : Rat)⁻¹ := by
  apply le_of_two_mul_le_two_mul
  rw [two_mul_half]
  have hp := nonneg_add' (nonneg_add' (sq_nonneg (h1 - u1)) (sq_nonneg (h2 - u2)))
    (sq_nonneg (h3 - u3))
  rw [expand_minus] at hp
  generalize hS : (h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3) = S at hp ⊢
  generalize hD : h1 * u1 + h2 * u2 + h3 * u3 = D at hp ⊢
  rw [Rat.le_iff_sub_nonneg] at hp ⊢
  have e1 : S + -(2 * D) - 0 = S + -(2 * D) := by
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  rw [e1] at hp
  rw [Rat.sub_eq_add_neg]
  exact hp

/-- |h·u| ≤ (‖h‖² + ‖u‖²)/2. -/
theorem abs_dot_le (h1 h2 h3 u1 u2 u3 : Rat) :
    (h1 * u1 + h2 * u2 + h3 * u3).abs ≤
      ((h1 * h1 + h2 * h2 + h3 * h3) + (u1 * u1 + u2 * u2 + u3 * u3)) * (2 : Rat)⁻¹ := by
  unfold Rat.abs
  split
  · exact dot_le h1 h2 h3 u1 u2 u3
  · exact neg_dot_le h1 h2 h3 u1 u2 u3


/-! ### The joint linear bound -/

theorem vec_sq_H (H : SU2Q) :
    H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d = 1 - H.val.a * H.val.a := by
  have hn := norm_H H
  generalize H.val.a = a, H.val.b = b, H.val.c = c, H.val.d = d at hn ⊢
  have h1 : b * b + c * c + d * d = (a * a + b * b + c * c + d * d) + -(a * a) := by
    so3_ring
  rw [h1, hn, ← Rat.sub_eq_add_neg]

theorem vec_sq_U (U : SU2Q) :
    U.val.b * U.val.b + U.val.c * U.val.c + U.val.d * U.val.d = 1 - U.val.a * U.val.a := by
  have hn := norm_U U
  generalize U.val.a = a, U.val.b = b, U.val.c = c, U.val.d = d at hn ⊢
  have h1 : b * b + c * c + d * d = (a * a + b * b + c * c + d * d) + -(a * a) := by
    so3_ring
  rw [h1, hn, ← Rat.sub_eq_add_neg]

theorem half_inv_nonneg : 0 ≤ (2 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide))

/-- |(1 − h0²) + (1 − u0²)| / 2 ≤ wH + wU. -/
theorem half_sum_vec_le (U H : SU2Q) :
    ((H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d) +
      (U.val.b * U.val.b + U.val.c * U.val.c + U.val.d * U.val.d)) * (2 : Rat)⁻¹ ≤
      wilsonAction H + wilsonAction U := by
  rw [vec_sq_H, vec_sq_U]
  apply le_of_two_mul_le_two_mul
  rw [two_mul_half]
  have hH := one_sub_sq_le_two_wilson_H H
  have hU := one_sub_sq_le_two_wilson_U U
  have hs := add_le_add' hH hU
  -- hs : A + B ≤ 2 wH + 2 wU = 2 (wH + wU)
  have e : 2 * wilsonAction H + 2 * wilsonAction U = 2 * (wilsonAction H + wilsonAction U) := by
    rw [Rat.mul_add]
  rw [e] at hs
  exact hs

/-- −h0 · (h⃗·u⃗) ≤ wH + wU. -/
theorem neg_h0_dot_le (U H : SU2Q) :
    -(H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)) ≤
      wilsonAction H + wilsonAction U := by
  have h1 := neg_mul_le_abs_mul H.val.a
    (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)
  have h2 : H.val.a.abs * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d).abs ≤
      1 * ((H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)).abs :=
    Rat.mul_le_mul_of_nonneg_right (abs_halfTr_le_one_H H) Rat.abs_nonneg
  rw [Rat.one_mul] at h2
  have h3 := abs_dot_le H.val.b H.val.c H.val.d U.val.b U.val.c U.val.d
  have h4 := half_sum_vec_le U H
  exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h3 h4))

theorem one_sub_sq_nonneg_H (H : SU2Q) : 0 ≤ 1 - H.val.a * H.val.a := by
  rw [← vec_sq_H]
  exact nonneg_add' (nonneg_add' (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- u0 · (1 − h0²) ≤ 2 wH. -/
theorem u0_one_sub_sq_le (U H : SU2Q) :
    U.val.a * (1 - H.val.a * H.val.a) ≤ 2 * wilsonAction H := by
  have h1 : U.val.a * (1 - H.val.a * H.val.a) ≤ 1 * (1 - H.val.a * H.val.a) :=
    Rat.mul_le_mul_of_nonneg_right (halfTr_le_one_U U) (one_sub_sq_nonneg_H H)
  rw [Rat.one_mul] at h1
  exact Rat.le_trans h1 (one_sub_sq_le_two_wilson_H H)

/-- −u0 · (1 − h0²) ≤ 2 wH. -/
theorem neg_u0_one_sub_sq_le (U H : SU2Q) :
    -(U.val.a * (1 - H.val.a * H.val.a)) ≤ 2 * wilsonAction H := by
  have hpos := one_sub_sq_nonneg_H H
  have hneg : -1 ≤ U.val.a := neg_one_le_halfTr_U U
  have h1 : (-1) * (1 - H.val.a * H.val.a) ≤ U.val.a * (1 - H.val.a * H.val.a) :=
    Rat.mul_le_mul_of_nonneg_right hneg hpos
  rw [Rat.neg_mul, Rat.one_mul] at h1
  have h2 := Rat.neg_le_neg h1
  rw [Rat.neg_neg] at h2
  exact Rat.le_trans h2 (one_sub_sq_le_two_wilson_H H)

theorem h0_dot_le (U H : SU2Q) :
    H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d) ≤
      wilsonAction H + wilsonAction U := by
  have h := neg_h0_dot_le U H
  -- from −(h0 dot) ≤ ... we get nothing directly for h0 dot; use abs instead
  have h1 := le_abs_self'
    (H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d))
  rw [abs_mul'] at h1
  have h2 : H.val.a.abs * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d).abs ≤
      1 * ((H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)).abs :=
    Rat.mul_le_mul_of_nonneg_right (abs_halfTr_le_one_H H) Rat.abs_nonneg
  rw [Rat.one_mul] at h2
  have h3 := abs_dot_le H.val.b H.val.c H.val.d U.val.b U.val.c U.val.d
  have h4 := half_sum_vec_le U H
  exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h3 h4))

/-- The bracket in the closed form, as a rational expression. -/
def bracket (U H : SU2Q) : Rat :=
  U.val.a * (2 * wilsonAction H - wilsonAction H * wilsonAction H) -
    (1 - wilsonAction H) *
      (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)

theorem bracket_eq (U H : SU2Q) :
    bracket U H = U.val.a * (1 - H.val.a * H.val.a) +
      -(H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d)) := by
  unfold bracket
  rw [wilsonAction_H_eq]
  have hsq : 2 * (1 - H.val.a) - (1 - H.val.a) * (1 - H.val.a) = 1 - H.val.a * H.val.a := by
    generalize H.val.a = a
    so3_ring
  rw [hsq]
  have hw : 1 - (1 - H.val.a) = H.val.a := by
    rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.sub_eq_add_neg, Rat.add_comm H.val.a, ← Rat.add_assoc,
      Rat.add_neg_cancel, Rat.zero_add]
  rw [hw, Rat.sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
/-- Upper bound on the bracket: ≤ 3 wH + wU. -/
theorem bracket_le (U H : SU2Q) : bracket U H ≤ 3 * wilsonAction H + wilsonAction U := by
  rw [bracket_eq]
  have h1 := u0_one_sub_sq_le U H
  have h2 := neg_h0_dot_le U H
  have hs := add_le_add' h1 h2
  have e : 2 * wilsonAction H + (wilsonAction H + wilsonAction U) =
      3 * wilsonAction H + wilsonAction U := by
    rw [show (2 : Rat) = 1 + 1 from by rw [Rat.add_def]; rfl,
      show (3 : Rat) = 1 + 1 + 1 from by simp only [Rat.add_def]; rfl]
    simp only [Rat.add_mul, Rat.one_mul, Rat.add_assoc]
  rw [e] at hs
  exact hs

set_option maxHeartbeats 4000000 in
/-- Lower bound on the bracket: ≥ −(3 wH + wU). -/
theorem neg_bracket_le (U H : SU2Q) : -(bracket U H) ≤ 3 * wilsonAction H + wilsonAction U := by
  rw [bracket_eq]
  have h1 := neg_u0_one_sub_sq_le U H
  have h2 := h0_dot_le U H
  have e0 : -(U.val.a * (1 - H.val.a * H.val.a) +
      -(H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d))) =
      -(U.val.a * (1 - H.val.a * H.val.a)) +
      H.val.a * (H.val.b * U.val.b + H.val.c * U.val.c + H.val.d * U.val.d) := by
    rw [Rat.neg_add, Rat.neg_neg]
  rw [e0]
  have hs := add_le_add' h1 h2
  have e : 2 * wilsonAction H + (wilsonAction H + wilsonAction U) =
      3 * wilsonAction H + wilsonAction U := by
    rw [show (2 : Rat) = 1 + 1 from by rw [Rat.add_def]; rfl,
      show (3 : Rat) = 1 + 1 + 1 from by simp only [Rat.add_def]; rfl]
    simp only [Rat.add_mul, Rat.one_mul, Rat.add_assoc]
  rw [e] at hs
  exact hs

theorem four_thirds_nonneg : 0 ≤ (4 / 3 : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))

set_option maxHeartbeats 4000000 in
/-- Scaling: (4/3)(3 wH + wU) = 4 wH + (4/3) wU. -/
theorem scale_bound (x y : Rat) : (4 / 3) * (3 * x + y) = 4 * x + (4 / 3) * y := by
  rw [Rat.div_def, Rat.mul_add]
  have h43 : (4 : Rat) * (3 : Rat)⁻¹ * 3 = 4 := by
    rw [Rat.mul_assoc, Rat.inv_mul_cancel 3 (by decide), Rat.mul_one]
  rw [← Rat.mul_assoc (4 * 3⁻¹) 3 x, h43]

/-- **Unconditional joint linear upper bound** for the SO(3)-axis averaged twist-eater
action difference, for all `U, H` ∈ SU(2). -/
theorem avgSO3_le (U H : SU2Q) :
    avgSO3 U H ≤ 4 * wilsonAction H + (4 / 3) * wilsonAction U := by
  rw [avgSO3_closed]
  have hb := bracket_le U H
  have hs := Rat.mul_le_mul_of_nonneg_left hb four_thirds_nonneg
  rw [scale_bound] at hs
  exact hs

/-- **Unconditional joint linear lower bound** for the SO(3)-axis averaged twist-eater
action difference, for all `U, H` ∈ SU(2). -/
theorem le_avgSO3 (U H : SU2Q) :
    -(4 * wilsonAction H + (4 / 3) * wilsonAction U) ≤ avgSO3 U H := by
  rw [avgSO3_closed]
  have hb := neg_bracket_le U H
  have hs := Rat.mul_le_mul_of_nonneg_left hb four_thirds_nonneg
  rw [scale_bound] at hs
  have hs2 := Rat.neg_le_neg hs
  rw [Rat.mul_neg, Rat.neg_neg] at hs2
  exact hs2

/-! ### Special cases -/

theorem su2One_a : su2One.val.a = 1 := rfl
theorem su2One_b : su2One.val.b = 0 := rfl
theorem su2One_c : su2One.val.c = 0 := rfl
theorem su2One_d : su2One.val.d = 0 := rfl

set_option maxHeartbeats 4000000 in
/-- If the conjugated twist is trivial (`H = 1`), the average vanishes. -/
theorem avgSO3_su2One_right (U : SU2Q) : avgSO3 U su2One = 0 := by
  rw [avgSO3_closed]
  unfold wilsonAction halfTr
  rw [su2One_a, su2One_b, su2One_c, su2One_d]
  simp only [Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

set_option maxHeartbeats 4000000 in
/-- If `U = 1`, the average equals `(4/3)(2 wH − wH²)`. -/
theorem avgSO3_su2One_left (H : SU2Q) :
    avgSO3 su2One H = (4 / 3) * (2 * wilsonAction H - wilsonAction H * wilsonAction H) := by
  rw [avgSO3_closed]
  rw [su2One_a, su2One_b, su2One_c, su2One_d]
  simp only [Rat.mul_zero, Rat.zero_add, Rat.one_mul]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

/-- If `U = 1`, the average is at most `(8/3) wH`. -/
theorem avgSO3_su2One_left_le (H : SU2Q) : avgSO3 su2One H ≤ (8 / 3) * wilsonAction H := by
  rw [avgSO3_su2One_left]
  have hw := wilson_nonneg_H H
  have h1 : 2 * wilsonAction H - wilsonAction H * wilsonAction H ≤ 2 * wilsonAction H :=
    sub_le_self_of_nonneg (sq_nonneg _)
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 four_thirds_nonneg
  have e : (4 / 3) * (2 * wilsonAction H) = (8 / 3) * wilsonAction H := by
    rw [Rat.div_def, Rat.div_def]
    rw [Rat.mul_assoc, Rat.mul_comm 3⁻¹ (2 * wilsonAction H), ← Rat.mul_assoc, ← Rat.mul_assoc,
      show (4 : Rat) * 2 = 8 from by simp only [Rat.mul_def]; rfl, Rat.mul_assoc, Rat.mul_comm (wilsonAction H) 3⁻¹, ← Rat.mul_assoc]
  rw [e] at h2
  exact h2

end TwistEaterSO3Average
end YMNative
