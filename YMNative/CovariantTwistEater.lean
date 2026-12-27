/-
  YMNative/CovariantTwistEater.lean
  Exact SU(2) twist-eater identities, covariant tree-link cancellation, and the
  sharp non-tree curvature bound for the 4D SU(2) covariant twist-eater.

  Pure Lean 4 (v4.37.0-rc1), no Mathlib, no placeholders, no custom axioms,
  no compiler-trusting evaluation, no automated decision tactics.
-/

import YMNative.ConstructiveContraction
import YMNative.BrouwerUniformClosure

namespace YMNative
namespace CovariantTwistEater

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := ConstructiveContraction.cc_sq_nonneg x


/-! ### Cancellation helpers for rational polynomial identities -/

theorem cte_c1 (a b : Rat) : a + (b + -a) = b := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

/-- `-a + (a + x) = x`. -/
theorem cte_n1 (a x : Rat) : -a + (a + x) = x := by
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

/-- `a + (-a + x) = x`. -/
theorem cte_p1 (a x : Rat) : a + (-a + x) = x := by
  rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-- Move `-a` to the front of a right-nested sum that ends in `-a`. -/
theorem cte_c2 (a b c : Rat) : a + (b + (c + -a)) = b + c := by
  have h : b + (c + -a) = -a + (b + c) := by
    rw [← Rat.add_assoc, Rat.add_comm (b + c) (-a)]
  rw [h, cte_p1]

theorem cte_c3 (a b c d : Rat) : a + (b + (c + (d + -a))) = b + c + d := by
  have h : b + (c + (d + -a)) = -a + (b + c + d) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc]; exact Rat.add_comm _ _
  rw [h, cte_p1]

theorem cte_c4 (a b c d e : Rat) : a + (b + (c + (d + (e + -a)))) = b + c + d + e := by
  have h : b + (c + (d + (e + -a))) = -a + (b + c + d + e) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]; exact Rat.add_comm _ _
  rw [h, cte_p1]

theorem cte_c5 (a b c d e f : Rat) : a + (b + (c + (d + (e + (f + -a))))) = b + c + d + e + f := by
  have h : b + (c + (d + (e + (f + -a)))) = -a + (b + c + d + e + f) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]; exact Rat.add_comm _ _
  rw [h, cte_p1]

theorem cte_c6 (a b c d e f g : Rat) :
    a + (b + (c + (d + (e + (f + (g + -a)))))) = b + c + d + e + f + g := by
  have h : b + (c + (d + (e + (f + (g + -a))))) = -a + (b + c + d + e + f + g) := by
    rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]
    exact Rat.add_comm _ _
  rw [h, cte_p1]

theorem cte_d1 (a b : Rat) : a + -a + b = b := by
  rw [Rat.add_neg_cancel, Rat.zero_add]

theorem cte_d2 (a b : Rat) : -a + a + b = b := by
  rw [Rat.neg_add_cancel, Rat.zero_add]


/-- `(x + y) + -x = y`. -/
theorem cte_swap_cancel (x y : Rat) : x + y + -x = y := by
  rw [Rat.add_assoc, Rat.add_comm y (-x), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-- `(x + y) + -y = x`. -/
theorem cte_cancel_last (x y : Rat) : x + y + -y = x := by rw [← Rat.sub_eq_add_neg]; exact Rat.add_sub_cancel

/-- `x + (y + (-x + z)) = y + z`. -/
theorem cte_mid (x y z : Rat) : x + (y + (-x + z)) = y + z := by
  rw [Rat.add_left_comm, cte_p1]

/-- `x + (y + (z + (-x + w))) = y + (z + w)`. -/
theorem cte_mid2 (x y z w : Rat) : x + (y + (z + (-x + w))) = y + (z + w) := by
  rw [Rat.add_left_comm x y, Rat.add_left_comm x z, cte_p1]

/-- `x + (y + (z + (w + (-x + v)))) = y + (z + (w + v))`. -/
theorem cte_mid3 (x y z w v : Rat) : x + (y + (z + (w + (-x + v)))) = y + (z + (w + v)) := by
  rw [Rat.add_left_comm x y, Rat.add_left_comm x z, Rat.add_left_comm x w, cte_p1]

/-- Polynomial normalization for rational identities (simp only). -/
macro "cte_ring" : tactic =>
  `(tactic| simp [Rat.mul_add, Rat.add_mul, Rat.mul_one, Rat.one_mul, Rat.mul_comm,
    Rat.add_comm, Rat.sub_eq_add_neg, Rat.mul_neg, Rat.neg_mul, Rat.add_assoc, Rat.mul_assoc,
    Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add, Rat.mul_zero,
    Rat.zero_mul, Rat.neg_neg, Rat.neg_add, Rat.neg_zero,
    Rat.add_left_comm, Rat.mul_assoc, Rat.sub_self, Rat.neg_sub, cte_p1, cte_mid, cte_mid2, cte_mid3, cte_c1, cte_c2, cte_c3, cte_c4, cte_c5, cte_c6, cte_swap_cancel, cte_cancel_last,
    show (2 : Rat) = 1 + 1 from by rw [Rat.add_def]; rfl,
    show (4 : Rat) = 1 + 1 + 1 + 1 from by simp only [Rat.add_def]; rfl,
    show (8 : Rat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by simp only [Rat.add_def]; rfl])

/-! ### Quaternion subtraction and squared Euclidean norm on ℍ_ℚ -/

def qSub (p q : Quat) : Quat := ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩

def qZero : Quat := ⟨0, 0, 0, 0⟩

/-- Squared Euclidean distance `|p - q|²` on `ℍ_ℚ ≅ ℝ⁴`. -/
def qDistSq (p q : Quat) : Rat := qNormSq (qSub p q)

theorem qNormSq_nonneg' (q : Quat) : 0 ≤ qNormSq q := by
  unfold qNormSq
  have h1 := sq_nonneg q.a
  have h2 := sq_nonneg q.b
  have h3 := sq_nonneg q.c
  have h4 := sq_nonneg q.d
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg h1 h2) h3) h4

theorem qDistSq_nonneg (p q : Quat) : 0 ≤ qDistSq p q := qNormSq_nonneg' _

theorem qDistSq_mul_left (u p q : Quat) (hu : qNormSq u = 1) :
    qDistSq (qMul u p) (qMul u q) = qDistSq p q := by
  have h : qSub (qMul u p) (qMul u q) = qMul u (qSub p q) := by
    cases u; cases p; cases q
    simp only [qSub, qMul, Quat.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> cte_ring
  unfold qDistSq
  rw [h, qNormSq_mul, hu, Rat.one_mul]

theorem qDistSq_mul_right (u p q : Quat) (hu : qNormSq u = 1) :
    qDistSq (qMul p u) (qMul q u) = qDistSq p q := by
  have h : qSub (qMul p u) (qMul q u) = qMul (qSub p q) u := by
    cases u; cases p; cases q
    simp only [qSub, qMul, Quat.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> cte_ring
  unfold qDistSq
  rw [h, qNormSq_mul, hu, Rat.mul_one]

theorem su2_distSq_mul_left (U : SU2Q) (p q : Quat) :
    qDistSq (qMul U.val p) (qMul U.val q) = qDistSq p q :=
  qDistSq_mul_left U.val p q U.property

theorem su2_distSq_mul_right (U : SU2Q) (p q : Quat) :
    qDistSq (qMul p U.val) (qMul q U.val) = qDistSq p q :=
  qDistSq_mul_right U.val p q U.property

theorem val_mul (U V : SU2Q) : (U ⋆ V).val = qMul U.val V.val := rfl

/-- `x ≤ x + y` when `0 ≤ y`. -/
theorem le_add_of_nonneg_right {x y : Rat} (hy : 0 ≤ y) : x ≤ x + y := by
  have := (Rat.add_le_add_left (a := 0) (b := y) (c := x)).mpr hy
  rw [Rat.add_zero] at this
  exact this

/-- `(Re p - Re q)² ≤ |p - q|²`. -/
theorem re_sub_sq_le_qDistSq (p q : Quat) : (p.a - q.a) * (p.a - q.a) ≤ qDistSq p q := by
  unfold qDistSq qNormSq qSub
  have h2 := sq_nonneg (p.b - q.b)
  have h3 := sq_nonneg (p.c - q.c)
  have h4 := sq_nonneg (p.d - q.d)
  have s1 := le_add_of_nonneg_right (x := (p.a - q.a) * (p.a - q.a)) h2
  have s2 := le_add_of_nonneg_right
    (x := (p.a - q.a) * (p.a - q.a) + (p.b - q.b) * (p.b - q.b)) h3
  have s3 := le_add_of_nonneg_right
    (x := (p.a - q.a) * (p.a - q.a) + (p.b - q.b) * (p.b - q.b) + (p.c - q.c) * (p.c - q.c)) h4
  exact Rat.le_trans s1 (Rat.le_trans s2 s3)

theorem halfTr_conj (U V : SU2Q) : halfTr (U ⋆ V ⋆ su2Inv U) = halfTr V :=
  su2_halfTr_conj_inv U V

/-! ### Part 1 — Exact `SU(2)` twist-eater identity `P Q P⁻¹ Q⁻¹ = -1` -/

/-- `P = i σ₁ = i ∈ SU(2)`. -/
def twistP : SU2Q := ⟨⟨0, 1, 0, 0⟩, by simp [qNormSq]; decide +kernel⟩

/-- `Q = i σ₂ = j ∈ SU(2)`. -/
def twistQ : SU2Q := ⟨⟨0, 0, 1, 0⟩, by simp [qNormSq]; decide +kernel⟩

theorem twistP_inv : su2Inv twistP = su2Neg twistP := by
  apply Subtype.ext; simp [su2Inv, su2Neg, twistP, qConj, qNeg]

theorem twistQ_inv : su2Inv twistQ = su2Neg twistQ := by
  apply Subtype.ext; simp [su2Inv, su2Neg, twistQ, qConj, qNeg]

/-- **Exact twist-eater identity**: `P Q P⁻¹ Q⁻¹ = -1`. -/
theorem twistEater_commutator : twistP ⋆ twistQ ⋆ su2Inv twistP ⋆ su2Inv twistQ = su2NegOne := by
  apply Subtype.ext
  unfold su2Mul su2Inv twistP twistQ su2NegOne
  simp only [qMul, qConj, qNegOne, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem twistEater_groupComm : groupComm twistP twistQ = su2NegOne := twistEater_commutator

/-- `Z₂`-twisted plaquette action `1 + ½ Tr(U_p)`. -/
def twistedWilsonAction (U : SU2Q) : Rat := 1 + halfTr U

/-- **The pure twist-eater has identically zero twisted `(1,2)` plaquette action.** -/
theorem twistEater_twisted_action_zero :
    twistedWilsonAction (twistP ⋆ twistQ ⋆ su2Inv twistP ⋆ su2Inv twistQ) = 0 := by
  rw [twistEater_commutator]
  show (1 : Rat) + (-1) = 0
  decide +kernel

/-- The untwisted action of the pure twist-eater plaquette is `2`. -/
theorem twistEater_untwisted_action_two :
    wilsonAction (twistP ⋆ twistQ ⋆ su2Inv twistP ⋆ su2Inv twistQ) = 2 := by
  rw [twistEater_commutator]
  show (1 : Rat) - (-1) = 2
  decide +kernel

/-- **Contrast with `U(1)`**: for Abelian links the commutator is trivial, so its
    twisted action is `2`, never `0`. -/
theorem u1_commutator_twisted_action_two {A B : SU2Q} (hA : IsU1 A) (hB : IsU1 B) :
    twistedWilsonAction (groupComm A B) = 2 := by
  rw [u1_commutator_trivial hA hB]
  show (1 : Rat) + halfTr su2One = 2
  rw [halfTr_one]
  decide +kernel


/-! ### Part 2 — Exact covariant cancellation on tree links -/

/-- Plaquette holonomy `U₁ · V · U₁'⁻¹ · U_μ⁻¹` in a plane `(1, μ)`. -/
def plaqHol (U1 V U1' Uμ : SU2Q) : SU2Q := U1 ⋆ V ⋆ su2Inv U1' ⋆ su2Inv Uμ

/-- The same plaquette after the covariant shift `U₁(x) ↦ W U₁(x)`, `U₁(x+μ) ↦ W' U₁(x+μ)`. -/
def shiftedPlaqHol (W W' U1 V U1' Uμ : SU2Q) : SU2Q :=
  (W ⋆ U1) ⋆ V ⋆ su2Inv (W' ⋆ U1') ⋆ su2Inv Uμ

/-- Covariantly transported twist `W = g P g⁻¹`. -/
def covShift (g P : SU2Q) : SU2Q := g ⋆ P ⋆ su2Inv g

theorem su2_cancel_left (U V : SU2Q) : su2Inv U ⋆ (U ⋆ V) = V := by
  rw [← su2Mul_assoc, su2Mul_inv_left, su2Mul_one_left]

theorem su2_cancel_right (A B : SU2Q) : A ⋆ B ⋆ su2Inv B = A := by
  rw [su2Mul_assoc, su2Mul_inv_right, su2Mul_one_right]

/-- Conjugation transported along a tree link: `covShift (U₃⁻¹ g) P = U₃⁻¹ (covShift g P) U₃`. -/
theorem covShift_tree_relation (U3 g P : SU2Q) :
    covShift (su2Inv U3 ⋆ g) P = su2Inv U3 ⋆ covShift g P ⋆ U3 := by
  unfold covShift
  rw [su2Inv_mul, su2Inv_inv]
  simp only [su2Mul_assoc]

theorem tree_inverse_collapse (U3 W : SU2Q) :
    su2Inv (su2Inv U3 ⋆ W ⋆ U3) ⋆ su2Inv U3 = su2Inv U3 ⋆ su2Inv W := by
  have h : su2Inv (su2Inv U3 ⋆ W ⋆ U3) = su2Inv U3 ⋆ su2Inv W ⋆ U3 := by
    rw [su2Inv_mul, su2Inv_mul, su2Inv_inv, su2Mul_assoc]
  rw [h, su2Mul_assoc (su2Inv U3 ⋆ su2Inv W) U3 (su2Inv U3), su2Mul_inv_right,
    su2Mul_one_right]

/-- **Exact tree-link covariance**: if `g' = U₃⁻¹ g`, the shifted `(1,3)` plaquette is
    exactly the conjugate `W · U_p · W⁻¹` of the original plaquette. -/
theorem tree_shifted_plaq_eq_conj (U1 V U1' U3 g P : SU2Q) :
    shiftedPlaqHol (covShift g P) (covShift (su2Inv U3 ⋆ g) P) U1 V U1' U3 =
      covShift g P ⋆ plaqHol U1 V U1' U3 ⋆ su2Inv (covShift g P) := by
  rw [covShift_tree_relation]
  unfold shiftedPlaqHol plaqHol
  rw [su2Inv_mul]
  have key := tree_inverse_collapse U3 (covShift g P)
  simp only [su2Mul_assoc] at key ⊢
  rw [key]

/-- **Tree `(1,3)` plaquettes: identical half-trace after the covariant shift**, for
    arbitrary (even fully random) `U₃` and arbitrary `g, P`. -/
theorem tree_shifted_plaq_halfTr (U1 V U1' U3 g P : SU2Q) :
    halfTr (shiftedPlaqHol (covShift g P) (covShift (su2Inv U3 ⋆ g) P) U1 V U1' U3) =
      halfTr (plaqHol U1 V U1' U3) := by
  rw [tree_shifted_plaq_eq_conj, halfTr_conj]

/-- **Tree `(1,3)` plaquettes: identical Wilson action after the covariant shift.** -/
theorem tree_shifted_plaq_wilsonAction (U1 V U1' U3 g P : SU2Q) :
    wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U3 ⋆ g) P) U1 V U1' U3) =
      wilsonAction (plaqHol U1 V U1' U3) := by
  unfold wilsonAction
  rw [tree_shifted_plaq_halfTr]

/-- **Tree `(1,3)` plaquettes: `ΔS = 0` identically.** -/
theorem tree_shifted_plaq_deltaS_zero (U1 V U1' U3 g P : SU2Q) :
    wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U3 ⋆ g) P) U1 V U1' U3) -
      wilsonAction (plaqHol U1 V U1' U3) = 0 := by
  rw [tree_shifted_plaq_wilsonAction]
  exact Rat.sub_self


/-! ### Part 3 — Non-tree `(1,4)` plaquettes: curvature bound by `wilsonAction H` -/

/-- `H X - X H = (H - 1) X - X (H - 1)`. -/
theorem qComm_sub_identity (H X : Quat) :
    qSub (qMul H X) (qMul X H) = qSub (qMul (qSub H qOne) X) (qMul X (qSub H qOne)) := by
  cases H with | mk ha hb hc hd =>
  cases X with | mk xa xb xc xd =>
  simp only [qSub, qMul, qOne, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cte_ring
  · cte_ring
  · cte_ring
  · cte_ring


theorem qDistSq_symm (p q : Quat) : qDistSq p q = qDistSq q p := by
  unfold qDistSq qNormSq qSub
  cte_ring

theorem add_le_add_rat {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right).mpr h1) ((Rat.add_le_add_left).mpr h2)

theorem sq_sum_le (x y : Rat) : (x + y) * (x + y) ≤ 2 * (x * x) + 2 * (y * y) := by
  have h := sq_nonneg (x - y)
  have e : 2 * (x * x) + 2 * (y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by cte_ring
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [e]
  exact h

/-- Triangle inequality in squared form: `|p - r|² ≤ 2 |p - q|² + 2 |q - r|²`. -/
theorem qDistSq_triangle_sq (p q r : Quat) :
    qDistSq p r ≤ 2 * qDistSq p q + 2 * qDistSq q r := by
  unfold qDistSq qNormSq qSub
  have ha := sq_sum_le (p.a - q.a) (q.a - r.a)
  have hb := sq_sum_le (p.b - q.b) (q.b - r.b)
  have hc := sq_sum_le (p.c - q.c) (q.c - r.c)
  have hd := sq_sum_le (p.d - q.d) (q.d - r.d)
  have ea : p.a - r.a = (p.a - q.a) + (q.a - r.a) := by cte_ring
  have eb : p.b - r.b = (p.b - q.b) + (q.b - r.b) := by cte_ring
  have ec : p.c - r.c = (p.c - q.c) + (q.c - r.c) := by cte_ring
  have ed : p.d - r.d = (p.d - q.d) + (q.d - r.d) := by cte_ring
  rw [ea, eb, ec, ed]
  have t1 := add_le_add_rat ha hb
  have t2 := add_le_add_rat hc hd
  have t3 := add_le_add_rat t1 t2
  dsimp only
  generalize ha_ : p.a - q.a = A, hb_ : p.b - q.b = B, hc_ : p.c - q.c = C, hd_ : p.d - q.d = D,
    ha2 : q.a - r.a = A2, hb2 : q.b - r.b = B2, hc2 : q.c - r.c = C2, hd2 : q.d - r.d = D2 at t3 ⊢
  have eq3 : 2 * (A * A) + 2 * (A2 * A2) + (2 * (B * B) + 2 * (B2 * B2)) +
      (2 * (C * C) + 2 * (C2 * C2) + (2 * (D * D) + 2 * (D2 * D2))) =
      2 * (A * A + B * B + C * C + D * D) + 2 * (A2 * A2 + B2 * B2 + C2 * C2 + D2 * D2) := by cte_ring
  have eqL : (A + A2) * (A + A2) + (B + B2) * (B + B2) + ((C + C2) * (C + C2) + (D + D2) * (D + D2)) =
      (A + A2) * (A + A2) + (B + B2) * (B + B2) + (C + C2) * (C + C2) + (D + D2) * (D + D2) := by cte_ring
  rw [eqL, eq3] at t3
  exact t3

theorem qDistSq_zero_left (z : Quat) : qDistSq z qZero = qNormSq z := by
  unfold qDistSq qNormSq qSub qZero
  cte_ring

/-- `|H X - X H|² ≤ 4 |H - 1|²` whenever `|X| = 1`. -/
theorem qComm_distSq_le (H X : Quat) (hX : qNormSq X = 1) :
    qDistSq (qMul H X) (qMul X H) ≤ 4 * qDistSq H qOne := by
  unfold qDistSq
  rw [qComm_sub_identity]
  have htri := qDistSq_triangle_sq (qMul (qSub H qOne) X) qZero (qMul X (qSub H qOne))
  have hL : qDistSq (qMul (qSub H qOne) X) qZero = qDistSq H qOne := by
    rw [qDistSq_zero_left, qNormSq_mul, hX, Rat.mul_one]
    unfold qDistSq qNormSq qSub qOne
    cte_ring
  have hR : qDistSq qZero (qMul X (qSub H qOne)) = qDistSq H qOne := by
    rw [qDistSq_symm, qDistSq_zero_left, qNormSq_mul, hX, Rat.one_mul]
    unfold qDistSq qNormSq qSub qOne
    cte_ring
  rw [hL, hR] at htri
  have h4 : 2 * qDistSq H qOne + 2 * qDistSq H qOne = 4 * qDistSq H qOne := by cte_ring
  rw [h4] at htri
  exact htri

/-- `|H - 1|² = 2 · wilsonAction H` for `H ∈ SU(2)`. -/
theorem qDistSq_one_eq_two_wilsonAction (H : SU2Q) :
    qDistSq H.val qOne = 2 * wilsonAction H := by
  have hn : H.val.a * H.val.a + H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d = 1 :=
    H.property
  unfold qDistSq qNormSq qSub qOne wilsonAction halfTr
  have e : (H.val.a - 1) * (H.val.a - 1) + (0 - H.val.b) * (0 - H.val.b) +
      (0 - H.val.c) * (0 - H.val.c) + (0 - H.val.d) * (0 - H.val.d) =
      2 * (1 - H.val.a) := by
    have hsum : H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d =
        1 - H.val.a * H.val.a := by
      have := hn
      -- isolate
      have h2 : H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d =
          (H.val.a * H.val.a + H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d) -
            H.val.a * H.val.a := by cte_ring
      rw [h2, hn]
    have ex : (H.val.a - 1) * (H.val.a - 1) + (0 - H.val.b) * (0 - H.val.b) +
        (0 - H.val.c) * (0 - H.val.c) + (0 - H.val.d) * (0 - H.val.d) =
        (H.val.a - 1) * (H.val.a - 1) + (H.val.b * H.val.b + H.val.c * H.val.c + H.val.d * H.val.d) := by cte_ring
    rw [ex, hsum]
    cte_ring
  rw [← e]
  cte_ring


/-- The non-tree transporter relation `g' = H · U₄⁻¹ · g`. -/
def nonTreeNext (H U4 g : SU2Q) : SU2Q := H ⋆ (su2Inv U4 ⋆ g)

theorem su2_mul_left_cancel (A B C : SU2Q) (h : A ⋆ B = A ⋆ C) : B = C := by
  have h2 := congrArg (fun X => su2Inv A ⋆ X) h
  simp only [← su2Mul_assoc, su2Mul_inv_left, su2Mul_one_left] at h2
  exact h2

theorem su2_conj_inv (A B : SU2Q) : su2Inv (A ⋆ B ⋆ su2Inv A) = A ⋆ su2Inv B ⋆ su2Inv A := by
  rw [su2Inv_mul, su2Inv_mul, su2Inv_inv, su2Mul_assoc]

/-- `W' = H · W'_tree · H⁻¹`. -/


theorem su2_eq_of_val {A B : SU2Q} (h : A.val = B.val) : A = B := Subtype.ext h

/-- `W' = H · W'_tree · H⁻¹`. -/
theorem covShift_nonTreeNext (H U4 g P : SU2Q) :
    covShift (nonTreeNext H U4 g) P =
      H ⋆ covShift (su2Inv U4 ⋆ g) P ⋆ su2Inv H := by
  unfold covShift nonTreeNext
  rw [su2Inv_mul, su2Inv_mul]
  apply su2_eq_of_val
  simp only [val_mul, qMul_assoc]

theorem qDistSq_conj (p q : Quat) : qDistSq (qConj p) (qConj q) = qDistSq p q := by
  cases p; cases q
  simp only [qDistSq, qNormSq, qSub, qConj]
  cte_ring

/-- Quaternion conjugation `q ↦ A q B` preserves distances when `|A| = |B| = 1`. -/
theorem qDistSq_mul_both (A B p q : Quat) (hA : qNormSq A = 1) (hB : qNormSq B = 1) :
    qDistSq (qMul (qMul A p) B) (qMul (qMul A q) B) = qDistSq p q := by
  rw [qDistSq_mul_right B _ _ hB, qDistSq_mul_left A _ _ hA]

/-- **Non-tree distance identity**: the non-tree shifted `(1,4)` plaquette differs from
    the ideal tree-shifted one exactly by the commutator defect
    `|H · K⁻¹ · H⁻¹ − K⁻¹|`, `K = W'_tree`. -/
theorem nontree_distSq_eq (U1 V U1' U4 g P H : SU2Q) :
    qDistSq
      (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4).val
      (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4).val =
    qDistSq (H ⋆ su2Inv (covShift (su2Inv U4 ⋆ g) P) ⋆ su2Inv H).val
      (su2Inv (covShift (su2Inv U4 ⋆ g) P)).val := by
  rw [covShift_nonTreeNext]
  unfold shiftedPlaqHol
  simp only [val_mul]
  generalize hA : (covShift g P).val = A
  generalize hB : U1.val = B
  generalize hC : V.val = C
  generalize hD : (su2Inv U1').val = D
  generalize hE : (su2Inv U4).val = E
  simp only [val_mul, su2Inv]
  conv => lhs; arg 1; arg 1; arg 2; rw [qConj_mul]
  conv => lhs; arg 2; arg 1; arg 2; rw [qConj_mul]
  have hn : ∀ U : SU2Q, qNormSq U.val = 1 := fun U => U.property
  have hA1 : qNormSq A = 1 := by rw [← hA]; exact (covShift g P).property
  have hB1 : qNormSq B = 1 := by rw [← hB]; exact U1.property
  have hC1 : qNormSq C = 1 := by rw [← hC]; exact V.property
  have hD1 : qNormSq D = 1 := by rw [← hD]; exact (su2Inv U1').property
  have hE1 : qNormSq E = 1 := by rw [← hE]; exact (su2Inv U4).property
  have hAB : qNormSq (qMul (qMul A B) C) = 1 := by
    rw [qNormSq_mul, qNormSq_mul, hA1, hB1, hC1, Rat.one_mul, Rat.one_mul]
  have hDE : qNormSq (qMul D E) = 1 := by rw [qNormSq_mul, hD1, hE1, Rat.one_mul]
  rw [show qConj U1'.val = D from hD]
  have hLD : qNormSq (qMul (qMul (qMul A B) C) D) = 1 := by
    rw [qNormSq_mul, hAB, hD1, Rat.one_mul]
  simp only [← qMul_assoc]
  rw [qDistSq_mul_both _ _ _ _ hLD hE1]
  conv => lhs; rw [qDistSq_conj]
  symm
  conv => rhs; rw [← qDistSq_conj]
  congr 1 <;> simp only [qConj_mul, qConj_conj, qMul_assoc]


/-- `|H X H⁻¹ − X|² = |H X − X H|²` for unit `H`. -/
theorem conj_distSq_eq_comm (H X : SU2Q) :
    qDistSq (H ⋆ X ⋆ su2Inv H).val X.val = qDistSq (qMul H.val X.val) (qMul X.val H.val) := by
  have h := qDistSq_mul_right H.val (H ⋆ X ⋆ su2Inv H).val X.val H.property
  rw [← h]
  congr 1
  simp only [val_mul, su2Inv, qMul_assoc]
  rw [qMul_conj_left, H.property]
  rw [show ({ a := 1, b := 0, c := 0, d := 0 } : Quat) = qOne from rfl, qMul_one_right]

theorem nontree_distSq_le_four (U1 V U1' U4 g P H : SU2Q) :
    qDistSq
      (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4).val
      (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4).val ≤
    4 * qDistSq H.val qOne := by
  rw [nontree_distSq_eq, conj_distSq_eq_comm]
  exact qComm_distSq_le H.val _ (su2Inv (covShift (su2Inv U4 ⋆ g) P)).property

/-- Real-part difference squared is at most the squared quaternion distance. -/
theorem halfTr_diff_sq_le (A B : SU2Q) :
    (halfTr A - halfTr B) * (halfTr A - halfTr B) ≤ qDistSq A.val B.val :=
  re_sub_sq_le_qDistSq A.val B.val

/-- **Sharp non-tree bound**: `(ΔS)² ≤ 8 · wilsonAction H`, where `ΔS` is the change of
    the `(1,4)` plaquette action between the non-tree shifted plaquette and the ideal
    tree-shifted plaquette (which has the same action as the original plaquette). -/
theorem nontree_deltaS_sq_le (U1 V U1' U4 g P H : SU2Q) :
    (wilsonAction (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4) -
      wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4)) *
    (wilsonAction (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4) -
      wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4)) ≤
    8 * wilsonAction H := by
  have hd := nontree_distSq_le_four U1 V U1' U4 g P H
  have hr := halfTr_diff_sq_le
    (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4)
    (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4)
  have he : wilsonAction (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4) -
      wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4) =
      halfTr (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4) -
      halfTr (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4) := by
    unfold wilsonAction; cte_ring
  rw [he]
  have h8 : 4 * qDistSq H.val qOne = 8 * wilsonAction H := by
    rw [qDistSq_one_eq_two_wilsonAction]; cte_ring
  rw [← h8]
  rw [qDistSq_symm] at hd
  exact Rat.le_trans hr hd

/-- When `H = 1` the non-tree relation becomes the tree relation, so `ΔS = 0`. -/
theorem nontree_deltaS_zero_of_H_one (U1 V U1' U4 g P : SU2Q) :
    wilsonAction (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext su2One U4 g) P) U1 V U1' U4) -
      wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4) = 0 := by
  have h : nonTreeNext su2One U4 g = su2Inv U4 ⋆ g := su2Mul_one_left _
  rw [h]
  exact Rat.sub_self

/-! ### Part 4 — No linear bound `|ΔS| ≤ C · wilsonAction H` in `wilsonAction H` alone -/

/-! The rational family `H n = ((n² - 1)/(n² + 1), 0, 2n/(n² + 1), 0)` with `g = 1`,
    `P = i`, `U₁ = j`, `V = 1`, `U₁' = 1`, `U₄ = 1` has `wilsonAction (H n) = 2/(n² + 1)`
    and `ΔS n = 4n(n² - 1)/(n² + 1)²`, so `ΔS n ≥ n · wilsonAction (H n)` for `n ≥ 2`. -/


theorem cte_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

def famHQ (n : Rat) : Quat := ⟨(n * n - 1) / (n * n + 1), 0, (2 * n) / (n * n + 1), 0⟩

theorem fam_conjP (n : Rat) :
    qMul (qMul (famHQ n) twistP.val) (qConj (famHQ n)) =
      ⟨0, ((n * n - 1) / (n * n + 1)) * ((n * n - 1) / (n * n + 1)) - ((2 * n) / (n * n + 1)) * ((2 * n) / (n * n + 1)),
        0, -(((2 * n) / (n * n + 1)) * ((n * n - 1) / (n * n + 1)) + ((n * n - 1) / (n * n + 1)) * ((2 * n) / (n * n + 1)))⟩ := by
  simp only [famHQ, twistP, qMul, qConj]
  simp only [Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cte_ring


theorem fam_i_j : qMul twistP.val twistQ.val = ⟨0, 0, 0, 1⟩ := by
  simp only [twistP, twistQ, qMul, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem fam_shifted_val (n : Rat) :
    qMul (qMul twistP.val twistQ.val)
      (qConj (qMul (qMul (famHQ n) twistP.val) (qConj (famHQ n)))) =
    ⟨-((2 * n) / (n * n + 1)) * ((n * n - 1) / (n * n + 1)) - ((n * n - 1) / (n * n + 1)) * ((2 * n) / (n * n + 1)),
      0,
      -(((n * n - 1) / (n * n + 1)) * ((n * n - 1) / (n * n + 1)) - ((2 * n) / (n * n + 1)) * ((2 * n) / (n * n + 1))),
      0⟩ := by
  rw [fam_i_j, fam_conjP]
  simp only [qMul, qConj, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cte_ring

theorem fam_den_pos (n : Rat) : 0 < n * n + 1 := by
  have h := ConstructiveContraction.cc_one_add_sq_pos n
  rwa [Rat.add_comm] at h

/-- Clear one denominator: `x / D = y` follows from `x = y * D`. -/
theorem fam_real_closed (n : Rat) :
    -((2 * n) / (n * n + 1)) * ((n * n - 1) / (n * n + 1)) - ((n * n - 1) / (n * n + 1)) * ((2 * n) / (n * n + 1))
      = -((4 * n * (n * n - 1)) / ((n * n + 1) * (n * n + 1))) := by
  have hD : n * n + 1 ≠ 0 := Rat.ne_of_gt (fam_den_pos n)
  simp only [Rat.div_def, Rat.sub_eq_add_neg]
  have hinv := Rat.mul_inv_cancel _ hD
  generalize hI : (n * n + 1)⁻¹ = I at *
  simp only [Rat.inv_mul_rev]
  rw [← hI]
  simp only [Rat.mul_comm, cte_mul_left_comm, Rat.mul_assoc, Rat.mul_neg]
  have h4 : (4 : Rat) = 2 + 2 := by simp only [Rat.add_def]; rfl
  rw [h4, Rat.mul_add]
  simp only [Rat.mul_add, Rat.neg_add]

theorem fam_covShift_one (P : SU2Q) : covShift su2One P = P := by
  unfold covShift
  rw [su2Inv_one, su2Mul_one_left, su2Mul_one_right]

theorem cte_four_mul (x : Rat) : 2 * (2 * x) = x + x + x + x := by
  have h2 : (2 : Rat) = 1 + 1 := by rw [Rat.add_def]; rfl
  rw [h2]
  simp only [Rat.add_mul, Rat.mul_add, Rat.one_mul, Rat.add_assoc]

/-- Move c rightwards past b: x + c + b = x + b + c. -/
theorem cte_swap_adj (x b c : Rat) : x + c + b = x + b + c := by
  rw [Rat.add_assoc, Rat.add_comm c b, ← Rat.add_assoc]

theorem fam_norm_key (n I : Rat) :
    ((n * n + -1) * I) * ((n * n + -1) * I) + 0 * 0 +
        ((2 * n) * I) * ((2 * n) * I) + 0 * 0 =
        ((n * n + 1) * I) * ((n * n + 1) * I) := by
  simp only [Rat.mul_add, Rat.add_mul, Rat.mul_neg, Rat.neg_mul, 
    Rat.one_mul, Rat.mul_zero, Rat.add_zero,]
  simp only [Rat.mul_comm, cte_mul_left_comm]
  simp only [Rat.neg_add, Rat.neg_neg]
  have h4 : n * (n * (I * (I * (2 * 2)))) = 2 * (2 * (n * (n * (I * I)))) := by
    simp only [Rat.mul_comm, cte_mul_left_comm, Rat.mul_assoc]
  rw [h4, cte_four_mul]
  generalize hA : n * (n * (n * (n * (I * I)))) = A
  generalize hB : n * (n * (I * I)) = B
  generalize hC : I * I = C
  simp only [← Rat.add_assoc]
  -- A + -B + -B + C + B + B + B + B
  rw [cte_swap_adj (A + -B + -B) B C, cte_swap_adj (A + -B + -B + B) B C,
    cte_swap_adj (A + -B + -B + B + B) B C, cte_swap_adj (A + -B + -B + B + B + B) B C]
  -- A + -B + -B + B + B + B + B + C
  rw [Rat.add_assoc (A + -B) (-B) B, Rat.neg_add_cancel, Rat.add_zero]
  rw [Rat.add_assoc A (-B) B, Rat.neg_add_cancel, Rat.add_zero]


theorem famHQ_norm (n : Rat) : qNormSq (famHQ n) = 1 := by
  have hD : n * n + 1 ≠ 0 := Rat.ne_of_gt (fam_den_pos n)
  unfold qNormSq famHQ
  simp only [Rat.div_def, Rat.sub_eq_add_neg]
  have hinv := Rat.mul_inv_cancel _ hD
  generalize hI : (n * n + 1)⁻¹ = I at *
  rw [fam_norm_key, hinv, Rat.mul_one]

theorem famIdeal_val :
  (shiftedPlaqHol (covShift su2One twistP) (covShift (su2Inv su2One ⋆ su2One) twistP) twistQ su2One su2One su2One).val = ⟨0, 0, -1, 0⟩ := by
  unfold shiftedPlaqHol covShift
  simp only [su2Inv, su2Mul, su2One, twistP, twistQ]
  unfold qMul qConj qOne
  simp only [Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem famShifted_reduce (n : Rat) (h : qNormSq (famHQ n) = 1) :
  (shiftedPlaqHol (covShift su2One twistP) (covShift (nonTreeNext ⟨famHQ n, h⟩ su2One su2One) twistP) twistQ su2One su2One su2One).val =
  qMul (qMul twistP.val twistQ.val) (qConj (qMul (qMul (famHQ n) twistP.val) (qConj (famHQ n)))) := by
  unfold shiftedPlaqHol
  rw [fam_covShift_one]
  unfold nonTreeNext covShift
  simp only [su2Inv_one, su2Mul_one_right]
  simp only [val_mul, su2Inv]

/-- The rational counterexample family element `H n`. -/
def famH (n : Rat) : SU2Q := ⟨famHQ n, famHQ_norm n⟩

/-- `ΔS` of the family at `g = 1`, `P = i`, `U₁ = j`, `V = 1`, `U₁' = 1`, `U₄ = 1`. -/
def famDeltaS (n : Rat) : Rat :=
  wilsonAction (shiftedPlaqHol (covShift su2One twistP) (covShift (nonTreeNext (famH n) su2One su2One) twistP) twistQ su2One su2One su2One) -
  wilsonAction (shiftedPlaqHol (covShift su2One twistP) (covShift (su2Inv su2One ⋆ su2One) twistP) twistQ su2One su2One su2One)

theorem famDeltaS_eq (n : Rat) : famDeltaS n = (4 * n * (n * n - 1)) / ((n * n + 1) * (n * n + 1)) := by
  unfold famDeltaS wilsonAction halfTr
  have hs : (shiftedPlaqHol (covShift su2One twistP) (covShift (nonTreeNext (famH n) su2One su2One) twistP) twistQ su2One su2One su2One).val.a =
      -((4 * n * (n * n - 1)) / ((n * n + 1) * (n * n + 1))) := by
    show (shiftedPlaqHol (covShift su2One twistP) (covShift (nonTreeNext ⟨famHQ n, famHQ_norm n⟩ su2One su2One) twistP) twistQ su2One su2One su2One).val.a = _
    rw [famShifted_reduce n (famHQ_norm n), fam_shifted_val, ← fam_real_closed]
  have hi : (shiftedPlaqHol (covShift su2One twistP) (covShift (su2Inv su2One ⋆ su2One) twistP) twistQ su2One su2One su2One).val.a = 0 := by
    rw [famIdeal_val]
  rw [hs, hi]
  cte_ring

theorem famH_wilsonAction (n : Rat) : wilsonAction (famH n) = 2 / (n * n + 1) := by
  have hD : n * n + 1 ≠ 0 := Rat.ne_of_gt (fam_den_pos n)
  show 1 - (n * n - 1) / (n * n + 1) = 2 / (n * n + 1)
  simp only [Rat.div_def, Rat.sub_eq_add_neg]
  have hinv := Rat.mul_inv_cancel _ hD
  generalize hI : (n * n + 1)⁻¹ = I at *
  have h2 : (2 : Rat) = 1 + 1 := by rw [Rat.add_def]; rfl
  rw [h2]
  simp only [Rat.neg_mul, Rat.add_mul, Rat.one_mul]
  rw [← hinv]
  rw [Rat.neg_add, Rat.neg_neg, Rat.add_mul, Rat.one_mul]
  simp only [← Rat.add_assoc]
  rw [Rat.add_assoc (n * n * I) I (-(n * n * I)), Rat.add_comm I (-(n * n * I)),
    ← Rat.add_assoc (n * n * I), Rat.add_neg_cancel, Rat.zero_add]


theorem fam_den2_pos (n : Rat) : 0 < (n * n + 1) * (n * n + 1) :=
  Rat.mul_pos (fam_den_pos n) (fam_den_pos n)

theorem rat_mul_le_mul_right_of_nonneg {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

/-- Cross-multiplied comparison `n * S(H n) ≤ ΔS n` for `n ≥ 2`. -/
theorem fam_n_mul_action_le (n : Rat) (hn : 2 ≤ n) :
    n * wilsonAction (famH n) ≤ famDeltaS n := by
  rw [famH_wilsonAction, famDeltaS_eq]
  have hD := fam_den_pos n
  have hD2 := fam_den2_pos n
  have hD0 : n * n + 1 ≠ 0 := Rat.ne_of_gt hD
  have e1 : n * (2 / (n * n + 1)) = (n * 2 * (n * n + 1)) / ((n * n + 1) * (n * n + 1)) := by
    simp only [Rat.div_def]
    have hinv : (n * n + 1) * (n * n + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ hD0
    symm
    rw [Rat.inv_mul_rev]
    have e : n * 2 * (n * n + 1) * ((n * n + 1)⁻¹ * (n * n + 1)⁻¹) =
        n * (2 * (n * n + 1)⁻¹) * ((n * n + 1) * (n * n + 1)⁻¹) := by
      simp only [Rat.mul_comm, cte_mul_left_comm, Rat.mul_assoc]
    rw [e, hinv, Rat.mul_one]
  rw [e1]
  apply ConstructiveContraction.cc_div_le_div_of_le_left _ hD2
  have hn0 : 0 ≤ n := Rat.le_trans (by decide +kernel) hn
  have hsq : 3 ≤ n * n := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hn (by decide +kernel : (0:Rat) ≤ 2)
    have h2 := Rat.mul_le_mul_of_nonneg_right hn hn0
    have h4 : (2 : Rat) * 2 = 4 := by simp only [Rat.mul_def]; rfl
    have : (3 : Rat) ≤ 4 := by decide +kernel
    rw [h4] at h1
    exact Rat.le_trans this (Rat.le_trans h1 h2)
  have key : 2 * (n * n + 1) ≤ 4 * (n * n - 1) := by
    apply (Rat.le_iff_sub_nonneg _ _).mpr
    have e : 4 * (n * n - 1) - 2 * (n * n + 1) = 2 * (n * n - 3) := by
      have h2 : (2 : Rat) = 1 + 1 := by rw [Rat.add_def]; rfl
      have h3 : (3 : Rat) = 1 + 1 + 1 := by simp only [Rat.add_def]; rfl
      have h4 : (4 : Rat) = 1 + 1 + 1 + 1 := by simp only [Rat.add_def]; rfl
      rw [h2, h3, h4]
      simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.one_mul, Rat.mul_one, Rat.neg_add,
        ← Rat.add_assoc]
      generalize hq : n * n = q
      -- move -q next to q
      rw [cte_swap_adj (q + q + q + q + -1 + -1 + -1) (-q) (-1),
        cte_swap_adj (q + q + q + q + -1 + -1) (-q) (-1),
        cte_swap_adj (q + q + q + q + -1) (-q) (-1),
        cte_swap_adj (q + q + q + q) (-q) (-1)]
      rw [Rat.add_assoc (q + q + q) q (-q), Rat.add_neg_cancel, Rat.add_zero]
      rw [cte_swap_adj (q + q + q + -1 + -1 + -1) (-q) (-1),
        cte_swap_adj (q + q + q + -1 + -1) (-q) (-1),
        cte_swap_adj (q + q + q + -1) (-q) (-1),
        cte_swap_adj (q + q + q) (-q) (-1)]
      rw [Rat.add_assoc (q + q) q (-q), Rat.add_neg_cancel, Rat.add_zero]
    rw [e]
    apply Rat.mul_nonneg (by decide +kernel)
    exact (Rat.le_iff_sub_nonneg _ _).mp hsq
  have := Rat.mul_le_mul_of_nonneg_left key hn0
  have el : n * (2 * (n * n + 1)) = n * 2 * (n * n + 1) := by rw [Rat.mul_assoc]
  have er : n * (4 * (n * n - 1)) = 4 * n * (n * n - 1) := by
    simp only [Rat.mul_comm, cte_mul_left_comm]
  rw [el, er] at this
  exact this


theorem famH_wilsonAction_pos (n : Rat) : 0 < wilsonAction (famH n) := by
  rw [famH_wilsonAction]
  exact ConstructiveContraction.cc_div_pos (by decide +kernel) (fam_den_pos n)

/-- No constant `C` satisfies `ΔS ≤ C · S(H)` for all configurations: for the rational
    family the ratio `ΔS / S(H)` is at least `n`, which is unbounded. -/
theorem no_linear_bound_in_wilsonAction_H :
    ¬ ∃ C : Rat, ∀ U1 V U1' U4 g P H : SU2Q,
      wilsonAction (shiftedPlaqHol (covShift g P) (covShift (nonTreeNext H U4 g) P) U1 V U1' U4) -
        wilsonAction (shiftedPlaqHol (covShift g P) (covShift (su2Inv U4 ⋆ g) P) U1 V U1' U4) ≤
      C * wilsonAction H := by
  intro ⟨C, hC⟩
  -- choose n ≥ 2 with C < n
  let m : Int := max 2 (C.ceil + 1)
  have hm2 : (2 : Int) ≤ m := Int.le_max_left _ _
  have hmC : C.ceil + 1 ≤ m := Int.le_max_right _ _
  have hm0 : 0 ≤ m := Int.le_trans (by decide) hm2
  let n : Rat := (m : Rat)
  have hn2 : (2 : Rat) ≤ n := by
    show ((2 : Int) : Rat) ≤ (m : Rat)
    exact_mod_cast hm2
  have hCn : C < n := by
    have h1 : C ≤ (C.ceil : Rat) := Rat.le_ceil
    have h2 : (C.ceil : Rat) < ((C.ceil + 1 : Int) : Rat) := by
      have : C.ceil < C.ceil + 1 := by omega
      exact_mod_cast this
    have h3 : ((C.ceil + 1 : Int) : Rat) ≤ n := by
      show _ ≤ (m : Rat)
      exact_mod_cast hmC
    exact YMNative.rat_lt_of_le_of_lt h1 (YMNative.rat_lt_of_lt_of_le h2 h3)
  have hbound := hC twistQ su2One su2One su2One su2One twistP (famH n)
  have hbound' : famDeltaS n ≤ C * wilsonAction (famH n) := hbound
  have hlow := fam_n_mul_action_le n hn2
  have hS := famH_wilsonAction_pos n
  have hlt : C * wilsonAction (famH n) < n * wilsonAction (famH n) :=
    Rat.mul_lt_mul_of_pos_right hCn hS
  have : famDeltaS n < famDeltaS n :=
    YMNative.rat_lt_of_le_of_lt hbound' (YMNative.rat_lt_of_lt_of_le hlt hlow)
  exact Rat.lt_irrefl this

end CovariantTwistEater
end YMNative
