/-
  YMNative/BlockPushforwardInvariance.lean
  Structural lemmas for the 4D SU(2) block-renormalisation route:

  1. Finite-state pushforward invariance of the partition functions and of the twisted ratio
     Z(-)/Z(+) under a normalised blocking kernel (exact `F_{k+1} = F_k`), with the k-fold corollary.
  2. The exact 4D T^4 covariant seam support count `4 L^3 - L^2 + L + 1`, its plane-by-plane
     decomposition, and its strict comparison with the constant-seam count `6 L^3 - L^2` and the
     full-volume spread count `3 L^4 + 2 L^3`.
  3. The finite-ensemble Jensen lower bound for `exp (-β ΔS)` and its composition with a pointwise
     upper bound on the action shift `ΔS`.

  Lean 4 (v4.37.0-rc1) with Mathlib (v4.37.0-rc1) for `Real.exp` and finite Jensen.
  No placeholders, no custom axioms, no compiler-trusting evaluation, no automated decision tactics.
-/

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

namespace YMNative
namespace BlockPushforwardInvariance

open Finset

/-! ### 1. Finite-state pushforward invariance -/

section Pushforward

variable {Ωf Ωc : Type*} [Fintype Ωf]

/-- Coarse weight obtained by pushing a fine weight `W` forward through the blocking kernel `K`. -/
def pushWeight (K : Ωf → Ωc → ℝ) (W : Ωf → ℝ) (V : Ωc) : ℝ :=
  ∑ U, K U V * W U

/-- A normalised blocking kernel preserves the total weight exactly. -/
theorem sum_pushWeight [Fintype Ωc] (K : Ωf → Ωc → ℝ) (hK : ∀ U, ∑ V, K U V = 1) (W : Ωf → ℝ) :
    ∑ V, pushWeight K W V = ∑ U, W U := by
  unfold pushWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun U _ => ?_)
  rw [← Finset.sum_mul, hK U, one_mul]

/-- Exact preservation of the untwisted partition function `Z(+)`. -/
theorem pushforward_Zplus [Fintype Ωc] (K : Ωf → Ωc → ℝ) (hK : ∀ U, ∑ V, K U V = 1) (Wp : Ωf → ℝ) :
    ∑ V, pushWeight K Wp V = ∑ U, Wp U :=
  sum_pushWeight K hK Wp

/-- Exact preservation of the twisted partition function `Z(-)`. -/
theorem pushforward_Zminus [Fintype Ωc] (K : Ωf → Ωc → ℝ) (hK : ∀ U, ∑ V, K U V = 1) (Wm : Ωf → ℝ) :
    ∑ V, pushWeight K Wm V = ∑ U, Wm U :=
  sum_pushWeight K hK Wm

/-- Exact invariance of the twisted ratio `Z(-)/Z(+)` under one blocking step: `F_{k+1} = F_k`. -/
theorem pushforward_ratio_invariant [Fintype Ωc] (K : Ωf → Ωc → ℝ) (hK : ∀ U, ∑ V, K U V = 1)
    (Wp Wm : Ωf → ℝ) :
    (∑ V, pushWeight K Wm V) / (∑ V, pushWeight K Wp V) = (∑ U, Wm U) / (∑ U, Wp U) := by
  rw [pushforward_Zminus K hK Wm, pushforward_Zplus K hK Wp]

/-- Equivariance of the kernel transports the twisted fine weight to the twisted coarse weight:
    if `W-` is the `τ`-twist of `W+` in the sense `Wm U = Wp (τf U)` (with `τf` an involution), then the
    pushed weights satisfy `W'- V = W'+ (τc V)`.  This is the only place where equivariance is used;
    the partition-function identities above hold for every normalised kernel. -/
theorem pushWeight_twist_equivariant (K : Ωf → Ωc → ℝ) (τf : Ωf ≃ Ωf) (τc : Ωc ≃ Ωc)
    (hEq : ∀ U V, K (τf U) (τc V) = K U V) (Wp Wm : Ωf → ℝ)
    (hWm : ∀ U, Wm U = Wp (τf U)) (V : Ωc) :
    pushWeight K Wm V = pushWeight K Wp (τc V) := by
  unfold pushWeight
  calc ∑ U, K U V * Wm U
      = ∑ U, K (τf U) (τc V) * Wp (τf U) := by
        refine Finset.sum_congr rfl (fun U _ => ?_)
        rw [hEq U V, hWm U]
    _ = ∑ U, K U (τc V) * Wp U := Equiv.sum_comp τf (fun U => K U (τc V) * Wp U)

end Pushforward

/-! #### Multi-step (`k`-fold) blocking -/

/-- A blocking tower: a sequence of finite state spaces with normalised blocking kernels between
    consecutive levels. -/
structure BlockingTower where
  Ω : ℕ → Type
  K : ∀ k, Ω k → Ω (k + 1) → ℝ
  /-- Normalisation `∑_V K U V = 1`, stated for explicitly supplied `Fintype` instances. -/
  norm : ∀ k, ∀ [Fintype (Ω k)] [Fintype (Ω (k + 1))], ∀ U, ∑ V, K k U V = 1

namespace BlockingTower

/-- Iterate the pushforward of a level-`0` weight up to level `k`. -/
def iterateWeight (T : BlockingTower) [∀ k, Fintype (T.Ω k)] (W : T.Ω 0 → ℝ) : ∀ k, T.Ω k → ℝ
  | 0 => W
  | k + 1 => pushWeight (T.K k) (iterateWeight T W k)

/-- The total weight is preserved at every level of the tower. -/
theorem sum_iterateWeight (T : BlockingTower) [∀ k, Fintype (T.Ω k)] (W : T.Ω 0 → ℝ) :
    ∀ k, (∑ V, iterateWeight T W k V) = ∑ U, W U
  | 0 => rfl
  | k + 1 => by
    show ∑ V, pushWeight (T.K k) (iterateWeight T W k) V = _
    rw [sum_pushWeight (T.K k) (T.norm k)]
    exact sum_iterateWeight T W k

/-- `k`-fold corollary: after any number `k` of blocking steps the twisted ratio `Z(-)/Z(+)`
    equals its level-`0` value. -/
theorem iterate_ratio_invariant (T : BlockingTower) [∀ k, Fintype (T.Ω k)] (Wp Wm : T.Ω 0 → ℝ)
    (k : ℕ) :
    (∑ V, iterateWeight T Wm k V) / (∑ V, iterateWeight T Wp k V) =
      (∑ U, Wm U) / (∑ U, Wp U) := by
  rw [sum_iterateWeight T Wm k, sum_iterateWeight T Wp k]

end BlockingTower

/-! ### 2. Exact 4D `T⁴` covariant seam support count -/

section Seam

/-- Covariant seam support in plane `(0,1)` (the twisted seam plane). -/
def seam01 (L : ℤ) : ℤ := 2 * L ^ 3 - L ^ 2 - L + 1
/-- Covariant seam support in plane `(0,2)` (also plane `(1,2)`). -/
def seam02 (L : ℤ) : ℤ := L ^ 3 - L ^ 2 + L
/-- Covariant seam support in plane `(0,3)` (also plane `(1,3)`). -/
def seam03 (L : ℤ) : ℤ := L ^ 2
/-- Covariant seam support in plane `(2,3)`: none. -/
def seam23 (_L : ℤ) : ℤ := 0

/-- The covariant seam support count `4 L^3 - L^2 + L + 1`. -/
def covSeamCount (L : ℤ) : ℤ := 4 * L ^ 3 - L ^ 2 + L + 1
/-- The constant-seam support count `6 L^3 - L^2`. -/
def constSeamCount (L : ℤ) : ℤ := 6 * L ^ 3 - L ^ 2
/-- The full-volume spread support count `3 L^4 + 2 L^3`. -/
def spreadCount (L : ℤ) : ℤ := 3 * L ^ 4 + 2 * L ^ 3

/-- Plane-by-plane decomposition: planes `(0,1)`, `(0,2)`, `(0,3)`, `(1,2)`, `(1,3)`, `(2,3)`. -/
theorem covSeamCount_eq_decomposition (L : ℤ) :
    covSeamCount L = seam01 L + seam02 L + seam03 L + seam02 L + seam03 L + seam23 L := by
  unfold covSeamCount seam01 seam02 seam03 seam23
  ring

/-- The covariant seam count is strictly below the constant-seam count for `L ≥ 2`. -/
theorem covSeamCount_lt_constSeamCount (L : ℤ) (hL : 2 ≤ L) : covSeamCount L < constSeamCount L := by
  unfold covSeamCount constSeamCount
  have h1 : 0 < L := by linarith
  have h2 : 0 < L ^ 2 := pow_pos h1 2
  have h3 : L ^ 2 * 2 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL (le_of_lt h2)
  have h4 : L ^ 3 = L ^ 2 * L := by ring
  nlinarith

/-- The covariant seam count is strictly below the full-volume spread count for `L ≥ 2`. -/
theorem covSeamCount_lt_spreadCount (L : ℤ) (hL : 2 ≤ L) : covSeamCount L < spreadCount L := by
  unfold covSeamCount spreadCount
  have h1 : 0 < L := by linarith
  have h2 : 0 < L ^ 3 := pow_pos h1 3
  have h3 : L ^ 3 * 2 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL (le_of_lt h2)
  have h4 : L ^ 4 = L ^ 3 * L := by ring
  have h5 : 0 < L ^ 2 := pow_pos h1 2
  nlinarith

theorem covSeamCount_two : covSeamCount 2 = 31 := by norm_num [covSeamCount]
theorem covSeamCount_three : covSeamCount 3 = 103 := by norm_num [covSeamCount]
theorem covSeamCount_four : covSeamCount 4 = 245 := by norm_num [covSeamCount]
theorem covSeamCount_five : covSeamCount 5 = 481 := by norm_num [covSeamCount]

/-- The plane decomposition reproduces the measured per-plane counts at `L = 4`:
    `(0,1) : 109`, `(0,2) = (1,2) : 52`, `(0,3) = (1,3) : 16`, `(2,3) : 0`. -/
theorem seam_planes_four : seam01 4 = 109 ∧ seam02 4 = 52 ∧ seam03 4 = 16 ∧ seam23 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [seam01, seam02, seam03, seam23]

end Seam

/-! ### 3. Jensen lower bound on finite ensembles -/

section Jensen

variable {ι : Type*} [Fintype ι]

/-- Finite-ensemble Jensen inequality for the convex function `exp`:
    the weighted average of `exp (-β ΔS)` is at least `exp` of `-β` times the weighted average of `ΔS`. -/
theorem jensen_exp_lower (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (β : ℝ) (ΔS : ι → ℝ) :
    Real.exp (-β * ((∑ i, w i * ΔS i) / (∑ i, w i))) ≤
      (∑ i, w i * Real.exp (-β * ΔS i)) / (∑ i, w i) := by
  set W := ∑ i, w i with hWdef
  have hnorm : ∑ i, w i / W = 1 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← hWdef]
    exact mul_inv_cancel₀ (ne_of_gt hW)
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i / W :=
    fun i _ => div_nonneg (hw i) (le_of_lt hW)
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun i => w i / W)
    (p := fun i => -β * ΔS i) hnn hnorm (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have harg : ∑ i, w i / W * (-β * ΔS i) = -β * ((∑ i, w i * ΔS i) / W) := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hrhs : ∑ i, w i / W * Real.exp (-β * ΔS i) =
      (∑ i, w i * Real.exp (-β * ΔS i)) / W := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [harg, hrhs] at hJ
  exact hJ

/-- Composition with a pointwise upper bound `ΔS i ≤ B i`: for `β ≥ 0`,
    the ensemble average of `exp (-β ΔS)` is bounded below by `exp` of `-β` times the weighted average
    of the upper bound `B`. -/
theorem jensen_exp_lower_of_pointwise_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (β : ℝ) (hβ : 0 ≤ β) (ΔS B : ι → ℝ) (hB : ∀ i, ΔS i ≤ B i) :
    Real.exp (-β * ((∑ i, w i * B i) / (∑ i, w i))) ≤
      (∑ i, w i * Real.exp (-β * ΔS i)) / (∑ i, w i) := by
  refine le_trans ?_ (jensen_exp_lower w hw hW β ΔS)
  apply Real.exp_le_exp.mpr
  have hsum : ∑ i, w i * ΔS i ≤ ∑ i, w i * B i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hB i) (hw i))
  have havg : (∑ i, w i * ΔS i) / (∑ i, w i) ≤ (∑ i, w i * B i) / (∑ i, w i) :=
    div_le_div_of_nonneg_right hsum (le_of_lt hW)
  have := mul_le_mul_of_nonpos_left havg (neg_nonpos.mpr hβ)
  linarith

/-- Lower bound on the twisted ratio `Z(-)/Z(+)`: if the twisted Boltzmann weight is the untwisted one
    times `exp (-β ΔS)`, the ratio is the ensemble average of `exp (-β ΔS)`, hence is bounded below by
    `exp (-β ⟨B⟩)` whenever `ΔS ≤ B` pointwise and `β ≥ 0`. -/
theorem ratio_lower_bound_of_pointwise_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (β : ℝ) (hβ : 0 ≤ β) (ΔS B : ι → ℝ) (hB : ∀ i, ΔS i ≤ B i)
    (Zp Zm : ℝ) (hZp : Zp = ∑ i, w i) (hZm : Zm = ∑ i, w i * Real.exp (-β * ΔS i)) :
    Real.exp (-β * ((∑ i, w i * B i) / (∑ i, w i))) ≤ Zm / Zp := by
  rw [hZp, hZm]
  exact jensen_exp_lower_of_pointwise_le w hw hW β hβ ΔS B hB

end Jensen

end BlockPushforwardInvariance
end YMNative
