import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMNative.TwistEaterLowerBound
import YMNative.U1TwistLowerBound

/-!
# General SU(N) Clock-and-Shift Twist-Eater, Center ℤ_N, and U(1) Contrast (All N ≥ 2)

This module generalizes the SU(2) twist-eater, centralizer theorem, and U(1)
nontriviality contrast to **all compact simple gauge groups `SU(N)` (`N ≥ 2`)**
and **all 4D torus sizes `L ≥ 2`**:

1. **Primitive `N`-th root of unity**: `ζ_N = exp(2πi / N)`.
2. **Weyl–'t Hooft clock-and-shift matrices `P, Q ∈ SU(N)`**:
   - Unitary (`Pᴴ P = 1`, `Qᴴ Q = 1`),
   - Determinant 1 (`det P = 1`, `det Q = 1`),
   - Exact commutation relation `Q * P = ζ_N • (P * Q)` and `Q * P * Qᴴ * Pᴴ = ζ_N • 1`.
3. **Exact Centralizer Theorem**:
   `(A * P = P * A ∧ A * Q = Q * A) ↔ ∃ c : ℂ, A = c • 1`.
   For `A ∈ SU(N)` (`det A = 1`), `c^N = 1`, so the centralizer is precisely the
   scalar center `Z(SU(N)) ≅ ℤ_N`.
4. **Zero Twisted Wilson Action for `SU(N)`** on `(Fin L)^4` for all `N ≥ 2, L ≥ 2`:
   `totalTwistedActionSUN hN hL (twistEaterSUN hN L) = 0`.
5. **Strictly Positive Twisted Action Floor for `U(1)`** under the same `ℤ_N` center twist:
   for every `N ≥ 2`, `L ≥ 2`, and every `U : U1LinkConfig L`,
   `0 < L^4 (1 - cos(2π / (N L^2))) ≤ totalTwistedActionU1_ZN hN hL U`.
-/

namespace YMNative
namespace SUNClockShiftTwist

open Matrix Finset Complex Real
open TwistEaterLowerBound
open U1TwistLowerBound

/-! ### Part 1: Primitive N-th root of unity ζ_N -/

/-- Primitive `N`-th root of unity `ζ_N = exp(2πi / N)`. -/
noncomputable def zeta (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem zeta_norm (N : ℕ) : ‖zeta N‖ = 1 := by
  unfold zeta
  have h : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem zeta_pow_eq_exp (N k : ℕ) :
    (zeta N) ^ k = Complex.exp ((((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I) := by
  unfold zeta
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem zeta_pow_N {N : ℕ} (hN : 0 < N) : (zeta N) ^ N = 1 := by
  rw [zeta_pow_eq_exp]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1 : (2 * Real.pi * (N : ℝ) / (N : ℝ)) = 2 * Real.pi := by field_simp
  rw [h1]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem zeta_pow_mod {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (zeta N) ^ (k % N) = (zeta N) ^ k := by
  have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zeta_pow_N hN, one_pow, one_mul]

theorem zeta_pow_ne_one_of_lt {N : ℕ} (hN : 0 < N) {k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (zeta N) ^ k ≠ 1 := by
  rw [zeta_pow_eq_exp]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨m, hm⟩
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) = ((m : ℝ) * (2 * Real.pi) : ℂ) := by
    apply mul_right_cancel₀ hI
    calc
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I
        = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      _ = ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by push_cast; ring
  have hreal : 2 * Real.pi * (k : ℝ) / (N : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    exact_mod_cast h1
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hkdiv : (k : ℝ) / (N : ℝ) = (m : ℝ) := by
    have : (2 * Real.pi) * ((k : ℝ) / (N : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      rw [← mul_div_assoc]; linarith
    exact mul_left_cancel₀ hpi this
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt1 : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (Nat.cast_lt.mpr hkN)
  have hgt0 : 0 < (k : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hk0) hNpos
  rw [hkdiv] at hlt1 hgt0
  have hm_gt0 : (0 : ℤ) < m := by exact_mod_cast hgt0
  have hm_lt1 : m < (1 : ℤ) := by exact_mod_cast hlt1
  omega

theorem zeta_pow_inj {N : ℕ} (hN : 0 < N) {i j : Fin N}
    (h : (zeta N) ^ i.val = (zeta N) ^ j.val) : i = j := by
  by_contra hne
  have hval : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hdiff : (zeta N) ^ (j.val - i.val) = 1 := by
      have hne0 : (zeta N) ^ i.val ≠ 0 := by
        intro hz
        have := congr_arg (fun z : ℂ => ‖z‖) hz
        simp [zeta_norm] at this
      have hmul : (zeta N) ^ i.val * (zeta N) ^ (j.val - i.val) = (zeta N) ^ i.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, h]
      exact mul_left_cancel₀ hne0 hmul
    exact zeta_pow_ne_one_of_lt hN (by omega) (by omega) hdiff
  · have hdiff : (zeta N) ^ (i.val - j.val) = 1 := by
      have hne0 : (zeta N) ^ j.val ≠ 0 := by
        intro hz
        have := congr_arg (fun z : ℂ => ‖z‖) hz
        simp [zeta_norm] at this
      have hmul : (zeta N) ^ j.val * (zeta N) ^ (i.val - j.val) = (zeta N) ^ j.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← h]
      exact mul_left_cancel₀ hne0 hmul
    exact zeta_pow_ne_one_of_lt hN (by omega) (by omega) hdiff

theorem star_zeta_mul_zeta (N : ℕ) : star (zeta N) * zeta N = 1 := by
  have hsq : Complex.normSq (zeta N) = 1 := by
    rw [Complex.normSq_eq_norm_sq, zeta_norm]; norm_num
  rw [Complex.star_def, mul_comm, Complex.mul_conj, hsq]; simp

/-! ### Part 2: Clock and Shift Matrices and SU(N) Scaling -/

/-- Clock matrix `C_{ij} = δ_{ij} ζ_N^i`. -/
noncomputable def clockMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N => (zeta N) ^ i.val)

/-- Cyclic shift permutation on `Fin N`: `i ↦ (i + 1) mod N`. -/
def cycShift {N : ℕ} (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    ext; simp only []
    by_cases h : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt h]
      have : i.val + 1 + N - 1 = i.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have heq : i.val + 1 = N := by omega
      rw [heq, Nat.mod_self]
      have : 0 + N - 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; simp only []
    by_cases h : i.val = 0
    · rw [h]
      have h1 : 0 + N - 1 = N - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      have h2 : N - 1 + 1 = N := by omega
      rw [h2, Nat.mod_self]
    · have h1 : i.val + N - 1 = (i.val - 1) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < N)]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt i.isLt]

/-- Partial prefix product of adjacent transpositions `swap 0 1 * ... * swap (k-1) k`. -/
private def adjSwapProd {N : ℕ} : ∀ k : ℕ, k < N → Equiv.Perm (Fin N)
  | 0, _ => 1
  | k + 1, hk => adjSwapProd k (Nat.lt_of_succ_lt hk) * Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩

private theorem adjSwapProd_apply {N : ℕ} : ∀ (k : ℕ) (hk : k < N) (i : Fin N),
    (adjSwapProd k hk i).val =
      if i.val < k then i.val + 1
      else if i.val = k then 0
      else i.val
  | 0, _, i => by
    simp only [adjSwapProd, Equiv.Perm.coe_one, id_eq]
    by_cases h : i.val = 0 <;> simp [h]
  | k + 1, hk, i => by
    have hk' : k < N := Nat.lt_of_succ_lt hk
    have ih := adjSwapProd_apply k hk'
    simp only [adjSwapProd, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hi1 : i.val = k + 1
    · have hswap : Equiv.swap (⟨k, hk'⟩ : Fin N) ⟨k + 1, hk⟩ i = ⟨k, hk'⟩ := by
        have hieq : i = ⟨k + 1, hk⟩ := Fin.ext hi1
        rw [hieq]; exact Equiv.swap_apply_right _ _
      rw [hswap, ih]
      simp [hi1]
    · by_cases hi2 : i.val = k
      · have hswap : Equiv.swap (⟨k, hk'⟩ : Fin N) ⟨k + 1, hk⟩ i = ⟨k + 1, hk⟩ := by
          have hieq : i = ⟨k, hk'⟩ := Fin.ext hi2
          rw [hieq]; exact Equiv.swap_apply_left _ _
        rw [hswap, ih]
        simp [hi2]
      · have hne1 : i ≠ ⟨k, hk'⟩ := fun h => hi2 (congr_arg Fin.val h)
        have hne2 : i ≠ ⟨k + 1, hk⟩ := fun h => hi1 (congr_arg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih]
        by_cases hlt : i.val < k
        · have hlt' : i.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hgt : ¬ i.val < k + 1 := by omega
          simp [hlt, hi2, hgt, hi1]

private theorem adjSwapProd_sign {N : ℕ} : ∀ (k : ℕ) (hk : k < N),
    Equiv.Perm.sign (adjSwapProd k hk) = (-1 : ℤˣ) ^ k
  | 0, _ => by simp [adjSwapProd]
  | k + 1, hk => by
    have hk' : k < N := Nat.lt_of_succ_lt hk
    simp only [adjSwapProd, map_mul]
    rw [adjSwapProd_sign k hk']
    have hne : (⟨k, hk'⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := by
      intro h; have hval := congr_arg Fin.val h; dsimp at hval; omega
    rw [Equiv.Perm.sign_swap hne, pow_succ]

theorem cycShift_eq_adjSwapProd {N : ℕ} (hN : 0 < N) :
    cycShift hN = adjSwapProd (N - 1) (by omega) := by
  ext i
  rw [adjSwapProd_apply]
  simp only [cycShift, Equiv.coe_fn_mk]
  by_cases h : i.val < N - 1
  · have hlt : i.val + 1 < N := by omega
    simp [h, Nat.mod_eq_of_lt hlt]
  · have heq : i.val = N - 1 := by omega
    have hsum : i.val + 1 = N := by omega
    rw [hsum, Nat.mod_self]; simp [h, heq]

theorem sign_cycShift {N : ℕ} (hN : 0 < N) :
    (Equiv.Perm.sign (cycShift hN) : ℂ) = (-1 : ℂ) ^ (N - 1) := by
  rw [cycShift_eq_adjSwapProd hN, adjSwapProd_sign]
  push_cast
  rfl

/-- Shift matrix `S_{ij} = 1` if `j = cycShift i` else `0`. -/
def shiftMat {N : ℕ} (hN : 0 < N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if j = cycShift hN i then (1 : ℂ) else 0

theorem shiftMat_eq_submatrix {N : ℕ} (hN : 0 < N) :
    shiftMat hN = (1 : Matrix (Fin N) (Fin N) ℂ).submatrix (cycShift hN) id := by
  ext i j
  simp only [shiftMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]

/-- Determinant of the shift matrix: `det(shiftMat hN) = (-1)^(N - 1)`. -/
theorem det_shiftMat {N : ℕ} (hN : 0 < N) :
    Matrix.det (shiftMat hN) = (-1 : ℂ) ^ (N - 1) := by
  rw [shiftMat_eq_submatrix hN, Matrix.det_permute, Matrix.det_one, mul_one]
  exact sign_cycShift hN

/-- Unit phase factor `α_N` so that `det(α_N C) = det(α_N S) = 1`. -/
noncomputable def suNPhase (N : ℕ) : ℂ :=
  if Even N then Complex.exp (Real.pi * Complex.I / (N : ℂ)) else 1

theorem suNPhase_norm (N : ℕ) : ‖suNPhase N‖ = 1 := by
  unfold suNPhase
  split_ifs
  · have h : ((Real.pi : ℂ) * Complex.I / (N : ℂ)) = (((Real.pi / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  · simp

theorem suNPhase_pow_N {N : ℕ} (hN : 0 < N) :
    (suNPhase N) ^ N = (-1 : ℂ) ^ (N - 1) := by
  unfold suNPhase
  split_ifs with hev
  · rw [← Complex.exp_natCast_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have h1 : (N : ℂ) * ((Real.pi : ℂ) * Complex.I / (N : ℂ)) = Real.pi * Complex.I := by
      field_simp
    rw [h1, Complex.exp_pi_mul_I]
    rcases hev with ⟨k, hk⟩
    have hodd : Odd (N - 1) := ⟨k - 1, by omega⟩
    rw [Odd.neg_one_pow hodd]
  · rw [one_pow]
    have hoddN : Odd N := Nat.not_even_iff_odd.mp hev
    rcases hoddN with ⟨k, hk⟩
    have hev1 : Even (N - 1) := ⟨k, by omega⟩
    rw [Even.neg_one_pow hev1]

/-- SU(N) clock matrix `P = α_N C`. -/
noncomputable def P_SUN (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  suNPhase N • clockMat N

/-- SU(N) shift matrix `Q = α_N S`. -/
noncomputable def Q_SUN {N : ℕ} (hN : 0 < N) : Matrix (Fin N) (Fin N) ℂ :=
  suNPhase N • shiftMat hN

theorem clockMat_conjTranspose_mul (N : ℕ) :
    (clockMat N)ᴴ * clockMat N = 1 := by
  ext i j
  simp only [clockMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp only [↓reduceIte, star_pow]
      rw [← mul_pow, star_zeta_mul_zeta, one_pow]
    · simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem clockMat_mul_conjTranspose (N : ℕ) :
    clockMat N * (clockMat N)ᴴ = 1 := by
  ext i j
  simp only [clockMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp only [↓reduceIte, star_pow]
      have hz : zeta N * star (zeta N) = 1 := by
        rw [mul_comm]; exact star_zeta_mul_zeta N
      rw [← mul_pow, hz, one_pow]
    · simp [h, Ne.symm h]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem shiftMat_conjTranspose_mul {N : ℕ} (hN : 0 < N) :
    (shiftMat hN)ᴴ * shiftMat hN = 1 := by
  ext i j
  simp only [shiftMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((cycShift hN).symm i)]
  · simp [Equiv.apply_symm_apply, eq_comm]
  · intro k _ hk
    have hne : i ≠ cycShift hN k := by
      intro hi; apply hk; rw [hi, Equiv.symm_apply_apply]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem shiftMat_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    shiftMat hN * (shiftMat hN)ᴴ = 1 := by
  ext i j
  simp only [shiftMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (cycShift hN i)]
  · by_cases h : i = j
    · subst h; simp
    · have hne : cycShift hN i ≠ cycShift hN j := fun heq => h ((cycShift hN).injective heq)
      simp [h, hne]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem P_SUN_unitary (N : ℕ) : (P_SUN N)ᴴ * P_SUN N = 1 := by
  unfold P_SUN
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    clockMat_conjTranspose_mul]
  have hα : star (suNPhase N) * suNPhase N = 1 := by
    have hsq : Complex.normSq (suNPhase N) = 1 := by
      rw [Complex.normSq_eq_norm_sq, suNPhase_norm]; norm_num
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hsq]; simp
  rw [hα, one_smul]

theorem P_SUN_mul_conjTranspose (N : ℕ) : P_SUN N * (P_SUN N)ᴴ = 1 := by
  unfold P_SUN
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    clockMat_mul_conjTranspose]
  have hα : suNPhase N * star (suNPhase N) = 1 := by
    have hsq : Complex.normSq (suNPhase N) = 1 := by
      rw [Complex.normSq_eq_norm_sq, suNPhase_norm]; norm_num
    rw [Complex.star_def, Complex.mul_conj, hsq]; simp
  rw [hα, one_smul]

theorem Q_SUN_unitary {N : ℕ} (hN : 0 < N) : (Q_SUN hN)ᴴ * Q_SUN hN = 1 := by
  unfold Q_SUN
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    shiftMat_conjTranspose_mul]
  have hα : star (suNPhase N) * suNPhase N = 1 := by
    have hsq : Complex.normSq (suNPhase N) = 1 := by
      rw [Complex.normSq_eq_norm_sq, suNPhase_norm]; norm_num
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hsq]; simp
  rw [hα, one_smul]

theorem Q_SUN_mul_conjTranspose {N : ℕ} (hN : 0 < N) : Q_SUN hN * (Q_SUN hN)ᴴ = 1 := by
  unfold Q_SUN
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    shiftMat_mul_conjTranspose]
  have hα : suNPhase N * star (suNPhase N) = 1 := by
    have hsq : Complex.normSq (suNPhase N) = 1 := by
      rw [Complex.normSq_eq_norm_sq, suNPhase_norm]; norm_num
    rw [Complex.star_def, Complex.mul_conj, hsq]; simp
  rw [hα, one_smul]

/-- Determinant of the clock matrix: `det(clockMat N) = (-1)^(N - 1)`. -/
theorem det_clockMat {N : ℕ} (hN : 0 < N) :
    Matrix.det (clockMat N) = (-1 : ℂ) ^ (N - 1) := by
  unfold clockMat
  rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i : Fin N, i.val = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k)]
    exact Finset.sum_range_id N
  rw [hsum, zeta_pow_eq_exp]
  have hev : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (N - 1), ?_⟩
      calc N * (N - 1) = (k + k) * (N - 1) := by rw [hk]
        _ = 2 * (k * (N - 1)) := by ring
    · refine ⟨N * k, ?_⟩
      have hN1 : N - 1 = 2 * k := by omega
      rw [hN1]; ring
  have hcast : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) / 2 := by
    have hmul : 2 * (N * (N - 1) / 2) = N * (N - 1) := Nat.mul_div_cancel' hev
    have hmulR : (2 : ℝ) * ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have harg : 2 * Real.pi * ((N * (N - 1) / 2 : ℕ) : ℝ) / (N : ℝ) =
      ((N - 1 : ℕ) : ℝ) * Real.pi := by
    rw [hcast]; field_simp
  rw [harg]
  have hexp : Complex.exp ((((N - 1 : ℕ) : ℝ) * Real.pi : ℂ) * Complex.I) =
      (Complex.exp (Real.pi * Complex.I)) ^ (N - 1) := by
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have h1 : (((((N - 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ)) * Complex.I =
      (((N - 1 : ℕ) : ℝ) * Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h1, hexp, Complex.exp_pi_mul_I]

/-- `P_SUN N` has determinant `1` (so `P_SUN N ∈ SU(N)` for all `N ≥ 1`). -/
theorem det_P_SUN {N : ℕ} (hN : 0 < N) :
    Matrix.det (P_SUN N) = 1 := by
  unfold P_SUN
  rw [Matrix.det_smul, Fintype.card_fin, suNPhase_pow_N hN, det_clockMat hN, ← mul_pow]
  norm_num

/-- `Q_SUN hN` has determinant `1` (so `Q_SUN hN ∈ SU(N)` for all `N ≥ 1`). -/
theorem det_Q_SUN {N : ℕ} (hN : 0 < N) :
    Matrix.det (Q_SUN hN) = 1 := by
  unfold Q_SUN
  rw [Matrix.det_smul, Fintype.card_fin, suNPhase_pow_N hN, det_shiftMat hN, ← mul_pow]
  norm_num

/-- **Exact Weyl–'t Hooft Commutation Relation**: `S * C = ζ_N • (C * S)`. -/
theorem shiftMat_mul_clockMat {N : ℕ} (hN : 0 < N) :
    shiftMat hN * clockMat N = (zeta N) • (clockMat N * shiftMat hN) := by
  ext i j
  simp only [shiftMat, clockMat, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      by_cases hj : j = cycShift hN i
      · subst hj
        simp only [↓reduceIte, one_mul, mul_one, cycShift, Equiv.coe_fn_mk]
        rw [zeta_pow_mod hN, pow_succ']
      · simp [hj]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact SU(N) Commutation Relation**: `Q * P = ζ_N • (P * Q)`. -/
theorem Q_SUN_mul_P_SUN {N : ℕ} (hN : 0 < N) :
    Q_SUN hN * P_SUN N = (zeta N) • (P_SUN N * Q_SUN hN) := by
  unfold Q_SUN P_SUN
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    shiftMat_mul_clockMat hN]
  simp only [smul_smul]
  congr 1; ring

/-- **SU(N) Group Commutator**: `Q * P * Qᴴ * Pᴴ = ζ_N • 1`. -/
theorem suN_group_commutator {N : ℕ} (hN : 0 < N) :
    Q_SUN hN * P_SUN N * (Q_SUN hN)ᴴ * (P_SUN N)ᴴ = (zeta N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [Q_SUN_mul_P_SUN hN, Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  calc
    P_SUN N * Q_SUN hN * (Q_SUN hN)ᴴ * (P_SUN N)ᴴ
      = P_SUN N * (Q_SUN hN * (Q_SUN hN)ᴴ) * (P_SUN N)ᴴ := by simp only [Matrix.mul_assoc]
    _ = P_SUN N * 1 * (P_SUN N)ᴴ := by rw [Q_SUN_mul_conjTranspose hN]
    _ = P_SUN N * (P_SUN N)ᴴ := by rw [mul_one]
    _ = 1 := P_SUN_mul_conjTranspose N

/-! ### Part 3: Exact Centralizer Theorem for All N ≥ 2 -/

/-- **General SU(N) Twist-Eater Centralizer Theorem**:
    A matrix `A : Matrix (Fin N) (Fin N) ℂ` commutes with both `P_SUN N` and `Q_SUN N`
    if and only if `A` is a scalar multiple of the identity `c • 1`. -/
theorem suN_twistEater_centralizer_iff {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A * P_SUN N = P_SUN N * A ∧ A * Q_SUN hN = Q_SUN hN * A) ↔
    ∃ c : ℂ, A = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  constructor
  · rintro ⟨hP, hQ⟩
    have hα0 : suNPhase N ≠ 0 := by
      intro h0
      have := congr_arg (fun z : ℂ => ‖z‖) h0
      simp [suNPhase_norm] at this
    have hC : A * clockMat N = clockMat N * A := by
      unfold P_SUN at hP
      rw [Matrix.mul_smul, Matrix.smul_mul] at hP
      exact smul_right_injective _ hα0 hP
    have hdiag : ∀ i j : Fin N, i ≠ j → A i j = 0 := by
      intro i j hij
      have he := congr_fun (congr_fun hC i) j
      simp only [clockMat, Matrix.mul_apply, Matrix.diagonal_apply] at he
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at he
      · simp only [↓reduceIte] at he
        have hdiff : ((zeta N) ^ j.val - (zeta N) ^ i.val) * A i j = 0 := by
          linear_combination he
        have hne : (zeta N) ^ j.val - (zeta N) ^ i.val ≠ 0 :=
          sub_ne_zero.mpr (fun heq => hij (zeta_pow_inj hN heq.symm))
        exact (mul_eq_zero.mp hdiff).resolve_left hne
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hS : A * shiftMat hN = shiftMat hN * A := by
      unfold Q_SUN at hQ
      rw [Matrix.mul_smul, Matrix.smul_mul] at hQ
      exact smul_right_injective _ hα0 hQ
    have hstep : ∀ i : Fin N, A i i = A (cycShift hN i) (cycShift hN i) := by
      intro i
      have he := congr_fun (congr_fun hS i) (cycShift hN i)
      simp only [shiftMat, Matrix.mul_apply, Matrix.of_apply] at he
      rw [Finset.sum_eq_single i, Finset.sum_eq_single (cycShift hN i)] at he
      · simpa using he
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hne : cycShift hN i ≠ cycShift hN k := fun h => hk ((cycShift hN).injective h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hall : ∀ k : ℕ, (hk : k < N) → A ⟨k, hk⟩ ⟨k, hk⟩ = A ⟨0, hN⟩ ⟨0, hN⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev := hstep ⟨k, by omega⟩
        have hcyc : cycShift hN ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          ext; simp [cycShift, Nat.mod_eq_of_lt hk]
        rw [hcyc] at hprev
        rw [← hprev, ih (by omega)]
    refine ⟨A ⟨0, hN⟩ ⟨0, hN⟩, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp [hall i.val i.isLt]
    · simp [h, hdiag i j h]
  · rintro ⟨c, rfl⟩
    simp

/-- **Exact Center `Z(SU(N)) ≅ ℤ_N`**: Any matrix `A ∈ SU(N)` (`det A = 1`)
    commuting with the twist-eater `(P_SUN N, Q_SUN N)` is `c • 1` with `c^N = 1`. -/
theorem suN_twistEater_centralizer_in_SUN {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) (hdet : Matrix.det A = 1)
    (hP : A * P_SUN N = P_SUN N * A) (hQ : A * Q_SUN hN = Q_SUN hN * A) :
    ∃ c : ℂ, c ^ N = 1 ∧ A = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rcases (suN_twistEater_centralizer_iff hN A).mp ⟨hP, hQ⟩ with ⟨c, rfl⟩
  refine ⟨c, ?_, rfl⟩
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  exact hdet

/-! ### Part 4: Zero Twisted Wilson Action for SU(N) on (Fin L)^4 (All N ≥ 2, L ≥ 2) -/

/-- An `SU(N)` link configuration on the 4D torus `(Fin L)^4`. -/
abbrev SUNLinkConfig (N L : ℕ) := Site L → Dir → Matrix (Fin N) (Fin N) ℂ

/-- Plaquette holonomy `U_{μν}(x) = U_μ(x) U_ν(x+μ̂) U_μ(x+ν̂)ᴴ U_ν(x)ᴴ`. -/
noncomputable def plaqHolonomySUN {N L : ℕ} (hL : 0 < L) (U : SUNLinkConfig N L)
    (x : Site L) (μ ν : Dir) : Matrix (Fin N) (Fin N) ℂ :=
  U x μ * U (shiftSite hL x μ) ν * (U (shiftSite hL x ν) μ)ᴴ * (U x ν)ᴴ

/-- Local `ℤ_N`-twisted `SU(N)` Wilson plaquette action:
    `1 - (1 / N) Re(Tr(z_p⁻¹ • U_p))` where `z_p = ζ_N` on the twisted plaquettes
    and `1` elsewhere. -/
noncomputable def twistedPlaqActionSUN {N L : ℕ} (hL : 0 < L) (U : SUNLinkConfig N L)
    (x : Site L) (μ ν : Dir) : ℝ :=
  let zInv : ℂ := if isTwistedPlaq x μ ν then star (zeta N) else 1
  1 - (1 / (N : ℝ)) * (zInv * Matrix.trace (plaqHolonomySUN hL U x μ ν)).re

/-- Total `ℤ_N`-twisted `SU(N)` Wilson action on `(Fin L)^4`. -/
noncomputable def totalTwistedActionSUN {N L : ℕ} (hL : 0 < L) (U : SUNLinkConfig N L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then twistedPlaqActionSUN hL U x μ ν else 0

/-- The `SU(N)` twist-eater configuration on `(Fin L)^4`:
    `U(x, 0) = Q_SUN N` if `x.1 = 0` else `1`,
    `U(x, 1) = P_SUN N` if `x.2.1 = 0` else `1`,
    `U(x, 2) = U(x, 3) = 1`. -/
noncomputable def twistEaterSUN {N : ℕ} (hN : 0 < N) (L : ℕ) : SUNLinkConfig N L :=
  fun x μ =>
    if μ.val = 0 ∧ x.1.val = 0 then Q_SUN hN
    else if μ.val = 1 ∧ x.2.1.val = 0 then P_SUN N
    else 1

theorem twistEaterSUN_plaq_zero {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (x : Site L) (μ ν : Dir) (hμν : μ.val < ν.val) :
    twistedPlaqActionSUN hL (twistEaterSUN hN L) x μ ν = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have htr1 : Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ) = (N : ℂ) := by
    simp [Matrix.trace_one]
  unfold twistedPlaqActionSUN plaqHolonomySUN
  rcases μ with ⟨m, hm⟩
  rcases ν with ⟨n, hn⟩
  have hmn : m < n := hμν
  have hcases : (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = 2) ∨ (m = 0 ∧ n = 3) ∨
      (m = 1 ∧ n = 2) ∨ (m = 1 ∧ n = 3) ∨ (m = 2 ∧ n = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hx0 : x.1.val = 0 <;> by_cases hx1 : x.2.1.val = 0
    · simp only [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, hx1, ↓reduceIte,
        one_ne_zero, false_and, and_self, beq_self_eq_true, Bool.and_self]
      rw [suN_group_commutator hN, Matrix.trace_smul, htr1, smul_eq_mul]
      have hmul : star (zeta N) * (zeta N * (N : ℂ)) = (N : ℂ) := by
        rw [← mul_assoc, star_zeta_mul_zeta, one_mul]
      rw [hmul, Complex.natCast_re]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, hx1, Q_SUN_mul_conjTranspose hN, htr1]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, hx1, P_SUN_mul_conjTranspose N, htr1]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, hx1, htr1]
      field_simp; ring
  · by_cases hx0 : x.1.val = 0
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, Q_SUN_mul_conjTranspose hN, htr1]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, htr1]
      field_simp; ring
  · by_cases hx0 : x.1.val = 0
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, Q_SUN_mul_conjTranspose hN, htr1]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx0, htr1]
      field_simp; ring
  · by_cases hx1 : x.2.1.val = 0
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx1, P_SUN_mul_conjTranspose N, htr1]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx1, htr1]
      field_simp; ring
  · by_cases hx1 : x.2.1.val = 0
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx1, P_SUN_mul_conjTranspose N, htr1]
      field_simp; ring
    · simp [twistEaterSUN, shiftSite, isTwistedPlaq, hx1, htr1]
      field_simp; ring
  · simp [twistEaterSUN, shiftSite, isTwistedPlaq, htr1]
    field_simp; ring

/-- **Zero Twisted Wilson Action for SU(N)** on `(Fin L)^4` for ALL `N ≥ 1` and `L ≥ 1`. -/
theorem totalTwistedActionSUN_twistEater_eq_zero {N L : ℕ} (hN : 0 < N) (hL : 0 < L) :
    totalTwistedActionSUN hL (twistEaterSUN hN L) = 0 := by
  unfold totalTwistedActionSUN
  refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun μ _ => Finset.sum_eq_zero (fun ν _ => ?_)))
  split_ifs with h
  · exact twistEaterSUN_plaq_zero hN hL x μ ν h
  · rfl

/-! ### Part 5: General U(1) Lower Bound under ℤ_N Center Twist (All N ≥ 2, L ≥ 2) -/

/-- Local `ℤ_N`-twisted `U(1)` Wilson plaquette action:
    `1 - Re(z_p⁻¹ U_p)` where `z_p = ζ_N` on twisted plaquettes and `1` elsewhere. -/
noncomputable def twistedPlaqActionU1_ZN {N L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x : Site L) (μ ν : Dir) : ℝ :=
  let zInv : ℂ := if isTwistedPlaq x μ ν then star (zeta N) else 1
  1 - (zInv * (plaqHolonomyU1 hL U x μ ν).val).re

/-- Total `ℤ_N`-twisted `U(1)` Wilson action on `(Fin L)^4`. -/
noncomputable def totalTwistedActionU1_ZN {N L : ℕ} (hL : 0 < L) (U : U1LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then twistedPlaqActionU1_ZN (N := N) hL U x μ ν else 0

theorem twistedPlaqActionU1_ZN_nonneg {N L : ℕ} (hL : 0 < L) (U : U1LinkConfig L)
    (x : Site L) (μ ν : Dir) :
    0 ≤ twistedPlaqActionU1_ZN (N := N) hL U x μ ν := by
  unfold twistedPlaqActionU1_ZN
  dsimp only
  have hnorm : ‖(if isTwistedPlaq x μ ν then star (zeta N) else (1 : ℂ)) *
      (plaqHolonomyU1 hL U x μ ν).val‖ = 1 := by
    rw [norm_mul, (plaqHolonomyU1 hL U x μ ν).norm_eq_one, mul_one]
    split_ifs
    · rw [norm_star, zeta_norm]
    · simp
  have hre : ((if isTwistedPlaq x μ ν then star (zeta N) else (1 : ℂ)) *
      (plaqHolonomyU1 hL U x μ ν).val).re ≤ 1 := by
    have := Complex.re_le_norm ((if isTwistedPlaq x μ ν then star (zeta N) else (1 : ℂ)) *
      (plaqHolonomyU1 hL U x μ ν).val)
    linarith
  linarith

/-- On every 2D (0,1)-torus slice, the sum of `ℤ_N`-twisted `U(1)` plaquette actions
    is at least `L^2 * (1 - cos(2π / (N * L^2)))`. -/
theorem u1_plane_twisted_action_ZN_lower_bound {N L : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ L)
    (U : U1LinkConfig L) (c d : Fin L) :
    ((L : ℝ) ^ 2) * (1 - Real.cos (2 * Real.pi / ((N : ℝ) * (L : ℝ) ^ 2))) ≤
      ∑ p : Fin L × Fin L,
        twistedPlaqActionU1_ZN (N := N) (by omega : 0 < L) U (p.1, p.2, c, d) 0 1 := by
  have hLpos : 0 < L := by omega
  have hNpos : 0 < N := by omega
  have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let w : Fin L × Fin L → ℂ := fun p =>
    (if isTwistedPlaq (p.1, p.2, c, d) 0 1 then star (zeta N) else 1) *
      (plaqHolonomyU1 hLpos U (p.1, p.2, c, d) 0 1).val
  have hw_norm : ∀ p, ‖w p‖ = 1 := by
    intro p
    dsimp only [w]
    rw [norm_mul, (plaqHolonomyU1 hLpos U (p.1, p.2, c, d) 0 1).norm_eq_one, mul_one]
    split_ifs
    · rw [norm_star, zeta_norm]
    · simp
  have hw_ne : ∀ p, w p ≠ 0 := by
    intro p h0
    have := hw_norm p
    simp [h0] at this
  have hw_re : ∀ p, (w p).re = Real.cos (Complex.arg (w p)) := by
    intro p
    have h := Complex.cos_arg (hw_ne p)
    rw [hw_norm p, div_one] at h
    exact h.symm
  have hprod_U : ∏ p : Fin L × Fin L, (plaqHolonomyU1 hLpos U (p.1, p.2, c, d) 0 1).val = 1 :=
    prod_plaqHolonomyU1_plane_eq_one hLpos U c d
  have hprod_z : ∏ p : Fin L × Fin L,
      (if isTwistedPlaq (p.1, p.2, c, d) 0 1 then star (zeta N) else (1 : ℂ)) =
      star (zeta N) := by
    let p0 : Fin L × Fin L := (⟨0, hLpos⟩, ⟨0, hLpos⟩)
    rw [Finset.prod_eq_single p0]
    · have htw : isTwistedPlaq (p0.1, p0.2, c, d) 0 1 = true := by
        unfold isTwistedPlaq p0; simp
      simp [htw]
    · intro p _ hp
      have htw : isTwistedPlaq (p.1, p.2, c, d) 0 1 = false := by
        unfold isTwistedPlaq
        by_contra h
        simp only [Bool.not_eq_false, Fin.val_zero, Fin.val_one, Bool.and_eq_true,
          beq_iff_eq] at h
        apply hp
        ext
        · exact h.1.2
        · exact h.2
      simp [htw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprod_w : ∏ p : Fin L × Fin L, w p = star (zeta N) := by
    dsimp only [w]
    rw [Finset.prod_mul_distrib, hprod_z, hprod_U, mul_one]
  have hsum_arg : 2 * Real.pi / (N : ℝ) ≤ ∑ p : Fin L × Fin L, |Complex.arg (w p)| := by
    have hexp_prod : Complex.exp ((∑ p : Fin L × Fin L, (Complex.arg (w p) : ℂ)) * Complex.I) =
        star (zeta N) := by
      rw [Finset.sum_mul, Complex.exp_sum]
      have hterm : ∀ p, Complex.exp ((Complex.arg (w p) : ℂ) * Complex.I) = w p := by
        intro p
        have h := Complex.norm_mul_exp_arg_mul_I (w p)
        rw [hw_norm p, Complex.ofReal_one, one_mul] at h
        exact h
      simp_rw [hterm]
      exact hprod_w
    have hstar_zeta : star (zeta N) =
        Complex.exp (((-(2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      unfold zeta
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      have h1 : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
          (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hstar_zeta] at hexp_prod
    have hdiff_exp : Complex.exp
        ((((∑ p : Fin L × Fin L, Complex.arg (w p)) + 2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have harg : ((((∑ p : Fin L × Fin L, Complex.arg (w p)) + 2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (∑ p : Fin L × Fin L, (Complex.arg (w p) : ℂ)) * Complex.I -
            (((-(2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, hexp_prod, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hdiff_exp
    rcases hdiff_exp with ⟨k, hk⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : (((∑ p : Fin L × Fin L, Complex.arg (w p)) + 2 * Real.pi / (N : ℝ) : ℝ) : ℂ) =
        ((k : ℝ) * (2 * Real.pi) : ℂ) := by
      apply mul_right_cancel₀ hI
      calc
        (((∑ p : Fin L × Fin L, Complex.arg (w p)) + 2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I
          = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by push_cast; ring
    have hreal : (∑ p : Fin L × Fin L, Complex.arg (w p)) + 2 * Real.pi / (N : ℝ) =
        (k : ℝ) * (2 * Real.pi) := by exact_mod_cast h1
    have hsum_eq : ∑ p : Fin L × Fin L, Complex.arg (w p) =
        (k : ℝ) * (2 * Real.pi) - 2 * Real.pi / (N : ℝ) := by linarith
    have habs_ge : 2 * Real.pi / (N : ℝ) ≤ |∑ p : Fin L × Fin L, Complex.arg (w p)| := by
      rw [hsum_eq]
      have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpi : 0 < Real.pi := Real.pi_pos
      have h2piN_le_pi : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hN_pos]; nlinarith
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg]
        rw [abs_of_pos (div_pos (by positivity) hN_pos)]
      · by_cases hkpos : 1 ≤ k
        · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          have hpos : 2 * Real.pi / (N : ℝ) ≤ (k : ℝ) * (2 * Real.pi) - 2 * Real.pi / (N : ℝ) := by
            nlinarith
          exact le_trans hpos (le_abs_self _)
        · have hkneg : k ≤ -1 := by omega
          have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
          have hneg : (k : ℝ) * (2 * Real.pi) - 2 * Real.pi / (N : ℝ) ≤ -(2 * Real.pi / (N : ℝ)) := by
            nlinarith
          have : 2 * Real.pi / (N : ℝ) ≤ -((k : ℝ) * (2 * Real.pi) - 2 * Real.pi / (N : ℝ)) := by
            linarith
          exact le_trans this (neg_le_abs _)
    exact le_trans habs_ge (Finset.abs_sum_le_sum_abs _ _)
  set a : ℝ := 2 * Real.pi / ((N : ℝ) * (L : ℝ) ^ 2)
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ Real.pi / 4 := by
    have hNL2 : (8 : ℝ) ≤ (N : ℝ) * (L : ℝ) ^ 2 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [a]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm_ge : ∀ p : Fin L × Fin L,
      (1 - Real.cos a) + Real.sin a * (|Complex.arg (w p)| - a) ≤
        twistedPlaqActionU1_ZN (N := N) hLpos U (p.1, p.2, c, d) 0 1 := by
    intro p
    have htw_eq : twistedPlaqActionU1_ZN (N := N) hLpos U (p.1, p.2, c, d) 0 1 = 1 - (w p).re := rfl
    rw [htw_eq, hw_re p, ← Real.cos_abs (Complex.arg (w p))]
    have htan := one_sub_cos_ge_tangent ha0 ha_le (abs_nonneg (Complex.arg (w p)))
      (abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg (w p)], Complex.arg_le_pi (w p)⟩)
    linarith
  have hsum_le := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hterm_ge p)
  have hcard : ((Finset.univ : Finset (Fin L × Fin L)).card : ℝ) = (L : ℝ) ^ 2 := by
    simp [sq]
  have hsin_nonneg : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (le_trans ha_le (by linarith [Real.pi_pos]))
  have hlin : (∑ p : Fin L × Fin L, ((1 - Real.cos a) + Real.sin a * (|Complex.arg (w p)| - a))) =
      ((L : ℝ) ^ 2) * (1 - Real.cos a) +
        Real.sin a * ((∑ p : Fin L × Fin L, |Complex.arg (w p)|) - 2 * Real.pi / (N : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have ha_mul : (L : ℝ) ^ 2 * a = 2 * Real.pi / (N : ℝ) := by
      dsimp only [a]; field_simp
    rw [ha_mul]
  rw [hlin] at hsum_le
  have hrest : 0 ≤ Real.sin a * ((∑ p : Fin L × Fin L, |Complex.arg (w p)|) - 2 * Real.pi / (N : ℝ)) :=
    mul_nonneg hsin_nonneg (sub_nonneg.mpr hsum_arg)
  linarith

/-- **General `U(1)` Lower Bound under `ℤ_N` Center Twist (All `N ≥ 2, L ≥ 2`)**:
    For every `U : U1LinkConfig L`,
    `0 < L^4 (1 - cos(2π / (N L^2))) ≤ totalTwistedActionU1_ZN hL U`. -/
theorem u1_totalTwistedAction_ZN_ge_floor {N L : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ L)
    (U : U1LinkConfig L) :
    0 < ((L : ℝ) ^ 4) * (1 - Real.cos (2 * Real.pi / ((N : ℝ) * (L : ℝ) ^ 2))) ∧
    ((L : ℝ) ^ 4) * (1 - Real.cos (2 * Real.pi / ((N : ℝ) * (L : ℝ) ^ 2))) ≤
      totalTwistedActionU1_ZN (N := N) (by omega : 0 < L) U := by
  have hLpos : 0 < L := by omega
  have hNpos : 0 < N := by omega
  set a : ℝ := 2 * Real.pi / ((N : ℝ) * (L : ℝ) ^ 2)
  have ha_pos : 0 < a := by positivity
  have ha_lt_pi : a < Real.pi := by
    have hNL2 : (8 : ℝ) ≤ (N : ℝ) * (L : ℝ) ^ 2 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [a]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hcos_lt : Real.cos a < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt ha_pos, le_of_lt ha_lt_pi⟩ ha_pos
    simpa [Real.cos_zero] using this
  have hfloor_pos : 0 < ((L : ℝ) ^ 4) * (1 - Real.cos a) :=
    mul_pos (by positivity) (sub_pos.mpr hcos_lt)
  have hdrop : ∑ x : Site L, twistedPlaqActionU1_ZN (N := N) hLpos U x 0 1 ≤
      totalTwistedActionU1_ZN (N := N) hLpos U := by
    unfold totalTwistedActionU1_ZN
    refine Finset.sum_le_sum (fun x _ => ?_)
    have h01 : twistedPlaqActionU1_ZN (N := N) hLpos U x 0 1 ≤
        ∑ ν : Dir, if (0 : Dir).val < ν.val then twistedPlaqActionU1_ZN (N := N) hLpos U x 0 ν else 0 := by
      have hmem : (1 : Dir) ∈ (Finset.univ : Finset Dir) := Finset.mem_univ _
      have h := Finset.single_le_sum
        (f := fun ν : Dir => if (0 : Dir).val < ν.val then twistedPlaqActionU1_ZN (N := N) hLpos U x 0 ν else 0)
        (fun ν _ => by split_ifs; exact twistedPlaqActionU1_ZN_nonneg hLpos U x 0 ν; exact le_rfl) hmem
      simpa using h
    have h0 : (∑ ν : Dir, if (0 : Dir).val < ν.val then twistedPlaqActionU1_ZN (N := N) hLpos U x 0 ν else 0) ≤
        ∑ μ : Dir, ∑ ν : Dir, if μ.val < ν.val then twistedPlaqActionU1_ZN (N := N) hLpos U x μ ν else 0 := by
      exact Finset.single_le_sum
        (f := fun μ : Dir => ∑ ν : Dir, if μ.val < ν.val then twistedPlaqActionU1_ZN (N := N) hLpos U x μ ν else 0)
        (fun μ _ => Finset.sum_nonneg (fun ν _ => by
          split_ifs; exact twistedPlaqActionU1_ZN_nonneg hLpos U x μ ν; exact le_rfl))
        (Finset.mem_univ (0 : Dir))
    exact le_trans h01 h0
  let e : (Fin L × Fin L) × (Fin L × Fin L) ≃ Site L :=
    { toFun := fun q => (q.2.1, q.2.2, q.1.1, q.1.2)
      invFun := fun x => ((x.2.2.1, x.2.2.2), (x.1, x.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hsum_eq : ∑ x : Site L, twistedPlaqActionU1_ZN (N := N) hLpos U x 0 1 =
      ∑ q : Fin L × Fin L, ∑ p : Fin L × Fin L,
        twistedPlaqActionU1_ZN (N := N) hLpos U (p.1, p.2, q.1, q.2) 0 1 := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  have hslice_sum : ((L : ℝ) ^ 4) * (1 - Real.cos a) ≤
      ∑ q : Fin L × Fin L, ∑ p : Fin L × Fin L,
        twistedPlaqActionU1_ZN (N := N) hLpos U (p.1, p.2, q.1, q.2) 0 1 := by
    have h1 := Finset.sum_le_sum (fun (q : Fin L × Fin L) (_ : q ∈ Finset.univ) =>
      u1_plane_twisted_action_ZN_lower_bound hN hL U q.1 q.2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : ((Finset.univ : Finset (Fin L × Fin L)).card : ℝ) = (L : ℝ) ^ 2 := by
      simp [sq]
    rw [hcard] at h1
    have hpow : (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (1 - Real.cos a)) = (L : ℝ) ^ 4 * (1 - Real.cos a) := by
      ring
    linarith
  exact ⟨hfloor_pos, le_trans hslice_sum (by rw [← hsum_eq]; exact hdrop)⟩

end SUNClockShiftTwist
end YMNative
