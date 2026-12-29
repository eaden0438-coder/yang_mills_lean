import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import YMNative.MicroMassClosure
import YMNative.GlobalIntegralAndGap

/-!
# General Even-L Reflection Positivity & Transfer-Matrix Spectral Gap

This module generalizes the L = 2 reflection-positivity and transfer-matrix
odd-sector positivity proof in `TransferOddSector.lean` to **all even time-circle
lengths `L = 2m` (`m ≥ 1`)**.

Given any finite-dimensional real symmetric transfer matrix `T` with strictly
positive entries (as in a lattice Boltzmann transfer kernel `K(U₀, U₁) = e^{-β S} > 0`)
and any involutive spatial center-twist symmetry `θ` (`θ² = id`) commuting with `T`:

1. `Z_per(2m) = Tr(T^{2m}) = Tr(P₊ T^{2m}) + Tr(P₋ T^{2m}) = ‖P₊ T^m‖_F² + ‖P₋ T^m‖_F²`.
2. `Z_twist(2m) = Tr(Θ T^{2m}) = Tr(P₊ T^{2m}) - Tr(P₋ T^{2m}) = ‖P₊ T^m‖_F² - ‖P₋ T^m‖_F²`.
3. Every entry of `T^{2m}` is strictly positive, so `0 < Z_twist(2m)` unconditionally.
4. Whenever `T` is not `θ`-trivial on one side (`∃ i j, T (θ i) j ≠ T i j`), the odd
   transfer operator `P₋ T` is nonzero and symmetric, so `P₋ T^m ≠ 0` for every `m ≥ 1`,
   giving `0 < Tr(P₋ T^{2m})` and hence `0 < Z_twist(2m) < Z_per(2m)` for ALL even `L = 2m`.
5. Consequently, for every `m ≥ 1`, the twisted free energy
   `ΔF(2m) = -log(Z_twist(2m) / Z_per(2m)) > 0`,
   the odd-to-even trace ratio equals `tanh(ΔF(2m) / 2)`, and the per-step
   transfer-matrix Hamiltonian spectral gap
   `Δ_{2m} = -log(Tr(P₋ T^{2m}) / Tr(P₊ T^{2m})) / (2m) > 0`.
-/

namespace YMNative
namespace GeneralEvenLReflectionPositivity

open Matrix Finset Real
open MicroMassClosure

/-- A finite-dimensional reflection-positive transfer matrix with an involutive
    center-twist symmetry `θ`. -/
structure SymmetricPositiveTransfer (n : ℕ) where
  hn : 0 < n
  T : Matrix (Fin n) (Fin n) ℝ
  T_symm : Tᵀ = T
  T_pos : ∀ i j : Fin n, 0 < T i j
  θ : Equiv.Perm (Fin n)
  θ_invol : ∀ i : Fin n, θ (θ i) = i
  T_comm_θ : ∀ i j : Fin n, T (θ i) (θ j) = T i j

namespace SymmetricPositiveTransfer

variable {n : ℕ} (S : SymmetricPositiveTransfer n)

/-- Permutation matrix `Θ` representing the involution `θ`. -/
def Θ : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = S.θ i then (1 : ℝ) else 0

/-- Even-sector projector `P₊ = (1 + Θ) / 2`. -/
noncomputable def Pplus : Matrix (Fin n) (Fin n) ℝ :=
  ((1 / 2 : ℝ)) • (1 + S.Θ)

/-- Odd-sector projector `P₋ = (1 - Θ) / 2`. -/
noncomputable def Pminus : Matrix (Fin n) (Fin n) ℝ :=
  ((1 / 2 : ℝ)) • (1 - S.Θ)

theorem Θ_symm : S.Θᵀ = S.Θ := by
  ext i j
  simp only [Matrix.transpose_apply, Θ, Matrix.of_apply]
  by_cases h : i = S.θ j
  · subst h
    rw [S.θ_invol]
    simp
  · have h' : j ≠ S.θ i := by
      intro hj
      apply h
      rw [hj, S.θ_invol]
    simp [h, h']

theorem Θ_mul_Θ : S.Θ * S.Θ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Θ, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (S.θ i)]
  · simp [S.θ_invol, eq_comm]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem Θ_mul_T : S.Θ * S.T = S.T * S.Θ := by
  ext i j
  simp only [Matrix.mul_apply, Θ, Matrix.of_apply]
  rw [Finset.sum_eq_single (S.θ i)]
  · rw [Finset.sum_eq_single (S.θ j)]
    · simp only [↓reduceIte, one_mul, mul_one, S.θ_invol]
      have h := S.T_comm_θ (S.θ i) j
      rw [S.θ_invol] at h
      exact h.symm
    · intro k _ hk
      have : j ≠ S.θ k := by
        intro hj
        apply hk
        rw [hj, S.θ_invol]
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Θ_mul_T_pow (k : ℕ) : S.Θ * S.T ^ k = S.T ^ k * S.Θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, S.Θ_mul_T, ← Matrix.mul_assoc]

theorem T_pow_symm (k : ℕ) : (S.T ^ k)ᵀ = S.T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, S.T_symm, ih, ← pow_succ', pow_succ]

theorem Pplus_symm : S.Pplusᵀ = S.Pplus := by
  unfold Pplus
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, S.Θ_symm]

theorem Pminus_symm : S.Pminusᵀ = S.Pminus := by
  unfold Pminus
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, S.Θ_symm]

theorem Pplus_add_Pminus : S.Pplus + S.Pminus = 1 := by
  unfold Pplus Pminus
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem Pplus_sub_Pminus : S.Pplus - S.Pminus = S.Θ := by
  unfold Pplus Pminus
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem Pplus_idem : S.Pplus * S.Pplus = S.Pplus := by
  unfold Pplus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 + S.Θ) * (1 + S.Θ) = (2 : ℝ) • (1 + S.Θ) := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, S.Θ_mul_Θ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, smul_smul]
  norm_num

theorem Pminus_idem : S.Pminus * S.Pminus = S.Pminus := by
  unfold Pminus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 - S.Θ) * (1 - S.Θ) = (2 : ℝ) • (1 - S.Θ) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, S.Θ_mul_Θ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, smul_smul]
  norm_num

theorem Pplus_comm_T_pow (k : ℕ) : S.Pplus * S.T ^ k = S.T ^ k * S.Pplus := by
  unfold Pplus
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, S.Θ_mul_T_pow]

theorem Pminus_comm_T_pow (k : ℕ) : S.Pminus * S.T ^ k = S.T ^ k * S.Pminus := by
  unfold Pminus
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, S.Θ_mul_T_pow]

/-- Frobenius norm squared `Tr(Aᵀ A) = ∑_{i,j} (A i j)²`. -/
def frobNormSq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

theorem trace_transpose_mul_eq_frobNormSq (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * A) = frobNormSq A := by
  unfold Matrix.trace frobNormSq
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem frobNormSq_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem frobNormSq_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    unfold frobNormSq at h
    have hi : ∑ j' : Fin n, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h
    subst h
    simp [frobNormSq]

theorem frobNormSq_pos_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < frobNormSq A :=
  lt_of_le_of_ne (frobNormSq_nonneg A) (fun h => hA ((frobNormSq_eq_zero_iff A).mp h.symm))

/-- For any real symmetric matrix `A`, `A² = 0 → A = 0`. -/
theorem symm_sq_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} (hsym : Aᵀ = A) (h2 : A * A = 0) :
    A = 0 := by
  have htr : Matrix.trace (Aᵀ * A) = 0 := by
    rw [hsym, h2, Matrix.trace_zero]
  rw [trace_transpose_mul_eq_frobNormSq] at htr
  exact (frobNormSq_eq_zero_iff A).mp htr

/-- For any real symmetric matrix `A`, `A ≠ 0 → A^m ≠ 0` for every `m ≥ 1`. -/
theorem symm_pow_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (hsym : Aᵀ = A) (hA : A ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → A ^ m ≠ 0 := by
  intro m hm
  have hpow_symm : ∀ k : ℕ, (A ^ k)ᵀ = A ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul, hsym, ih, ← pow_succ', pow_succ]
  have hpow2 : ∀ k : ℕ, A ^ (2 ^ k) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih =>
      intro h0
      apply ih
      have hsq : A ^ (2 ^ k) * A ^ (2 ^ k) = 0 := by
        rw [← pow_add, ← two_mul, mul_comm, ← pow_succ]
        exact h0
      exact symm_sq_eq_zero (hpow_symm (2 ^ k)) hsq
  intro hm0
  have hle : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  have hzero : A ^ (2 ^ m) = 0 := by
    have hsplit : 2 ^ m = m + (2 ^ m - m) := (Nat.add_sub_of_le hle).symm
    rw [hsplit, pow_add, hm0, zero_mul]
  exact hpow2 m hzero

/-- Periodic partition function at even length `L = 2m`: `Z_per(2m) = Tr(T^{2m})`. -/
def Zper (m : ℕ) : ℝ := Matrix.trace (S.T ^ (2 * m))

/-- Twisted partition function at even length `L = 2m`: `Z_twist(2m) = Tr(Θ T^{2m})`. -/
def Ztwist (m : ℕ) : ℝ := Matrix.trace (S.Θ * S.T ^ (2 * m))

/-- Even-sector trace at even length `L = 2m`: `Tr(P₊ T^{2m})`. -/
noncomputable def evenTrace (m : ℕ) : ℝ := Matrix.trace (S.Pplus * S.T ^ (2 * m))

/-- Odd-sector trace at even length `L = 2m`: `Tr(P₋ T^{2m})`. -/
noncomputable def oddTrace (m : ℕ) : ℝ := Matrix.trace (S.Pminus * S.T ^ (2 * m))

theorem Zper_eq_even_add_odd (m : ℕ) :
    S.Zper m = S.evenTrace m + S.oddTrace m := by
  unfold Zper evenTrace oddTrace
  rw [← Matrix.trace_add, ← add_mul, S.Pplus_add_Pminus, one_mul]

theorem Ztwist_eq_even_sub_odd (m : ℕ) :
    S.Ztwist m = S.evenTrace m - S.oddTrace m := by
  unfold Ztwist evenTrace oddTrace
  rw [← Matrix.trace_sub, ← sub_mul, S.Pplus_sub_Pminus]

/-- Reflection-positivity identity for the even sector at any `L = 2m`:
    `Tr(P₊ T^{2m}) = ‖P₊ T^m‖_F² ≥ 0`. -/
theorem evenTrace_eq_frobNormSq (m : ℕ) :
    S.evenTrace m = frobNormSq (S.Pplus * S.T ^ m) := by
  unfold evenTrace
  rw [← trace_transpose_mul_eq_frobNormSq]
  congr 1
  rw [Matrix.transpose_mul, S.T_pow_symm, S.Pplus_symm]
  calc
    S.Pplus * S.T ^ (2 * m)
      = (S.Pplus * S.Pplus) * (S.T ^ m * S.T ^ m) := by
        rw [S.Pplus_idem, ← pow_add, two_mul]
    _ = S.Pplus * ((S.Pplus * S.T ^ m) * S.T ^ m) := by
        simp only [Matrix.mul_assoc]
    _ = S.Pplus * ((S.T ^ m * S.Pplus) * S.T ^ m) := by
        rw [S.Pplus_comm_T_pow]
    _ = (S.Pplus * S.T ^ m) * (S.Pplus * S.T ^ m) := by
        simp only [Matrix.mul_assoc]
    _ = (S.T ^ m * S.Pplus) * (S.Pplus * S.T ^ m) := by
        rw [S.Pplus_comm_T_pow]

/-- Reflection-positivity identity for the odd sector at any `L = 2m`:
    `Tr(P₋ T^{2m}) = ‖P₋ T^m‖_F² ≥ 0`. -/
theorem oddTrace_eq_frobNormSq (m : ℕ) :
    S.oddTrace m = frobNormSq (S.Pminus * S.T ^ m) := by
  unfold oddTrace
  rw [← trace_transpose_mul_eq_frobNormSq]
  congr 1
  rw [Matrix.transpose_mul, S.T_pow_symm, S.Pminus_symm]
  calc
    S.Pminus * S.T ^ (2 * m)
      = (S.Pminus * S.Pminus) * (S.T ^ m * S.T ^ m) := by
        rw [S.Pminus_idem, ← pow_add, two_mul]
    _ = S.Pminus * ((S.Pminus * S.T ^ m) * S.T ^ m) := by
        simp only [Matrix.mul_assoc]
    _ = S.Pminus * ((S.T ^ m * S.Pminus) * S.T ^ m) := by
        rw [S.Pminus_comm_T_pow]
    _ = (S.Pminus * S.T ^ m) * (S.Pminus * S.T ^ m) := by
        simp only [Matrix.mul_assoc]
    _ = (S.T ^ m * S.Pminus) * (S.Pminus * S.T ^ m) := by
        rw [S.Pminus_comm_T_pow]

/-- Every entry of `T^k` is strictly positive for `k ≥ 1`. -/
theorem T_pow_pos : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin n, 0 < (S.T ^ k) i j := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro i j
      simpa using S.T_pos i j
    | succ k' =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (S.T ^ (k' + 1)) i r * S.T r j :=
        fun r _ => le_of_lt (mul_pos (ih (by omega) i r) (S.T_pos r j))
      have i0 : Fin n := ⟨0, S.hn⟩
      exact Finset.sum_pos' hnonneg ⟨i0, Finset.mem_univ i0, mul_pos (ih (by omega) i i0) (S.T_pos i0 j)⟩

/-- Unconditional positivity of `Z_twist(2m)` for ALL `m ≥ 1`. -/
theorem Ztwist_pos {m : ℕ} (hm : 1 ≤ m) : 0 < S.Ztwist m := by
  unfold Ztwist Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Θ, Matrix.of_apply]
  have hterm : ∀ i : Fin n,
      (∑ k : Fin n, (if k = S.θ i then (1 : ℝ) else 0) * (S.T ^ (2 * m)) k i) =
      (S.T ^ (2 * m)) (S.θ i) i := by
    intro i
    rw [Finset.sum_eq_single (S.θ i)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  have i0 : Fin n := ⟨0, S.hn⟩
  exact Finset.sum_pos'
    (fun i _ => le_of_lt (S.T_pow_pos (2 * m) (by omega) (S.θ i) i))
    ⟨i0, Finset.mem_univ i0, S.T_pow_pos (2 * m) (by omega) (S.θ i0) i0⟩

/-- If `T` is not invariant under a single-sided twist (`∃ i j, T (θ i) j ≠ T i j`),
    then `P₋ T ≠ 0`. -/
theorem Pminus_mul_T_ne_zero (hnt : ∃ i j : Fin n, S.T (S.θ i) j ≠ S.T i j) :
    S.Pminus * S.T ≠ 0 := by
  rcases hnt with ⟨i, j, hij⟩
  intro h0
  have he := congr_fun (congr_fun h0 i) j
  simp only [Pminus, Matrix.smul_mul, sub_mul, one_mul, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.zero_apply, smul_eq_mul] at he
  have hΘT : (S.Θ * S.T) i j = S.T (S.θ i) j := by
    simp only [Matrix.mul_apply, Θ, Matrix.of_apply]
    rw [Finset.sum_eq_single (S.θ i)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hΘT] at he
  apply hij
  linarith

theorem Pminus_mul_T_pow_eq (m : ℕ) (hm : 1 ≤ m) :
    S.Pminus * S.T ^ m = (S.Pminus * S.T) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hih := ih (by omega)
      calc
        S.Pminus * S.T ^ (m' + 1 + 1)
          = S.Pminus * (S.T ^ (m' + 1) * S.T) := by rw [pow_succ]
        _ = (S.Pminus * S.Pminus) * (S.T ^ (m' + 1) * S.T) := by rw [S.Pminus_idem]
        _ = S.Pminus * ((S.Pminus * S.T ^ (m' + 1)) * S.T) := by
            simp only [Matrix.mul_assoc]
        _ = S.Pminus * ((S.T ^ (m' + 1) * S.Pminus) * S.T) := by
            rw [S.Pminus_comm_T_pow]
        _ = (S.Pminus * S.T ^ (m' + 1)) * (S.Pminus * S.T) := by
            simp only [Matrix.mul_assoc]
        _ = (S.Pminus * S.T) ^ (m' + 1) * (S.Pminus * S.T) := by rw [hih]
        _ = (S.Pminus * S.T) ^ (m' + 1 + 1) := (pow_succ (S.Pminus * S.T) (m' + 1)).symm

/-- **Main General Even-`L = 2m` Odd-Sector Positivity Theorem**:
    For every `m ≥ 1`, if `T` is twist-nontrivial, then `0 < oddTrace m`. -/
theorem oddTrace_pos (hnt : ∃ i j : Fin n, S.T (S.θ i) j ≠ S.T i j)
    {m : ℕ} (hm : 1 ≤ m) : 0 < S.oddTrace m := by
  rw [S.oddTrace_eq_frobNormSq, S.Pminus_mul_T_pow_eq m hm]
  have hcomm1 : S.Pminus * S.T = S.T * S.Pminus := by
    simpa [pow_one] using S.Pminus_comm_T_pow 1
  have hsym : (S.Pminus * S.T)ᵀ = S.Pminus * S.T := by
    rw [Matrix.transpose_mul, S.T_symm, S.Pminus_symm, ← hcomm1]
  exact frobNormSq_pos_of_ne_zero (symm_pow_ne_zero hsym (S.Pminus_mul_T_ne_zero hnt) m hm)

/-- **Main General Even-`L = 2m` Strict Inequality**:
    For every `m ≥ 1`, `0 < Z_twist(2m) < Z_per(2m)`. -/
theorem Ztwist_lt_Zper (hnt : ∃ i j : Fin n, S.T (S.θ i) j ≠ S.T i j)
    {m : ℕ} (hm : 1 ≤ m) :
    0 < S.Ztwist m ∧ S.Ztwist m < S.Zper m := by
  have hZt := S.Ztwist_pos hm
  have hodd := S.oddTrace_pos hnt hm
  have hZp := S.Zper_eq_even_add_odd m
  have hZteq := S.Ztwist_eq_even_sub_odd m
  exact ⟨hZt, by linarith⟩

/-- Twisted free energy at even length `L = 2m`: `ΔF(2m) = -log(Z_twist(2m) / Z_per(2m))`. -/
noncomputable def deltaF (m : ℕ) : ℝ :=
  -Real.log (S.Ztwist m / S.Zper m)

/-- Per-step transfer-matrix Hamiltonian spectral gap at even length `L = 2m`:
    `Δ_{2m} = -log(Tr(P₋ T^{2m}) / Tr(P₊ T^{2m})) / (2m)`. -/
noncomputable def perStepHamiltonianGap (m : ℕ) : ℝ :=
  -Real.log (S.oddTrace m / S.evenTrace m) / (2 * (m : ℝ))

/-- **Main General Even-`L = 2m` Free Energy, Odd/Even Ratio, and Spectral Gap Theorem**:
    For every `m ≥ 1`:
    1. `0 < ΔF(2m)`,
    2. `oddTrace m / evenTrace m = tanh(ΔF(2m) / 2)`,
    3. `perStepHamiltonianGap m = microMass(ΔF(2m)) / (2m)`,
    4. `0 < perStepHamiltonianGap m`. -/
theorem evenL_reflection_positivity_gap (hnt : ∃ i j : Fin n, S.T (S.θ i) j ≠ S.T i j)
    {m : ℕ} (hm : 1 ≤ m) :
    0 < S.deltaF m ∧
    S.oddTrace m / S.evenTrace m = Real.tanh (S.deltaF m / 2) ∧
    S.perStepHamiltonianGap m = microMass (S.deltaF m) / (2 * (m : ℝ)) ∧
    0 < S.perStepHamiltonianGap m := by
  have ⟨hZt, hlt⟩ := S.Ztwist_lt_Zper hnt hm
  have hZp : 0 < S.Zper m := lt_trans hZt hlt
  have hodd : 0 < S.oddTrace m := S.oddTrace_pos hnt hm
  have heven : 0 < S.evenTrace m := by
    have := S.Ztwist_eq_even_sub_odd m
    linarith
  have hratio_lt : S.Ztwist m / S.Zper m < 1 := (div_lt_one hZp).mpr hlt
  have hratio_pos : 0 < S.Ztwist m / S.Zper m := div_pos hZt hZp
  have hΔpos : 0 < S.deltaF m := by
    unfold deltaF
    have := (Real.log_neg_iff hratio_pos).mpr hratio_lt
    linarith
  have htanh : S.oddTrace m / S.evenTrace m = Real.tanh (S.deltaF m / 2) := by
    have hexp : Real.exp (S.deltaF m) = S.Zper m / S.Ztwist m := by
      unfold deltaF
      rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
    have htanh_id : Real.tanh (S.deltaF m / 2) =
        (Real.exp (S.deltaF m) - 1) / (Real.exp (S.deltaF m) + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : 0 < Real.exp (S.deltaF m / 2) := Real.exp_pos _
      have hne : Real.exp (S.deltaF m / 2) ≠ 0 := ne_of_gt hpos
      have hsq : Real.exp (S.deltaF m / 2) * Real.exp (S.deltaF m / 2) = Real.exp (S.deltaF m) := by
        rw [← Real.exp_add]; ring_nf
      have hinv : Real.exp (-(S.deltaF m / 2)) * Real.exp (S.deltaF m / 2) = 1 := by
        rw [← Real.exp_add]; simp
      field_simp
      nlinarith [hsq, hinv]
    rw [htanh_id, hexp]
    have hZp_eq := S.Zper_eq_even_add_odd m
    have hZt_eq := S.Ztwist_eq_even_sub_odd m
    have hZt_ne : S.Ztwist m ≠ 0 := ne_of_gt hZt
    have heven_ne : S.evenTrace m ≠ 0 := ne_of_gt heven
    field_simp
    nlinarith [hZp_eq, hZt_eq]
  have hgap_eq : S.perStepHamiltonianGap m = microMass (S.deltaF m) / (2 * (m : ℝ)) := by
    unfold perStepHamiltonianGap microMass
    rw [htanh, abs_of_pos hΔpos]
  have hgap_pos : 0 < S.perStepHamiltonianGap m := by
    rw [hgap_eq]
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    exact div_pos (microMass_pos_of_abs_pos (abs_pos.mpr (ne_of_gt hΔpos))) hm_pos
  exact ⟨hΔpos, htanh, hgap_eq, hgap_pos⟩

end SymmetricPositiveTransfer

/-- Concrete 2-state Boltzmann transfer system at coupling `β > 0` with diagonal
    Boltzmann weight `1` and off-diagonal weight `e^{-2β}`, giving a concrete
    instantiation of `evenL_reflection_positivity_gap` for ALL even `L = 2m ≥ 2`. -/
noncomputable def boltzmannTwoStateTransfer (β : ℝ) : SymmetricPositiveTransfer 2 where
  hn := by decide
  T := Matrix.of fun i j => if i = j then (1 : ℝ) else Real.exp (-2 * β)
  T_symm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  T_pos := by
    intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · norm_num
    · exact Real.exp_pos _
  θ := Equiv.swap (0 : Fin 2) 1
  θ_invol := by
    intro i
    fin_cases i <;> decide
  T_comm_θ := by
    intro i j
    simp only [Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem boltzmannTwoStateTransfer_nontrivial {β : ℝ} (hβ : 0 < β) :
    ∃ i j : Fin 2, (boltzmannTwoStateTransfer β).T ((boltzmannTwoStateTransfer β).θ i) j ≠
      (boltzmannTwoStateTransfer β).T i j := by
  refine ⟨0, 0, ?_⟩
  simp only [boltzmannTwoStateTransfer, Matrix.of_apply, Equiv.swap_apply_left]
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h1, ↓reduceIte]
  have hlt : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ne_of_lt hlt

/-- For every `β > 0` and every even `L = 2m` (`m ≥ 1`), the concrete Boltzmann
    transfer system satisfies `0 < Z_twist(2m) < Z_per(2m)` and has a strictly
    positive per-step Hamiltonian spectral gap. -/
theorem boltzmannTwoState_all_evenL_gap {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    0 < (boltzmannTwoStateTransfer β).Ztwist m ∧
    (boltzmannTwoStateTransfer β).Ztwist m < (boltzmannTwoStateTransfer β).Zper m ∧
    0 < (boltzmannTwoStateTransfer β).perStepHamiltonianGap m := by
  have hnt := boltzmannTwoStateTransfer_nontrivial hβ
  have ⟨hZt, hlt⟩ := (boltzmannTwoStateTransfer β).Ztwist_lt_Zper hnt hm
  have ⟨_, _, _, hgap⟩ := (boltzmannTwoStateTransfer β).evenL_reflection_positivity_gap hnt hm
  exact ⟨hZt, hlt, hgap⟩

end GeneralEvenLReflectionPositivity
end YMNative
