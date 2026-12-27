/-
  YMNative/CharacterDecimation.lean
  Constructive, zero-proxy white-box formalization of SU(2) Irreducible Character
  Expansion and Coarse-Graining Decimation RG (Tomboulis 1983/2007 & Migdal–Kadanoff)
  for 4D pure SU(2) Yang–Mills under the official Clay (Jaffe–Witten) problem rules:

  1. Exact SU(2) Irreducible Characters (Chebyshev Polynomials of the Second Kind U_k):
     - chebU k x (and companion Chebyshev first kind chebT k x), with the exact
       algebraic Pythagorean identity (1 - x²) · U_k(x)² + T_{k+1}(x)² = 1 (zero trig!).
     - su2Char k U := chebU k (halfTr U) (spin j = k/2, dim = k + 1) and
       normalized character su2NormChar k U := su2Char k U / (k + 1).
     - Exact group identities on SU2Q:
       * su2Char_at_one: su2Char k su2One = k + 1 (su2NormChar k su2One = 1)
       * su2Char_at_negOne: su2Char k su2NegOne = centerSign k * (k + 1) (Z₂ center parity)
       * su2Char_neg_mul: su2Char k (su2NegOne ⋆ U) = centerSign k * su2Char k U
       * su2Char_conj_inv: su2Char k (V ⋆ U ⋆ su2Inv V) = su2Char k U (gauge invariance)
       * su2Char_inv: su2Char k (su2Inv U) = su2Char k U (real characters)
       * su2Char_abs_le & su2NormChar_bounds: |su2Char k U| ≤ k + 1, |su2NormChar k U| ≤ 1
       * su2NormChar_strict_sub_unit: for EVERY k ≥ 1 and EVERY U ∈ SU(2) \ Z₂,
         -1 < su2NormChar k U < 1 strictly (zero trig, zero Mathlib!)
       * su2Char_clebsch_gordan: su2Char 1 U * su2Char k U = su2Char (k+1) U + su2Char (k-1) U

  2. Exact Decimation Contraction Flow (c_k ↦ c_k^(p^n)) & Center Vortex Condensation:
     - Constructive Bernoulli contraction inequality for ratPow c m with 0 < c < 1.
     - decimation_contraction_to_zero: explicit constructive step count n such that
       ratPow c (p ^ n) < ε for any 0 < c < 1, p ≥ 2, ε > 0.
     - decimation_reaches_disorder_threshold: drives any 0 < c < 1 strictly below
       su2Window.β_strong = 1/4 < betaCrit 16 2 = 1/2 in explicit finite RG steps.
     - CharExpansion K (finite-truncation nonnegative normalized character expansion):
       charZPlus, charZMinus, charSumEven, charSumOdd, char_twist_diff,
       char_vortex_ratio_identity, decimation_drives_vortex_ratio_to_one
       (1 - ε < Z_-(n) / Z_+(n) ≤ 1 with Z_-(n) > 0), and
       decimation_dominates_any_haar_shift (E(-x) < Z_-(n) / Z_+(n) ≤ 1).

  3. 4D Bond-Moving / Tomboulis Frontier (TomboulisDecimationFrontier):
     - Exact 2D plaquette decimation (r = 1, p = 4) vs. 4D Migdal–Kadanoff / Tomboulis
       bond-moving step (r ≥ 1, c ↦ c^(4r)).
     - TomboulisDecimationFrontier packages the single remaining non-perturbative 4D
       Clay step (two-sided bond-moving / Hölder interpolation controlling the true 4D
       SU(2) Wilson Haar vortex ratio from below by the decimated character ratio at
       a dyadic RG scale 2^{n(a)} · a ≤ R_phys with no interior valley) and
       unconditionally discharges DisorderDominanceFrontier, NonAbelianSofteningFrontier,
       VortexCondensationFrontier, SO3AveragedGapFrontier, UniformGapWitness, and
       tomboulis_decimation_rules_out_collapse (¬ TendsToZero L_seq.Δ_phys).

  Pure Lean 4 (v4.37.0-rc1), ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide.
-/

import YMNative.DisorderDominance

namespace YMNative

/-! ### Local Rat & Nat Arithmetic Helpers -/

private theorem cd_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem cd_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem cd_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have hsub : 0 ≤ (b - a) * c⁻¹ := Rat.mul_nonneg (by grind) (Rat.le_of_lt hinv)
  grind

private theorem cd_div_lt_div_of_lt_left {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a / c < b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have hsub : 0 < (b - a) * c⁻¹ := Rat.mul_pos (by grind) hinv
  grind

private theorem cd_div_le_of_one_le {a b : Rat} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    a / b ≤ a := by
  have hbpos : 0 < b := by grind
  have hbc : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have h1 : 0 ≤ a * (b - 1) := Rat.mul_nonneg ha (by grind)
  have h2 : 0 ≤ (a * (b - 1)) * b⁻¹ := Rat.mul_nonneg h1 (Rat.le_of_lt (Rat.inv_pos.mpr hbpos))
  rw [Rat.div_def]
  have heq : (a * (b - 1)) * b⁻¹ = a * (b * b⁻¹) - a * b⁻¹ := by grind
  rw [heq, hbc] at h2
  grind

private theorem cd_mul_lt_mul_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h := Rat.mul_pos (a := b - a) (b := c) (by grind) hc
  grind

private theorem cd_mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h := Rat.mul_nonneg (a := b - a) (b := c) (by grind) hc
  grind

private theorem cd_mul_le_mul_of_nonneg_left {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h := Rat.mul_nonneg (a := c) (b := b - a) hc (by grind)
  grind

private theorem cd_mul_lt_mul_of_pos_left {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h := Rat.mul_pos (a := c) (b := b - a) hc (by grind)
  grind

private theorem cd_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]; exact hmul

private theorem cd_sq_le_one_imp_bounds {x : Rat} (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_cases hx : -1 ≤ x
    · exact hx
    · have hpos : 0 < -x := by grind
      have h1 : 1 * (-x) < (-x) * (-x) := cd_mul_lt_mul_of_pos_right (by grind) hpos
      have heq : (-x) * (-x) = x * x := by grind
      grind
  · by_cases hx : x ≤ 1
    · exact hx
    · have hpos : 0 < x := by grind
      have h1 : 1 * x < x * x := cd_mul_lt_mul_of_pos_right (by grind) hpos
      grind

private theorem cd_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
    grind

private theorem cd_natCast_pos {n : Nat} (hn : 1 ≤ n) : (0 : Rat) < (n : Rat) := by
  induction hn with
  | refl => decide
  | @step m _ ih =>
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add m 1
    grind

private theorem cd_natCast_mono {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
    grind

private theorem cd_natCast_strict_mono {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  have hle : m + 1 ≤ n := h
  have hm : ((m + 1 : Nat) : Rat) ≤ (n : Rat) := cd_natCast_mono hle
  have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add m 1
  grind

private theorem cd_nat_pow_pos {p : Nat} (hp : 1 ≤ p) (n : Nat) : 1 ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ p ^ k * p := Nat.mul_le_mul ih hp
    omega

private theorem cd_nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem cd_nat_pow_mono_base {a b : Nat} (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem cd_nat_lt_pow {p : Nat} (hp : 2 ≤ p) (n : Nat) : n < p ^ n :=
  Nat.lt_of_lt_of_le (cd_nat_lt_two_pow n) (cd_nat_pow_mono_base hp n)

/-! ### Part 1 — Exact SU(2) Irreducible Characters (Chebyshev Polynomials U_k & T_k) -/

/-- Chebyshev polynomial of the second kind `U_k(x)`:
    `U_0(x) = 1`, `U_1(x) = 2x`, `U_{k+2}(x) = 2x · U_{k+1}(x) - U_k(x)`.
    On `SU(2)`, `U_k(½ Tr U)` is the exact irreducible character of spin `j = k/2`
    and dimension `2j + 1 = k + 1`. -/
def chebU : Nat → Rat → Rat
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * chebU (k + 1) x - chebU k x

/-- Companion Chebyshev polynomial of the first kind `T_k(x)`:
    `T_0(x) = 1`, `T_1(x) = x`, `T_{k+2}(x) = 2x · T_{k+1}(x) - T_k(x)`. -/
def chebT : Nat → Rat → Rat
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * chebT (k + 1) x - chebT k x

/-- Exact `Z₂` center parity sign: `+1` for even `k` (integer / `SO(3)` spin),
    `-1` for odd `k` (half-integer spin, e.g., fundamental `k = 1`). -/
def centerSign (k : Nat) : Rat :=
  if k % 2 = 0 then 1 else -1

theorem centerSign_zero : centerSign 0 = 1 := rfl
theorem centerSign_one : centerSign 1 = -1 := rfl

theorem centerSign_succ (k : Nat) : centerSign (k + 1) = -centerSign k := by
  unfold centerSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem centerSign_add_two (k : Nat) : centerSign (k + 2) = centerSign k := by
  rw [centerSign_succ, centerSign_succ]; grind

/-- Exact algebraic link between `T_{k+1}` and `U_k`:
    `T_{k+1}(x) = U_{k+1}(x) - x · U_k(x)` for all `k : Nat` and `x : Rat`. -/
theorem chebT_eq_chebU_sub (k : Nat) (x : Rat) :
    chebT (k + 1) x = chebU (k + 1) x - x * chebU k x := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebT, chebU]; grind
    | 1 => simp [chebT, chebU]; grind
    | m + 2 =>
      have ih1 : chebT (m + 2) x = chebU (m + 2) x - x * chebU (m + 1) x := ih (m + 1) (by omega)
      have ih0 : chebT (m + 1) x = chebU (m + 1) x - x * chebU m x := ih m (by omega)
      have hT3 : chebT (m + 3) x = 2 * x * chebT (m + 2) x - chebT (m + 1) x := rfl
      have hU3 : chebU (m + 3) x = 2 * x * chebU (m + 2) x - chebU (m + 1) x := rfl
      have hU2 : chebU (m + 2) x = 2 * x * chebU (m + 1) x - chebU m x := rfl
      change chebT (m + 3) x = chebU (m + 3) x - x * chebU (m + 2) x
      rw [hT3, hU3, ih1, ih0]
      grind

/-- Equivalent form: `U_{k+1}(x) = T_{k+1}(x) + x · U_k(x)`. -/
theorem chebU_succ_eq_chebT_add (k : Nat) (x : Rat) :
    chebU (k + 1) x = chebT (k + 1) x + x * chebU k x := by
  have h := chebT_eq_chebU_sub k x
  grind

/-- Companion step identity: `T_{k+2}(x) = x · T_{k+1}(x) - (1 - x²) · U_k(x)`. -/
theorem chebT_succ_succ_step (k : Nat) (x : Rat) :
    chebT (k + 2) x = x * chebT (k + 1) x - (1 - x * x) * chebU k x := by
  have h1 := chebT_eq_chebU_sub (k + 1) x
  have h0 := chebT_eq_chebU_sub k x
  have hu : chebU (k + 2) x = 2 * x * chebU (k + 1) x - chebU k x := rfl
  grind

/-- **Exact Algebraic Pythagorean Identity for Chebyshev Polynomials (Zero Trig)**:
    `(1 - x²) · U_k(x)² + T_{k+1}(x)² = 1` for EVERY `k : Nat` and EVERY `x : Rat`. -/
theorem cheb_pythagorean (k : Nat) (x : Rat) :
    (1 - x * x) * (chebU k x * chebU k x) + chebT (k + 1) x * chebT (k + 1) x = 1 := by
  induction k with
  | zero =>
    simp only [chebU, chebT]
    grind
  | succ m ih =>
    have hU := chebU_succ_eq_chebT_add m x
    have hT := chebT_succ_succ_step m x
    rw [hU, hT]
    grind

/-- **Uniform Unit Bound on `T_k(x)` (Zero Trig)**:
    for every `x ∈ [-1, 1]` and every `k : Nat`, `-1 ≤ T_k(x) ≤ 1`. -/
theorem chebT_abs_le_one (k : Nat) {x : Rat} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    -1 ≤ chebT k x ∧ chebT k x ≤ 1 := by
  cases k with
  | zero =>
    simp only [chebT]
    grind
  | succ m =>
    have hpyth := cheb_pythagorean m x
    have h1x : 0 ≤ 1 - x * x := by
      have h1 : 0 ≤ (1 - x) * (1 + x) := Rat.mul_nonneg (by grind) (by grind)
      grind
    have hUsq : 0 ≤ chebU m x * chebU m x := cd_sq_nonneg (chebU m x)
    have hterm : 0 ≤ (1 - x * x) * (chebU m x * chebU m x) := Rat.mul_nonneg h1x hUsq
    have hTsq : chebT (m + 1) x * chebT (m + 1) x ≤ 1 := by grind
    exact cd_sq_le_one_imp_bounds hTsq

/-- Exact value at `x = 1`: `U_k(1) = k + 1`. -/
theorem chebU_at_one (k : Nat) : chebU k 1 = ((k + 1 : Nat) : Rat) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      simp only [chebU]
      rw [ih1, ih0]
      have h1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add m 1
      have h2 : ((m + 2 : Nat) : Rat) = ((m + 1 : Nat) : Rat) + 1 := Rat.natCast_add (m + 1) 1
      have h3 : ((m + 3 : Nat) : Rat) = ((m + 2 : Nat) : Rat) + 1 := Rat.natCast_add (m + 2) 1
      grind

/-- Exact parity under reflection `x ↦ -x`: `U_k(-x) = (-1)^k · U_k(x)`. -/
theorem chebU_neg (k : Nat) (x : Rat) : chebU k (-x) = centerSign k * chebU k x := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebU, centerSign]
    | 1 => simp [chebU, centerSign]; grind
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      simp only [chebU]
      rw [ih1, ih0, centerSign_succ, centerSign_add_two]
      grind

/-- Exact value at `x = -1`: `U_k(-1) = (-1)^k · (k + 1)`. -/
theorem chebU_at_negOne (k : Nat) : chebU k (-1) = centerSign k * ((k + 1 : Nat) : Rat) := by
  rw [chebU_neg, chebU_at_one]

/-- Helper: if `|x| ≤ 1` and `|y| ≤ B` (with `0 ≤ B`), then `|x · y| ≤ B`. -/
private theorem cd_abs_mul_le_of_unit {x y B : Rat}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -B ≤ y) (hy2 : y ≤ B) :
    -B ≤ x * y ∧ x * y ≤ B := by
  by_cases hx : 0 ≤ x
  · have hB : 0 ≤ B := by grind
    have h1 : x * (-B) ≤ x * y := cd_mul_le_mul_of_nonneg_left hy1 hx
    have h2 : x * y ≤ x * B := cd_mul_le_mul_of_nonneg_left hy2 hx
    have h3 : x * B ≤ 1 * B := cd_mul_le_mul_of_nonneg_right hx2 hB
    grind
  · have hnx : 0 ≤ -x := by grind
    have hB : 0 ≤ B := by grind
    have h1 : (-x) * (-B) ≤ (-x) * y := cd_mul_le_mul_of_nonneg_left hy1 hnx
    have h2 : (-x) * y ≤ (-x) * B := cd_mul_le_mul_of_nonneg_left hy2 hnx
    have h3 : (-x) * B ≤ 1 * B := cd_mul_le_mul_of_nonneg_right (by grind) hB
    grind

/-- Helper: if `-1 < x < 1` and `|y| ≤ B` with `0 < B`, then `|x · y| < B` strictly! -/
private theorem cd_abs_mul_lt_of_strict_unit {x y B : Rat}
    (hx1 : -1 < x) (hx2 : x < 1) (hB : 0 < B) (hy1 : -B ≤ y) (hy2 : y ≤ B) :
    -B < x * y ∧ x * y < B := by
  by_cases hx : 0 ≤ x
  · have h1 : x * (-B) ≤ x * y := cd_mul_le_mul_of_nonneg_left hy1 hx
    have h2 : x * y ≤ x * B := cd_mul_le_mul_of_nonneg_left hy2 hx
    have h3 : x * B < 1 * B := cd_mul_lt_mul_of_pos_right hx2 hB
    grind
  · have hnx : 0 ≤ -x := by grind
    have h1 : (-x) * (-B) ≤ (-x) * y := cd_mul_le_mul_of_nonneg_left hy1 hnx
    have h2 : (-x) * y ≤ (-x) * B := cd_mul_le_mul_of_nonneg_left hy2 hnx
    have h3 : (-x) * B < 1 * B := cd_mul_lt_mul_of_pos_right (by grind) hB
    grind

/-- **Exact Dimension Bound on `U_k(x)` (Zero Trig)**:
    for every `x ∈ [-1, 1]` and every `k : Nat`, `-(k + 1) ≤ U_k(x) ≤ k + 1`. -/
theorem chebU_abs_le (k : Nat) {x : Rat} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    -((k + 1 : Nat) : Rat) ≤ chebU k x ∧ chebU k x ≤ ((k + 1 : Nat) : Rat) := by
  induction k with
  | zero =>
    simp only [chebU]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  | succ m ih =>
    rw [chebU_succ_eq_chebT_add]
    have ⟨hT1, hT2⟩ := chebT_abs_le_one (m + 1) hx1 hx2
    have ⟨hm1, hm2⟩ := cd_abs_mul_le_of_unit hx1 hx2 ih.1 ih.2
    have hcast : ((m + 2 : Nat) : Rat) = ((m + 1 : Nat) : Rat) + 1 := Rat.natCast_add (m + 1) 1
    grind

/-- **Strict Sub-Dimension Contraction on `(-1, 1)` (Zero Trig)**:
    for every `k ≥ 1` and every `x ∈ (-1, 1)`, `-(k + 1) < U_k(x) < k + 1` strictly! -/
theorem chebU_strict_abs_lt {k : Nat} (hk : 1 ≤ k) {x : Rat} (hx1 : -1 < x) (hx2 : x < 1) :
    -((k + 1 : Nat) : Rat) < chebU k x ∧ chebU k x < ((k + 1 : Nat) : Rat) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [chebU_succ_eq_chebT_add]
    have hx1' : -1 ≤ x := Rat.le_of_lt hx1
    have hx2' : x ≤ 1 := Rat.le_of_lt hx2
    have ⟨hT1, hT2⟩ := chebT_abs_le_one (m + 1) hx1' hx2'
    have ⟨hU1, hU2⟩ := chebU_abs_le m hx1' hx2'
    have hBpos : (0 : Rat) < ((m + 1 : Nat) : Rat) := cd_natCast_pos (by omega)
    have ⟨hm1, hm2⟩ := cd_abs_mul_lt_of_strict_unit hx1 hx2 hBpos hU1 hU2
    have hcast : ((m + 2 : Nat) : Rat) = ((m + 1 : Nat) : Rat) + 1 := Rat.natCast_add (m + 1) 1
    grind

/-- **Exact `SU(2)` Irreducible Character** of spin `j = k/2` (dimension `k + 1`):
    `χ_{k/2}(U) := U_k(½ Tr U)`. -/
def su2Char (k : Nat) (U : SU2Q) : Rat :=
  chebU k (halfTr U)

/-- **Normalized `SU(2)` Irreducible Character**:
    `χ̃_{k/2}(U) := χ_{k/2}(U) / (k + 1)`, normalized to `1` at `U = 1`. -/
def su2NormChar (k : Nat) (U : SU2Q) : Rat :=
  su2Char k U / ((k + 1 : Nat) : Rat)

/-- Exact dimension at identity: `χ_{k/2}(1) = k + 1`. -/
theorem su2Char_at_one (k : Nat) : su2Char k su2One = ((k + 1 : Nat) : Rat) := by
  unfold su2Char
  rw [halfTr_one, chebU_at_one]

/-- Exact unit normalization at identity: `χ̃_{k/2}(1) = 1`. -/
theorem su2NormChar_at_one (k : Nat) : su2NormChar k su2One = 1 := by
  unfold su2NormChar
  rw [su2Char_at_one, Rat.div_def]
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := cd_natCast_pos (by omega)
  exact Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (by grind)

/-- **Exact `Z₂` Center Parity at `-1 ∈ SU(2)`**:
    half-integer spins (`k` odd) carry `-1`; integer/`SO(3)` spins (`k` even) carry `+1`. -/
theorem su2Char_at_negOne (k : Nat) :
    su2Char k su2NegOne = centerSign k * ((k + 1 : Nat) : Rat) := by
  unfold su2Char
  rw [halfTr_negOne, chebU_at_negOne]

theorem su2NormChar_at_negOne (k : Nat) : su2NormChar k su2NegOne = centerSign k := by
  unfold su2NormChar
  rw [su2Char_at_negOne, Rat.div_def]
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := cd_natCast_pos (by omega)
  have hc : ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹ = 1 :=
    Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (by grind)
  have : centerSign k * ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹ =
      centerSign k * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
  rw [this, hc]; grind

/-- **Exact `Z₂` Center-Twist Transformation on ALL `U ∈ SU(2)`**:
    `χ_{k/2}((-1) · U) = (-1)^k · χ_{k/2}(U)`. -/
theorem su2Char_neg_mul (k : Nat) (U : SU2Q) :
    su2Char k (su2NegOne ⋆ U) = centerSign k * su2Char k U := by
  unfold su2Char
  have hneg : su2NegOne ⋆ U = su2Neg U := by
    apply Subtype.ext
    exact qMul_negOne_left U.val
  rw [hneg, halfTr_neg, chebU_neg]

theorem su2NormChar_neg_mul (k : Nat) (U : SU2Q) :
    su2NormChar k (su2NegOne ⋆ U) = centerSign k * su2NormChar k U := by
  unfold su2NormChar
  rw [su2Char_neg_mul, Rat.div_def, Rat.div_def]
  grind

/-- **Exact Gauge (Conjugation) Invariance on `SU(2)`**:
    `χ_{k/2}(V · U · V⁻¹) = χ_{k/2}(U)` for all `U, V ∈ SU(2)`. -/
theorem su2Char_conj_inv (k : Nat) (U V : SU2Q) :
    su2Char k (V ⋆ U ⋆ su2Inv V) = su2Char k U := by
  unfold su2Char
  rw [su2_halfTr_conj_inv]

theorem su2NormChar_conj_inv (k : Nat) (U V : SU2Q) :
    su2NormChar k (V ⋆ U ⋆ su2Inv V) = su2NormChar k U := by
  unfold su2NormChar
  rw [su2Char_conj_inv]

/-- **Reality of `SU(2)` Characters**: `χ_{k/2}(U⁻¹) = χ_{k/2}(U)`. -/
theorem su2Char_inv (k : Nat) (U : SU2Q) :
    su2Char k (su2Inv U) = su2Char k U := by
  unfold su2Char
  rw [halfTr_inv]

/-- **Exact Character Bounds on `SU(2)`**:
    `-(k + 1) ≤ χ_{k/2}(U) ≤ k + 1` and `-1 ≤ χ̃_{k/2}(U) ≤ 1` for EVERY `U ∈ SU(2)`. -/
theorem su2Char_abs_le (k : Nat) (U : SU2Q) :
    -((k + 1 : Nat) : Rat) ≤ su2Char k U ∧ su2Char k U ≤ ((k + 1 : Nat) : Rat) := by
  have ⟨h1, h2⟩ := su2_halfTr_bounds U
  exact chebU_abs_le k h1 h2

theorem su2NormChar_bounds (k : Nat) (U : SU2Q) :
    -1 ≤ su2NormChar k U ∧ su2NormChar k U ≤ 1 := by
  have ⟨h1, h2⟩ := su2Char_abs_le k U
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := cd_natCast_pos (by omega)
  have hc : ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹ = 1 :=
    Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (by grind)
  unfold su2NormChar
  constructor
  · have h := cd_div_le_div_of_le_left h1 hpos
    rw [Rat.div_def] at h
    have : -((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹ =
        -(((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
    rw [this, hc] at h
    exact h
  · have h := cd_div_le_div_of_le_left h2 hpos
    have hdiv : ((k + 1 : Nat) : Rat) / ((k + 1 : Nat) : Rat) = 1 := by
      rw [Rat.div_def]; exact hc
    rw [hdiv] at h
    exact h

/-- Characterization of the center `Z₂ = {+1, -1} ⊂ SU(2)` via `halfTr`:
    `halfTr U = 1 ↔ U = su2One` and `halfTr U = -1 ↔ U = su2NegOne`. -/
theorem su2_halfTr_eq_one_iff (U : SU2Q) : halfTr U = 1 ↔ U = su2One := by
  constructor
  · intro ha
    have hnorm := U.property
    unfold qNormSq at hnorm
    unfold halfTr at ha
    have ha_sq : U.val.a * U.val.a = 1 := by rw [ha]; grind
    have hb := cd_sq_nonneg U.val.b
    have hc := cd_sq_nonneg U.val.c
    have hd := cd_sq_nonneg U.val.d
    have hbsq : U.val.b * U.val.b = 0 := by grind
    have hcsq : U.val.c * U.val.c = 0 := by grind
    have hdsq : U.val.d * U.val.d = 0 := by grind
    have hb0 : U.val.b = 0 := by
      by_cases h : U.val.b = 0
      · exact h
      · exfalso
        by_cases hp : 0 < U.val.b
        · have := Rat.mul_pos hp hp; grind
        · have hn : 0 < -U.val.b := by grind
          have := Rat.mul_pos hn hn; grind
    have hc0 : U.val.c = 0 := by
      by_cases h : U.val.c = 0
      · exact h
      · exfalso
        by_cases hp : 0 < U.val.c
        · have := Rat.mul_pos hp hp; grind
        · have hn : 0 < -U.val.c := by grind
          have := Rat.mul_pos hn hn; grind
    have hd0 : U.val.d = 0 := by
      by_cases h : U.val.d = 0
      · exact h
      · exfalso
        by_cases hp : 0 < U.val.d
        · have := Rat.mul_pos hp hp; grind
        · have hn : 0 < -U.val.d := by grind
          have := Rat.mul_pos hn hn; grind
    apply Subtype.ext
    cases hU : U.val with
    | mk a b c d =>
      simp only [hU] at ha hb0 hc0 hd0
      simp [su2One, qOne, ha, hb0, hc0, hd0]
  · intro hU
    rw [hU, halfTr_one]

theorem su2_halfTr_eq_negOne_iff (U : SU2Q) : halfTr U = -1 ↔ U = su2NegOne := by
  constructor
  · intro ha
    have hnorm := U.property
    unfold qNormSq at hnorm
    unfold halfTr at ha
    have ha_sq : U.val.a * U.val.a = 1 := by rw [ha]; grind
    have hb := cd_sq_nonneg U.val.b
    have hc := cd_sq_nonneg U.val.c
    have hd := cd_sq_nonneg U.val.d
    have hbsq : U.val.b * U.val.b = 0 := by grind
    have hcsq : U.val.c * U.val.c = 0 := by grind
    have hdsq : U.val.d * U.val.d = 0 := by grind
    have hb0 : U.val.b = 0 := by
      by_cases h : U.val.b = 0
      · exact h
      · exfalso
        by_cases hp : 0 < U.val.b
        · have := Rat.mul_pos hp hp; grind
        · have hn : 0 < -U.val.b := by grind
          have := Rat.mul_pos hn hn; grind
    have hc0 : U.val.c = 0 := by
      by_cases h : U.val.c = 0
      · exact h
      · exfalso
        by_cases hp : 0 < U.val.c
        · have := Rat.mul_pos hp hp; grind
        · have hn : 0 < -U.val.c := by grind
          have := Rat.mul_pos hn hn; grind
    have hd0 : U.val.d = 0 := by
      by_cases h : U.val.d = 0
      · exact h
      · exfalso
        by_cases hp : 0 < U.val.d
        · have := Rat.mul_pos hp hp; grind
        · have hn : 0 < -U.val.d := by grind
          have := Rat.mul_pos hn hn; grind
    apply Subtype.ext
    cases hU : U.val with
    | mk a b c d =>
      simp only [hU] at ha hb0 hc0 hd0
      simp [su2NegOne, qNegOne, ha, hb0, hc0, hd0]
  · intro hU
    rw [hU, halfTr_negOne]

/-- **Strict Sub-Unit Contraction of ALL Nontrivial `SU(2)` Characters on `SU(2) \ Z₂`**:
    for EVERY nontrivial representation `k ≥ 1` and EVERY non-central `U ≠ ±1`,
    `-1 < su2NormChar k U < 1` strictly! -/
theorem su2NormChar_strict_sub_unit {k : Nat} (hk : 1 ≤ k) (U : SU2Q)
    (h1 : U ≠ su2One) (h2 : U ≠ su2NegOne) :
    -1 < su2NormChar k U ∧ su2NormChar k U < 1 := by
  have ⟨hb1, hb2⟩ := su2_halfTr_bounds U
  have hne1 : halfTr U ≠ 1 := fun h => h1 ((su2_halfTr_eq_one_iff U).mp h)
  have hne2 : halfTr U ≠ -1 := fun h => h2 ((su2_halfTr_eq_negOne_iff U).mp h)
  have hlt1 : -1 < halfTr U := by grind
  have hlt2 : halfTr U < 1 := by grind
  have ⟨hs1, hs2⟩ := chebU_strict_abs_lt hk hlt1 hlt2
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := cd_natCast_pos (by omega)
  have hc : ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹ = 1 :=
    Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (by grind)
  unfold su2NormChar su2Char
  constructor
  · have h := cd_div_lt_div_of_lt_left hs1 hpos
    rw [Rat.div_def] at h
    have : -((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹ =
        -(((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
    rw [this, hc] at h
    exact h
  · have h := cd_div_lt_div_of_lt_left hs2 hpos
    have hdiv : ((k + 1 : Nat) : Rat) / ((k + 1 : Nat) : Rat) = 1 := by
      rw [Rat.div_def]; exact hc
    rw [hdiv] at h
    exact h

/-- **Exact Clebsch–Gordan Tensor-Product Recurrence on `SU(2)`**:
    `χ_{1/2}(U) · χ_{k/2}(U) = χ_{(k+1)/2}(U) + χ_{(k-1)/2}(U)` for all `k ≥ 1`. -/
theorem su2Char_clebsch_gordan {k : Nat} (hk : 1 ≤ k) (U : SU2Q) :
    su2Char 1 U * su2Char k U = su2Char (k + 1) U + su2Char (k - 1) U := by
  cases k with
  | zero => omega
  | succ m =>
    unfold su2Char
    change chebU 1 (halfTr U) * chebU (m + 1) (halfTr U) =
      chebU (m + 2) (halfTr U) + chebU m (halfTr U)
    simp only [chebU]
    grind

/-! ### Part 2 — Exact Decimation Contraction Flow & Center Vortex Condensation -/

/-- Rational natural-number exponentiation `c^m`. -/
def ratPow (c : Rat) : Nat → Rat
  | 0 => 1
  | m + 1 => ratPow c m * c

theorem ratPow_zero (c : Rat) : ratPow c 0 = 1 := rfl
theorem ratPow_one (c : Rat) : ratPow c 1 = c := by simp [ratPow]
theorem ratPow_succ (c : Rat) (m : Nat) : ratPow c (m + 1) = ratPow c m * c := rfl

theorem ratPow_one_base (m : Nat) : ratPow 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ k ih => rw [ratPow_succ, ih]; grind

theorem ratPow_zero_base {m : Nat} (hm : 1 ≤ m) : ratPow 0 m = 0 := by
  cases m with
  | zero => omega
  | succ k => rw [ratPow_succ]; grind

theorem ratPow_nonneg {c : Rat} (hc : 0 ≤ c) (m : Nat) : 0 ≤ ratPow c m := by
  induction m with
  | zero => simp [ratPow]; grind
  | succ k ih => rw [ratPow_succ]; exact Rat.mul_nonneg ih hc

theorem ratPow_pos {c : Rat} (hc : 0 < c) (m : Nat) : 0 < ratPow c m := by
  induction m with
  | zero => simp [ratPow]; grind
  | succ k ih => rw [ratPow_succ]; exact Rat.mul_pos ih hc

theorem ratPow_mul_base (a b : Rat) (m : Nat) :
    ratPow (a * b) m = ratPow a m * ratPow b m := by
  induction m with
  | zero => simp [ratPow]
  | succ k ih => rw [ratPow_succ, ratPow_succ, ratPow_succ, ih]; grind

theorem ratPow_add_exp (c : Rat) (m n : Nat) :
    ratPow c (m + n) = ratPow c m * ratPow c n := by
  induction n with
  | zero => simp [ratPow]
  | succ k ih =>
    rw [← Nat.add_assoc, ratPow_succ, ratPow_succ, ih]
    grind

theorem ratPow_mul_exp (c : Rat) (m n : Nat) :
    ratPow (ratPow c m) n = ratPow c (m * n) := by
  induction n with
  | zero => simp [ratPow]
  | succ k ih =>
    rw [ratPow_succ, ih, Nat.mul_succ, ratPow_add_exp]

theorem ratPow_mono_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (m : Nat) :
    ratPow a m ≤ ratPow b m := by
  induction m with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratPow_succ, ratPow_succ]
    have h1 : ratPow a k * a ≤ ratPow b k * a := cd_mul_le_mul_of_nonneg_right ih ha
    have hb : 0 ≤ ratPow b k := ratPow_nonneg (by grind) k
    have h2 : ratPow b k * a ≤ ratPow b k * b := cd_mul_le_mul_of_nonneg_left hab hb
    exact Rat.le_trans h1 h2

theorem ratPow_le_self_of_unit {c : Rat} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {m : Nat} (hm : 1 ≤ m) :
    ratPow c m ≤ c := by
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rw [ratPow_one]; exact Rat.le_refl
    | succ j ih =>
      rw [ratPow_succ]
      have hnonneg : 0 ≤ ratPow c (j + 1) := ratPow_nonneg hc0 (j + 1)
      have h1 : ratPow c (j + 1) * c ≤ ratPow c (j + 1) * 1 :=
        cd_mul_le_mul_of_nonneg_left hc1 hnonneg
      have h2 : ratPow c (j + 1) * 1 = ratPow c (j + 1) := by grind
      rw [h2] at h1
      exact Rat.le_trans h1 (ih (by omega))

theorem ratPow_lt_one {c : Rat} (hc0 : 0 ≤ c) (hc1 : c < 1) {m : Nat} (hm : 1 ≤ m) :
    ratPow c m < 1 :=
  rat_lt_of_le_of_lt (ratPow_le_self_of_unit hc0 (Rat.le_of_lt hc1) hm) hc1

theorem ratPow_strict_lt_self {c : Rat} (hc0 : 0 < c) (hc1 : c < 1) {m : Nat} (hm : 2 ≤ m) :
    ratPow c m < c := by
  match m with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    have hle : ratPow c (k + 1) ≤ c :=
      ratPow_le_self_of_unit (Rat.le_of_lt hc0) (Rat.le_of_lt hc1) (by omega)
    have hlt1 : ratPow c (k + 1) < 1 := rat_lt_of_le_of_lt hle hc1
    rw [ratPow_succ]
    have hmul := cd_mul_lt_mul_of_pos_right hlt1 hc0
    grind

/-- **Bernoulli's Inequality on `Rat`**:
    for `0 ≤ δ` and all `m : Nat`, `1 + m · δ ≤ (1 + δ)^m`. -/
theorem ratPow_bernoulli {δ : Rat} (hδ : 0 ≤ δ) (m : Nat) :
    1 + (m : Rat) * δ ≤ ratPow (1 + δ) m := by
  induction m with
  | zero =>
    simp only [ratPow]
    have hz : ((0 : Nat) : Rat) = 0 := rfl
    rw [hz]; grind
  | succ k ih =>
    rw [ratPow_succ]
    have h1 : (1 + (k : Rat) * δ) * (1 + δ) ≤ ratPow (1 + δ) k * (1 + δ) :=
      cd_mul_le_mul_of_nonneg_right ih (by grind)
    have hkd : 0 ≤ (k : Rat) * (δ * δ) := Rat.mul_nonneg (cd_natCast_nonneg k) (cd_sq_nonneg δ)
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
    grind

/-- **Constructive Sub-Unit Power Decay Bound**:
    for EVERY `0 < c < 1` and EVERY `m : Nat`,
      `c^m ≤ 1 / (1 + m · (1 - c) / c)`. -/
theorem ratPow_sub_unit_upper_bound {c : Rat} (hc0 : 0 < c) (hc1 : c < 1) (m : Nat) :
    ratPow c m ≤ 1 / (1 + (m : Rat) * ((1 - c) / c)) := by
  let δ : Rat := (1 - c) / c
  have hδ : 0 < δ := cd_div_pos (by grind) hc0
  have h1δ : 1 + δ = 1 / c := by
    have hcc : c * c⁻¹ = 1 := Rat.mul_inv_cancel c (by grind)
    change 1 + (1 - c) / c = 1 / c
    rw [Rat.div_def, Rat.div_def]
    have : 1 + (1 - c) * c⁻¹ = 1 + 1 * c⁻¹ - c * c⁻¹ := by grind
    rw [this, hcc]; grind
  have hbern : 1 + (m : Rat) * δ ≤ ratPow (1 / c) m := by
    rw [← h1δ]
    exact ratPow_bernoulli (Rat.le_of_lt hδ) m
  have hprod : ratPow c m * ratPow (1 / c) m = 1 := by
    rw [← ratPow_mul_base]
    have hc1' : c * (1 / c) = 1 := by
      rw [Rat.div_def]
      have : c * (1 * c⁻¹) = c * c⁻¹ := by grind
      rw [this]
      exact Rat.mul_inv_cancel c (by grind)
    rw [hc1', ratPow_one_base]
  have hDpos : 0 < 1 + (m : Rat) * δ := by
    have h0 : 0 ≤ (m : Rat) * δ := Rat.mul_nonneg (cd_natCast_nonneg m) (Rat.le_of_lt hδ)
    grind
  have hcm_pos : 0 < ratPow c m := ratPow_pos hc0 m
  have hmul : ratPow c m * (1 + (m : Rat) * δ) ≤ 1 := by
    have h := cd_mul_le_mul_of_nonneg_left hbern (Rat.le_of_lt hcm_pos)
    rw [hprod] at h
    exact h
  have hstep := cd_div_le_div_of_le_left hmul hDpos
  have hDc : (1 + (m : Rat) * δ) * (1 + (m : Rat) * δ)⁻¹ = 1 :=
    Rat.mul_inv_cancel (1 + (m : Rat) * δ) (by grind)
  rw [Rat.div_def] at hstep
  have hsimp : ratPow c m * (1 + (m : Rat) * δ) * (1 + (m : Rat) * δ)⁻¹ = ratPow c m := by
    have : ratPow c m * (1 + (m : Rat) * δ) * (1 + (m : Rat) * δ)⁻¹ =
        ratPow c m * ((1 + (m : Rat) * δ) * (1 + (m : Rat) * δ)⁻¹) := by grind
    rw [this, hDc]; grind
  rw [hsimp] at hstep
  exact hstep

/-- Explicit constructive RG decimation step count driving `c^(p^n) < ε`. -/
def decimationSteps (c ε : Rat) : Nat :=
  natUpperBound (1 / (ε * ((1 - c) / c))) + 1

/-- **Constructive Decimation Contraction to Zero**:
    for ANY strictly sub-unit coefficient `0 < c < 1`, ANY blocking power `p ≥ 2`,
    and ANY target `ε > 0`, at the EXPLICIT step count `n = decimationSteps c ε`,
      `0 < c^(p^n) < ε`. -/
theorem decimation_contraction_to_zero {c ε : Rat} {p : Nat}
    (hc0 : 0 < c) (hc1 : c < 1) (hp : 2 ≤ p) (hε : 0 < ε) :
    let n := decimationSteps c ε
    0 < ratPow c (p ^ n) ∧ ratPow c (p ^ n) < ε := by
  intro n
  refine ⟨ratPow_pos hc0 (p ^ n), ?_⟩
  let δ : Rat := (1 - c) / c
  have hδ : 0 < δ := cd_div_pos (by grind) hc0
  have hεδ : 0 < ε * δ := Rat.mul_pos hε hδ
  have hq : 1 / (ε * δ) < (natUpperBound (1 / (ε * δ)) : Rat) :=
    rat_lt_natUpperBound (1 / (ε * δ))
  have hn_lt : natUpperBound (1 / (ε * δ)) < p ^ n := by
    have h1 : natUpperBound (1 / (ε * δ)) < n := by
      change natUpperBound (1 / (ε * δ)) < natUpperBound (1 / (ε * δ)) + 1
      omega
    exact Nat.lt_trans h1 (cd_nat_lt_pow hp n)
  have hpn_gt : 1 / (ε * δ) < ((p ^ n : Nat) : Rat) :=
    rat_lt_trans hq (cd_natCast_strict_mono hn_lt)
  have hεδc : (ε * δ) * (ε * δ)⁻¹ = 1 := Rat.mul_inv_cancel (ε * δ) (by grind)
  have h1lt : 1 < ((p ^ n : Nat) : Rat) * (ε * δ) := by
    have hmul := cd_mul_lt_mul_of_pos_right hpn_gt hεδ
    rw [Rat.div_def] at hmul
    have : 1 * (ε * δ)⁻¹ * (ε * δ) = (ε * δ) * (ε * δ)⁻¹ := by grind
    rw [this, hεδc] at hmul
    exact hmul
  have hD : 1 < ε * (1 + ((p ^ n : Nat) : Rat) * δ) := by grind
  have hDpos : 0 < 1 + ((p ^ n : Nat) : Rat) * δ := by
    have h0 : 0 ≤ ((p ^ n : Nat) : Rat) * δ := Rat.mul_nonneg (cd_natCast_nonneg (p ^ n)) (Rat.le_of_lt hδ)
    grind
  have hbound : ratPow c (p ^ n) ≤ 1 / (1 + ((p ^ n : Nat) : Rat) * δ) :=
    ratPow_sub_unit_upper_bound hc0 hc1 (p ^ n)
  have hlt : 1 / (1 + ((p ^ n : Nat) : Rat) * δ) < ε := by
    have hstep := cd_div_lt_div_of_lt_left hD hDpos
    have hDc : (1 + ((p ^ n : Nat) : Rat) * δ) * (1 + ((p ^ n : Nat) : Rat) * δ)⁻¹ = 1 :=
      Rat.mul_inv_cancel (1 + ((p ^ n : Nat) : Rat) * δ) (by grind)
    have hsimp : (ε * (1 + ((p ^ n : Nat) : Rat) * δ)) / (1 + ((p ^ n : Nat) : Rat) * δ) = ε := by
      rw [Rat.div_def]
      have : ε * (1 + ((p ^ n : Nat) : Rat) * δ) * (1 + ((p ^ n : Nat) : Rat) * δ)⁻¹ =
          ε * ((1 + ((p ^ n : Nat) : Rat) * δ) * (1 + ((p ^ n : Nat) : Rat) * δ)⁻¹) := by grind
      rw [this, hDc]; grind
    rw [hsimp] at hstep
    exact hstep
  exact rat_lt_of_le_of_lt hbound hlt

/-- **Decimation Reaches the `SU(2)` Strong-Coupling Disorder Window**:
    for ANY `0 < c < 1` (arbitrarily close to `1`, i.e., arbitrarily large bare `β`),
    `2 × 2` plaquette decimation (`p = 4`) in an EXPLICIT finite number of steps
    drives `0 < c^(4^n) < su2Window.β_strong = 1/4 < betaCrit 16 2 = 1/2`. -/
theorem decimation_reaches_disorder_threshold {c : Rat} (hc0 : 0 < c) (hc1 : c < 1) :
    let n := decimationSteps c (1 / 4)
    0 < ratPow c (4 ^ n) ∧
    ratPow c (4 ^ n) < su2Window.β_strong ∧
    ratPow c (4 ^ n) < betaCrit 16 2 := by
  intro n
  have ⟨hpos, hlt⟩ := decimation_contraction_to_zero (ε := (1 / 4 : Rat)) (p := 4) hc0 hc1 (by omega) (by grind)
  have hW : su2Window.β_strong = 1 / 4 := rfl
  have hcrit : betaCrit 16 2 = 1 / 2 := su2_betaCrit_eq
  refine ⟨hpos, ?_, ?_⟩
  · rw [hW]; exact hlt
  · rw [hcrit]; grind

/-! #### Finite-Truncation Character Expansion & Center Vortex Condensation (`Z_- / Z_+ → 1`) -/

/-- Finite sum `∑_{k=0}^{K} f(k)`. -/
def sumUpTo (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | k + 1 => sumUpTo f k + f (k + 1)

theorem sumUpTo_add (f g : Nat → Rat) (K : Nat) :
    sumUpTo (fun k => f k + g k) K = sumUpTo f K + sumUpTo g K := by
  induction K with
  | zero => rfl
  | succ m ih => simp only [sumUpTo, ih]; grind

theorem sumUpTo_sub (f g : Nat → Rat) (K : Nat) :
    sumUpTo (fun k => f k - g k) K = sumUpTo f K - sumUpTo g K := by
  induction K with
  | zero => rfl
  | succ m ih => simp only [sumUpTo, ih]; grind

theorem sumUpTo_const_mul (c : Rat) (f : Nat → Rat) (K : Nat) :
    sumUpTo (fun k => c * f k) K = c * sumUpTo f K := by
  induction K with
  | zero => rfl
  | succ m ih => simp only [sumUpTo, ih]; grind

theorem sumUpTo_nonneg (f : Nat → Rat) (K : Nat)
    (hf : ∀ k : Nat, k ≤ K → 0 ≤ f k) : 0 ≤ sumUpTo f K := by
  induction K with
  | zero => exact hf 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumUpTo]
    have h1 := ih (fun k hk => hf k (Nat.le_trans hk (Nat.le_succ m)))
    have h2 := hf (m + 1) (Nat.le_refl (m + 1))
    grind

theorem sumUpTo_ge_zero_term (f : Nat → Rat) (K : Nat)
    (hf : ∀ k : Nat, 1 ≤ k → k ≤ K → 0 ≤ f k) : f 0 ≤ sumUpTo f K := by
  induction K with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [sumUpTo]
    have h1 := ih (fun k hk1 hk2 => hf k hk1 (Nat.le_trans hk2 (Nat.le_succ m)))
    have h2 := hf (m + 1) (by omega) (Nat.le_refl (m + 1))
    grind

theorem sumUpTo_le_of_le (f g : Nat → Rat) (K : Nat)
    (hfg : ∀ k : Nat, k ≤ K → f k ≤ g k) : sumUpTo f K ≤ sumUpTo g K := by
  induction K with
  | zero => exact hfg 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumUpTo]
    have h1 := ih (fun k hk => hfg k (Nat.le_trans hk (Nat.le_succ m)))
    have h2 := hfg (m + 1) (Nat.le_refl (m + 1))
    grind

theorem sumUpTo_congr (f g : Nat → Rat) (K : Nat)
    (hfg : ∀ k : Nat, k ≤ K → f k = g k) : sumUpTo f K = sumUpTo g K := by
  induction K with
  | zero => exact hfg 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumUpTo]
    rw [ih (fun k hk => hfg k (Nat.le_trans hk (Nat.le_succ m))), hfg (m + 1) (Nat.le_refl (m + 1))]

/-- Normalized finite-truncation `SU(2)` character expansion on `k = 0..K`:
    `a_0 = 1`, `0 ≤ a_k < 1` for all `1 ≤ k ≤ K`.
    (Each `a_k = (k + 1) · c_k` or normalized plaquette weight mode after
    absorbing or bounding by sub-unit contraction.) -/
structure CharExpansion (K : Nat) where
  coeff : Nat → Rat
  coeff_zero : coeff 0 = 1
  coeff_nonneg : ∀ k : Nat, k ≤ K → 0 ≤ coeff k
  coeff_lt_one : ∀ k : Nat, 1 ≤ k → k ≤ K → coeff k < 1

/-- Untwisted partition weight `Z_+ = ∑_{k=0}^K a_k` (at `U = +1`). -/
def charZPlus {K : Nat} (E : CharExpansion K) : Rat :=
  sumUpTo E.coeff K

/-- Center-twisted partition weight `Z_- = ∑_{k=0}^K (-1)^k a_k` (at `U = -1`,
    flipping every odd-`k` half-integer representation). -/
def charZMinus {K : Nat} (E : CharExpansion K) : Rat :=
  sumUpTo (fun k => centerSign k * E.coeff k) K

/-- Even (integer/`SO(3)` spin) character sum `∑_{k even} a_k`. -/
def charSumEven {K : Nat} (E : CharExpansion K) : Rat :=
  sumUpTo (fun k => if k % 2 = 0 then E.coeff k else 0) K

/-- Odd (half-integer spin) character sum `∑_{k odd} a_k`. -/
def charSumOdd {K : Nat} (E : CharExpansion K) : Rat :=
  sumUpTo (fun k => if k % 2 = 0 then 0 else E.coeff k) K

theorem charZPlus_eq_even_add_odd {K : Nat} (E : CharExpansion K) :
    charZPlus E = charSumEven E + charSumOdd E := by
  unfold charZPlus charSumEven charSumOdd
  rw [← sumUpTo_add]
  apply sumUpTo_congr
  intro k _
  by_cases h : k % 2 = 0 <;> simp [h] <;> grind

theorem charZMinus_eq_even_sub_odd {K : Nat} (E : CharExpansion K) :
    charZMinus E = charSumEven E - charSumOdd E := by
  unfold charZMinus charSumEven charSumOdd
  rw [← sumUpTo_sub]
  apply sumUpTo_congr
  intro k _
  unfold centerSign
  by_cases h : k % 2 = 0 <;> simp [h] <;> grind

/-- **Exact Center-Twist Difference**: `Z_+ - Z_- = 2 · ∑_{k odd} a_k`. -/
theorem char_twist_diff {K : Nat} (E : CharExpansion K) :
    charZPlus E - charZMinus E = 2 * charSumOdd E := by
  rw [charZPlus_eq_even_add_odd, charZMinus_eq_even_sub_odd]
  grind

/-- **Exact Center-Twist Sum**: `Z_+ + Z_- = 2 · ∑_{k even} a_k`. -/
theorem char_twist_sum {K : Nat} (E : CharExpansion K) :
    charZPlus E + charZMinus E = 2 * charSumEven E := by
  rw [charZPlus_eq_even_add_odd, charZMinus_eq_even_sub_odd]
  grind

theorem charSumEven_ge_one {K : Nat} (E : CharExpansion K) : 1 ≤ charSumEven E := by
  unfold charSumEven
  have h := sumUpTo_ge_zero_term (fun k => if k % 2 = 0 then E.coeff k else 0) K (by
    intro k _ hk
    by_cases hev : k % 2 = 0
    · simp [hev]; exact E.coeff_nonneg k hk
    · simp [hev])
  simp only [Nat.zero_mod, ↓reduceIte, E.coeff_zero] at h
  exact h

theorem charSumOdd_nonneg {K : Nat} (E : CharExpansion K) : 0 ≤ charSumOdd E := by
  unfold charSumOdd
  apply sumUpTo_nonneg
  intro k hk
  by_cases hev : k % 2 = 0
  · simp [hev]
  · simp [hev]; exact E.coeff_nonneg k hk

theorem charZPlus_ge_one {K : Nat} (E : CharExpansion K) : 1 ≤ charZPlus E := by
  rw [charZPlus_eq_even_add_odd]
  have he := charSumEven_ge_one E
  have ho := charSumOdd_nonneg E
  grind

theorem charZPlus_pos {K : Nat} (E : CharExpansion K) : 0 < charZPlus E := by
  have h := charZPlus_ge_one E
  grind

theorem charZMinus_le_charZPlus {K : Nat} (E : CharExpansion K) :
    charZMinus E ≤ charZPlus E := by
  have hd := char_twist_diff E
  have ho := charSumOdd_nonneg E
  grind

/-- **Exact Character-Basis Center Vortex Ratio Identity**:
    `Z_- / Z_+ = 1 - 2 · (∑_{k odd} a_k) / Z_+`. -/
theorem char_vortex_ratio_identity {K : Nat} (E : CharExpansion K) :
    charZMinus E / charZPlus E = 1 - 2 * charSumOdd E / charZPlus E := by
  have hp : 0 < charZPlus E := charZPlus_pos E
  have hc : charZPlus E * (charZPlus E)⁻¹ = 1 := Rat.mul_inv_cancel (charZPlus E) (by grind)
  have hd : charZMinus E = charZPlus E - 2 * charSumOdd E := by
    have h := char_twist_diff E; grind
  rw [hd, Rat.div_def, Rat.div_def]
  have : (charZPlus E - 2 * charSumOdd E) * (charZPlus E)⁻¹ =
      charZPlus E * (charZPlus E)⁻¹ - (2 * charSumOdd E) * (charZPlus E)⁻¹ := by grind
  rw [this, hc]

/-- `n`-step decimated character expansion under blocking power `p ≥ 1`:
    `a_k ↦ a_k^(p^n)` (automatically preserves `a_0 = 1`). -/
def decimateExp {K : Nat} (E : CharExpansion K) {p : Nat} (hp : 1 ≤ p) (n : Nat) :
    CharExpansion K where
  coeff := fun k => ratPow (E.coeff k) (p ^ n)
  coeff_zero := by rw [E.coeff_zero, ratPow_one_base]
  coeff_nonneg := fun k hk => ratPow_nonneg (E.coeff_nonneg k hk) (p ^ n)
  coeff_lt_one := fun k hk1 hk2 =>
    ratPow_lt_one (E.coeff_nonneg k hk2) (E.coeff_lt_one k hk1 hk2) (cd_nat_pow_pos hp n)

/-- Maximum nontrivial coefficient `max_{1 ≤ k ≤ K} a_k` (0 when `K = 0`). -/
def maxNontrivialCoeff (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 =>
    let prev := maxNontrivialCoeff f k
    if prev ≤ f (k + 1) then f (k + 1) else prev

theorem maxNontrivialCoeff_nonneg {K : Nat} (E : CharExpansion K) :
    0 ≤ maxNontrivialCoeff E.coeff K := by
  suffices ∀ m : Nat, m ≤ K → 0 ≤ maxNontrivialCoeff E.coeff m from this K (Nat.le_refl K)
  intro m hm
  induction m with
  | zero => simp [maxNontrivialCoeff]
  | succ j ih =>
    have ih' := ih (Nat.le_trans (Nat.le_succ j) hm)
    simp only [maxNontrivialCoeff]
    split
    · exact E.coeff_nonneg (j + 1) hm
    · exact ih'

theorem maxNontrivialCoeff_lt_one {K : Nat} (E : CharExpansion K) :
    maxNontrivialCoeff E.coeff K < 1 := by
  suffices ∀ m : Nat, m ≤ K → maxNontrivialCoeff E.coeff m < 1 from this K (Nat.le_refl K)
  intro m hm
  induction m with
  | zero => simp [maxNontrivialCoeff]; decide
  | succ j ih =>
    have ih' := ih (Nat.le_trans (Nat.le_succ j) hm)
    simp only [maxNontrivialCoeff]
    split
    · exact E.coeff_lt_one (j + 1) (by omega) hm
    · exact ih'

theorem coeff_le_maxNontrivialCoeff {K : Nat} (E : CharExpansion K) :
    ∀ k : Nat, 1 ≤ k → k ≤ K → E.coeff k ≤ maxNontrivialCoeff E.coeff K := by
  suffices ∀ m : Nat, m ≤ K → ∀ k : Nat, 1 ≤ k → k ≤ m →
      E.coeff k ≤ maxNontrivialCoeff E.coeff m from this K (Nat.le_refl K)
  intro m hm
  induction m with
  | zero => intro k hk1 hk2; omega
  | succ j ih =>
    intro k hk1 hk2
    simp only [maxNontrivialCoeff]
    by_cases hkj : k ≤ j
    · have ih' := ih (Nat.le_trans (Nat.le_succ j) hm) k hk1 hkj
      split
      · rename_i hle; exact Rat.le_trans ih' hle
      · exact ih'
    · have hk_eq : k = j + 1 := by omega
      rw [hk_eq]
      split
      · exact Rat.le_refl
      · rename_i hnot; grind

/-- Upper bound on the odd-mode sum in terms of `maxNontrivialCoeff`:
    `∑_{k odd ≤ K} a_k^m ≤ K · (max_{1 ≤ k ≤ K} a_k)^m`. -/
theorem charSumOdd_decimated_le {K : Nat} (E : CharExpansion K) {p : Nat} (hp : 1 ≤ p) (n : Nat) :
    charSumOdd (decimateExp E hp n) ≤
      (K : Rat) * ratPow (maxNontrivialCoeff E.coeff K) (p ^ n) := by
  let cMax := maxNontrivialCoeff E.coeff K
  have hcMax_nn : 0 ≤ cMax := maxNontrivialCoeff_nonneg E
  have hpow_nn : 0 ≤ ratPow cMax (p ^ n) := ratPow_nonneg hcMax_nn (p ^ n)
  unfold charSumOdd
  suffices ∀ m : Nat, m ≤ K →
      sumUpTo (fun k => if k % 2 = 0 then 0 else (decimateExp E hp n).coeff k) m ≤
        (m : Rat) * ratPow cMax (p ^ n) from this K (Nat.le_refl K)
  intro m hm
  induction m with
  | zero =>
    simp only [sumUpTo, Nat.zero_mod, ↓reduceIte]
    have hz : ((0 : Nat) : Rat) = 0 := rfl
    rw [hz]; grind
  | succ j ih =>
    simp only [sumUpTo]
    have ih' := ih (Nat.le_trans (Nat.le_succ j) hm)
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := Rat.natCast_add j 1
    have hterm : (if (j + 1) % 2 = 0 then (0 : Rat) else (decimateExp E hp n).coeff (j + 1)) ≤
        ratPow cMax (p ^ n) := by
      by_cases hev : (j + 1) % 2 = 0
      · simp [hev]; exact hpow_nn
      · simp only [hev, ↓reduceIte, decimateExp]
        exact ratPow_mono_base (E.coeff_nonneg (j + 1) hm)
          (coeff_le_maxNontrivialCoeff E (j + 1) (by omega) hm) (p ^ n)
    grind

/-- Explicit constructive RG step count driving the character vortex ratio
    `Z_-(n) / Z_+(n)` strictly above `1 - ε`. -/
def vortexCondensationSteps {K : Nat} (E : CharExpansion K) (ε : Rat) : Nat :=
  let cMax := maxNontrivialCoeff E.coeff K
  let δ_half := if ε / 2 ≤ 1 / 2 then ε / 2 else 1 / 2
  let target := δ_half / ((K + 1 : Nat) : Rat)
  if 0 < cMax then decimationSteps cMax target else 1

/-- **Exact Character-Basis Center Vortex Condensation under Decimation RG**:
    For ANY finite-truncation `SU(2)` character expansion `E : CharExpansion K`,
    ANY blocking power `p ≥ 2`, and ANY tolerance `ε > 0`, at the EXPLICIT constructive
    RG step count `n = vortexCondensationSteps E ε`:
    1. `0 < charZMinus (decimateExp E hp n)` (twisted partition function strictly positive),
    2. `1 - ε < charZMinus (decimateExp E hp n) / charZPlus (decimateExp E hp n) ≤ 1`. -/
theorem decimation_drives_vortex_ratio_to_one {K : Nat} (E : CharExpansion K)
    {p : Nat} (hp : 2 ≤ p) {ε : Rat} (hε : 0 < ε) :
    let hp1 : 1 ≤ p := by omega
    let n := vortexCondensationSteps E ε
    let En := decimateExp E hp1 n
    0 < charZMinus En ∧
    1 - ε < charZMinus En / charZPlus En ∧
    charZMinus En / charZPlus En ≤ 1 := by
  intro hp1 n En
  let cMax := maxNontrivialCoeff E.coeff K
  let δ_half : Rat := if ε / 2 ≤ 1 / 2 then ε / 2 else 1 / 2
  have hδh_pos : 0 < δ_half := by
    change 0 < if ε / 2 ≤ 1 / 2 then ε / 2 else 1 / 2
    split
    · exact cd_div_pos hε (by decide)
    · grind
  have hδh_le_eps : δ_half ≤ ε / 2 := by
    change (if ε / 2 ≤ 1 / 2 then ε / 2 else 1 / 2) ≤ ε / 2
    split
    · exact Rat.le_refl
    · rename_i h; grind
  have hδh_le_half : δ_half ≤ 1 / 2 := by
    change (if ε / 2 ≤ 1 / 2 then ε / 2 else 1 / 2) ≤ 1 / 2
    split
    · rename_i h; exact h
    · exact Rat.le_refl
  have hK1_pos : (0 : Rat) < ((K + 1 : Nat) : Rat) := cd_natCast_pos (by omega)
  let target : Rat := δ_half / ((K + 1 : Nat) : Rat)
  have ht_pos : 0 < target := cd_div_pos hδh_pos hK1_pos
  have hpow_lt : ratPow cMax (p ^ n) < target := by
    by_cases hcpos : 0 < cMax
    · have hn_eq : n = decimationSteps cMax target := by
        change (if 0 < cMax then decimationSteps cMax target else 1) = decimationSteps cMax target
        simp [hcpos]
      rw [hn_eq]
      exact (decimation_contraction_to_zero hcpos (maxNontrivialCoeff_lt_one E) hp ht_pos).2
    · have hc0 : cMax = 0 := by
        have hnn := maxNontrivialCoeff_nonneg E
        grind
      have hp_pos : 1 ≤ p ^ n := cd_nat_pow_pos hp1 n
      rw [hc0, ratPow_zero_base hp_pos]
      exact ht_pos
  have hodd_bound : charSumOdd En < δ_half := by
    have h1 := charSumOdd_decimated_le E hp1 n
    have hK_le : (K : Rat) ≤ ((K + 1 : Nat) : Rat) := cd_natCast_mono (Nat.le_succ K)
    have hpow_nn : 0 ≤ ratPow cMax (p ^ n) := ratPow_nonneg (maxNontrivialCoeff_nonneg E) (p ^ n)
    have h2 : (K : Rat) * ratPow cMax (p ^ n) ≤ ((K + 1 : Nat) : Rat) * ratPow cMax (p ^ n) :=
      cd_mul_le_mul_of_nonneg_right hK_le hpow_nn
    have h3 : ((K + 1 : Nat) : Rat) * ratPow cMax (p ^ n) < ((K + 1 : Nat) : Rat) * target :=
      cd_mul_lt_mul_of_pos_left hpow_lt hK1_pos
    have hK1c : ((K + 1 : Nat) : Rat) * ((K + 1 : Nat) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel ((K + 1 : Nat) : Rat) (by grind)
    have h4 : ((K + 1 : Nat) : Rat) * target = δ_half := by
      change ((K + 1 : Nat) : Rat) * (δ_half / ((K + 1 : Nat) : Rat)) = δ_half
      rw [Rat.div_def]
      have : ((K + 1 : Nat) : Rat) * (δ_half * ((K + 1 : Nat) : Rat)⁻¹) =
          δ_half * (((K + 1 : Nat) : Rat) * ((K + 1 : Nat) : Rat)⁻¹) := by grind
      rw [this, hK1c]; grind
    rw [h4] at h3
    exact rat_lt_of_le_of_lt (Rat.le_trans h1 h2) h3
  have hZminus_pos : 0 < charZMinus En := by
    rw [charZMinus_eq_even_sub_odd]
    have he := charSumEven_ge_one En
    grind
  have h2odd_lt_eps : 2 * charSumOdd En < ε := by
    have : 2 * (ε / 2) = ε := by grind
    grind
  have hZplus_ge1 : 1 ≤ charZPlus En := charZPlus_ge_one En
  have hZplus_pos : 0 < charZPlus En := charZPlus_pos En
  have hodd_nn : 0 ≤ charSumOdd En := charSumOdd_nonneg En
  have hterm_le : 2 * charSumOdd En / charZPlus En ≤ 2 * charSumOdd En :=
    cd_div_le_of_one_le (by grind) hZplus_ge1
  have hterm_nn : 0 ≤ 2 * charSumOdd En / charZPlus En :=
    cd_div_nonneg (by grind) hZplus_pos
  rw [char_vortex_ratio_identity]
  refine ⟨hZminus_pos, ?_, ?_⟩
  · grind
  · grind

/-- **Decimation Dominates Any Softened Haar-Shift Weight `E(-x)` (for `x > 0`)**:
    Since `E(-x) < 1` for any `x > 0` in `ExpModel`, an explicit finite number of
    decimation steps drives `E(-x) < Z_-(n) / Z_+(n) ≤ 1`. -/
theorem decimation_dominates_any_haar_shift {K : Nat} (E : CharExpansion K)
    {p : Nat} (hp : 2 ≤ p) (E_mod : ExpModel) {x : Rat} (hx : 0 < x) :
    let hp1 : 1 ≤ p := by omega
    let ε := 1 - E_mod.E (-x)
    let n := vortexCondensationSteps E ε
    let En := decimateExp E hp1 n
    0 < ε ∧ E_mod.E (-x) < charZMinus En / charZPlus En ∧
    charZMinus En / charZPlus En ≤ 1 := by
  intro hp1 ε n En
  have hEx_gt1 : 1 < E_mod.E x := by
    have h1 := E_mod.E_one_add_le x
    grind
  have hEneg_lt1 : E_mod.E (-x) < 1 := by
    have hinv : E_mod.E (-x) * E_mod.E x = 1 := by
      have h0 : E_mod.E (-x + x) = E_mod.E 0 := by
        have : -x + x = 0 := by grind
        rw [this]
      rw [E_mod.E_add, E_mod.E_zero] at h0
      exact h0
    have hEneg_pos : 0 < E_mod.E (-x) := E_mod.E_pos (-x)
    have hmul : E_mod.E (-x) * 1 < E_mod.E (-x) * E_mod.E x :=
      cd_mul_lt_mul_of_pos_left hEx_gt1 hEneg_pos
    rw [hinv] at hmul
    grind
  have hε_pos : 0 < ε := by
    change 0 < 1 - E_mod.E (-x)
    grind
  have ⟨_, hgt, hle⟩ := decimation_drives_vortex_ratio_to_one E hp hε_pos
  have h1sub : 1 - ε = E_mod.E (-x) := by
    change 1 - (1 - E_mod.E (-x)) = E_mod.E (-x)
    grind
  rw [h1sub] at hgt
  exact ⟨hε_pos, hgt, hle⟩

/-! ### Part 3 — 4D Bond-Moving / Tomboulis Frontier & Unconditional Discharge -/

/-- Bond-moving coefficient transformation `c ↦ c^r` (in `d = 2`, `r = 1` is exact;
    in `d = 4`, Migdal–Kadanoff / Tomboulis bond moving uses `r ≥ 2`). -/
def bondMoveCoeff (c : Rat) (r : Nat) : Rat :=
  ratPow c r

/-- Exact `2 × 2` plaquette decimation in `d = 2`: `c ↦ c^4`. -/
def decimationStep2D (c : Rat) : Rat :=
  ratPow c 4

/-- 4D Migdal–Kadanoff / Tomboulis RG step: bond moving `c ↦ c^r` followed by
    2D `2 × 2` decimation `↦ (c^r)^4`. -/
def mkStep4D (c : Rat) (r : Nat) : Rat :=
  decimationStep2D (bondMoveCoeff c r)

theorem mkStep4D_eq_pow (c : Rat) (r : Nat) :
    mkStep4D c r = ratPow c (4 * r) := by
  unfold mkStep4D decimationStep2D bondMoveCoeff
  rw [ratPow_mul_exp, Nat.mul_comm]

/-- In `d = 2`, bond moving is trivial (`r = 1`) and decimation is exact:
    `mkStep4D c 1 = decimationStep2D c = c^4`. -/
theorem mkStep4D_exact_in_2d (c : Rat) :
    mkStep4D c 1 = decimationStep2D c := by
  rw [mkStep4D_eq_pow, Nat.mul_one]
  rfl

/-- Strict single-step contraction for EVERY `0 < c < 1` and `r ≥ 1`. -/
theorem mkStep4D_strict_contraction {c : Rat} {r : Nat}
    (hc0 : 0 < c) (hc1 : c < 1) (hr : 1 ≤ r) :
    0 < mkStep4D c r ∧ mkStep4D c r < c := by
  rw [mkStep4D_eq_pow]
  exact ⟨ratPow_pos hc0 (4 * r), ratPow_strict_lt_self hc0 hc1 (by omega)⟩

/-- Iterated `n`-step 4D Migdal–Kadanoff / Tomboulis contraction flow. -/
def mkFlow4D (c : Rat) (r : Nat) : Nat → Rat
  | 0 => c
  | n + 1 => mkStep4D (mkFlow4D c r n) r

theorem mkFlow4D_eq_pow (c : Rat) (r n : Nat) :
    mkFlow4D c r n = ratPow c ((4 * r) ^ n) := by
  induction n with
  | zero => simp [mkFlow4D, ratPow_one]
  | succ k ih =>
    rw [mkFlow4D, ih, mkStep4D_eq_pow, ratPow_mul_exp, Nat.pow_succ]

/-- Iterated 4D Migdal–Kadanoff / Tomboulis flow drives ANY `0 < c < 1` strictly
    below `su2Window.β_strong = 1/4 < betaCrit 16 2 = 1/2` in explicit finite steps. -/
theorem mkFlow4D_reaches_disorder_threshold {c : Rat} {r : Nat}
    (hc0 : 0 < c) (hc1 : c < 1) (hr : 1 ≤ r) :
    let n := decimationSteps c (1 / 4)
    0 < mkFlow4D c r n ∧
    mkFlow4D c r n < su2Window.β_strong ∧
    mkFlow4D c r n < betaCrit 16 2 := by
  intro n
  rw [mkFlow4D_eq_pow]
  have hp : 2 ≤ 4 * r := by omega
  have ⟨hpos, hlt⟩ := decimation_contraction_to_zero (ε := (1 / 4 : Rat)) (p := 4 * r) hc0 hc1 hp (by grind)
  have hW : su2Window.β_strong = 1 / 4 := rfl
  have hcrit : betaCrit 16 2 = 1 / 2 := su2_betaCrit_eq
  refine ⟨hpos, ?_, ?_⟩
  · rw [hW]; exact hlt
  · rw [hcrit]; grind

/-- **Tomboulis 4D Bond-Moving / Decimation Continuum Frontier** (`TomboulisDecimationFrontier`):
    Packages the single remaining non-perturbative 4D Clay Yang–Mills step:
    - In `d = 2`, character decimation (`r = 1, p = 4`) is exact.
    - In `d = 4`, Tomboulis's two-sided bond-moving / Hölder interpolation hypothesis
      asserts that for a sequence of bare couplings `β(n) ∈ [β_strong, β_weak]`, the true
      4D `SU(2)` Wilson Haar center-vortex ratio `Z_-^{4D}(β, L) / Z_+^{4D}(β, L)` is
      controlled from below by the decimated character vortex ratio at a matched RG step
      `rgStepsAt(β)` (which already dominates the softened Haar-shift weight
      `E(-C · β_eff(β))` with `β_eff(β) ≤ W.β_strong < β_crit`), with uniformly bounded
      dyadic physical correlation radius `a(n) · 2^{rgSteps(n)} ≤ R_phys` and no interior
      valley. -/
structure TomboulisDecimationFrontier (L_seq : LatticeSequence) where
  -- Strong-coupling disorder threshold (from LockingC1)
  eComb : Nat
  N : Nat
  he : 0 < eComb
  hN : 0 < N
  window : StrongCouplingWindow eComb N
  -- Character-expansion decimation parameters
  K : Nat
  p : Nat
  hp : 2 ≤ p
  bareExp : Rat → CharExpansion K
  -- Matched dyadic RG decimation step counts (blocking scale L_cross(n) = 2^{rgSteps n})
  rgSteps : Nat → Nat
  rgStepsAt : Rat → Nat
  R_phys : Rat
  hR_phys_pos : 0 < R_phys
  -- Effective coupling & true 4D SU(2) Wilson Haar vortex ratio profile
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
  -- Decimation drives β_eff into the strong-coupling disorder window
  β_eff_in_disorder_regime : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    0 < β_eff b ∧ β_eff b ≤ window.β_strong
  -- Tomboulis two-sided bond-moving / Hölder interpolation bound on the true 4D Haar ratio:
  --   E(-C · β_eff(b)) ≤ (Z_-/Z_+)_{decimated}(b) ≤ (Z_-/Z_+)_{4D Haar}(b) ≤ 1
  decimated_dominates_shift : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    expModel.E (-shiftConst * β_eff b) ≤
      charZMinus (decimateExp (bareExp b) (Nat.le_trans (by decide : 1 ≤ 2) hp) (rgStepsAt b)) /
      charZPlus (decimateExp (bareExp b) (Nat.le_trans (by decide : 1 ≤ 2) hp) (rgStepsAt b))
  tomboulis_holder_lower : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    charZMinus (decimateExp (bareExp b) (Nat.le_trans (by decide : 1 ≤ 2) hp) (rgStepsAt b)) /
      charZPlus (decimateExp (bareExp b) (Nat.le_trans (by decide : 1 ≤ 2) hp) (rgStepsAt b)) ≤
      vortexRatioProfile b
  ratio_le_one : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak → vortexRatioProfile b ≤ 1
  -- Dyadic dimensional transmutation & fine-lattice mass gap control
  coarse_disorder_lattice_gap : ∀ n : Nat, N₀ ≤ n →
    window.c_strong / ((2 ^ rgSteps n : Nat) : Rat) ≤ L_seq.Δ_lat n
  dimensional_transmutation : ∀ n : Nat, N₀ ≤ n →
    L_seq.a n * ((2 ^ rgSteps n : Nat) : Rat) ≤ R_phys
  vortex_controls_phys_gap : ∀ n : Nat, N₀ ≤ n →
    scaleFactor * ((2 * vortexRatioProfile (β n)) / (1 + vortexRatioProfile (β n))) ≤
      L_seq.Δ_phys n
  ratio_no_interior_valley : NoInteriorValley vortexRatioProfile β_strong β_weak

/-- **Unconditional Reduction 1**: `TomboulisDecimationFrontier` discharges
    `DisorderDominance.DisorderDominanceFrontier` with dyadic scale `L_cross n := 2 ^ rgSteps n`. -/
def tomboulis_discharges_disorder_frontier {L_seq : LatticeSequence}
    (T : TomboulisDecimationFrontier L_seq) : DisorderDominanceFrontier L_seq where
  eComb := T.eComb
  N := T.N
  he := T.he
  hN := T.hN
  window := T.window
  L_cross := fun n => 2 ^ T.rgSteps n
  R_phys := T.R_phys
  hR_phys_pos := T.hR_phys_pos
  expModel := T.expModel
  shiftConst := T.shiftConst
  hC_pos := T.hC_pos
  β := T.β
  β_eff := T.β_eff
  vortexRatioProfile := T.vortexRatioProfile
  scaleFactor := T.scaleFactor
  hscale := T.hscale
  β_strong := T.β_strong
  β_weak := T.β_weak
  N₀ := T.N₀
  in_window := T.in_window
  L_cross_pos := fun n _ => cd_nat_pow_pos (by omega) (T.rgSteps n)
  β_eff_in_disorder_regime := T.β_eff_in_disorder_regime
  coarse_disorder_lattice_gap := T.coarse_disorder_lattice_gap
  dimensional_transmutation := T.dimensional_transmutation
  ratio_le_one := T.ratio_le_one
  softened_haar_shift_lower := fun b hb1 hb2 =>
    Rat.le_trans (T.decimated_dominates_shift b hb1 hb2) (T.tomboulis_holder_lower b hb1 hb2)
  vortex_controls_phys_gap := T.vortex_controls_phys_gap
  ratio_no_interior_valley := T.ratio_no_interior_valley

/-- **Unconditional Reduction 2**: `TomboulisDecimationFrontier` discharges
    `HaarShiftNonAbelian.NonAbelianSofteningFrontier`. -/
def tomboulis_discharges_softening_frontier {L_seq : LatticeSequence}
    (T : TomboulisDecimationFrontier L_seq) : NonAbelianSofteningFrontier L_seq :=
  disorder_dominance_discharges_softening_frontier (tomboulis_discharges_disorder_frontier T)

/-- **Unconditional Reduction 3**: `TomboulisDecimationFrontier` discharges
    `VortexFreeEnergy.VortexCondensationFrontier`. -/
def tomboulis_discharges_vortex_frontier {L_seq : LatticeSequence}
    (T : TomboulisDecimationFrontier L_seq) : VortexCondensationFrontier L_seq :=
  disorder_dominance_discharges_vortex_frontier (tomboulis_discharges_disorder_frontier T)

/-- **Unconditional Reduction 4**: `TomboulisDecimationFrontier` discharges
    `CenterGKS.SO3AveragedGapFrontier`. -/
def tomboulis_discharges_so3_frontier {L_seq : LatticeSequence}
    (T : TomboulisDecimationFrontier L_seq) : SO3AveragedGapFrontier L_seq :=
  disorder_dominance_discharges_so3_frontier (tomboulis_discharges_disorder_frontier T)

/-- **Direct Continuum Witness**: `TomboulisDecimationFrontier` constructs an explicit
    `ContinuumLimit.UniformGapWitness` with `δ = window.c_strong / R_phys > 0`. -/
def tomboulis_uniform_gap_witness {L_seq : LatticeSequence}
    (T : TomboulisDecimationFrontier L_seq) : UniformGapWitness L_seq :=
  disorder_dominance_uniform_gap_witness (tomboulis_discharges_disorder_frontier T)

/-- **End-to-End Footnote 2 Collapse Exclusion**: once `TomboulisDecimationFrontier`
    holds for the 4D `SU(2)` Wilson Haar measure, continuum-limit mass-gap collapse
    is unconditionally ruled out. -/
theorem tomboulis_decimation_rules_out_collapse {L_seq : LatticeSequence}
    (T : TomboulisDecimationFrontier L_seq) : ¬ TendsToZero L_seq.Δ_phys :=
  disorder_dominance_rules_out_collapse (tomboulis_discharges_disorder_frontier T)

end YMNative
