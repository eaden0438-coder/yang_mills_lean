/-
  YMNative/ContinuumLimit.lean
  Constructive (Bishop / Martin-Löf) native formalization of the Yang–Mills
  a > 0 vs. a = 0 continuum-limit watershed:
  - Explicit computable Bishop moduli of convergence (ConstructiveLimit) and
    divergence (ConstructiveDiverges) over Rat, avoiding non-constructive compactness
  - Lattice scaling sequences with a_n > 0, a_n → 0 (with explicit computable modulus),
    Δ_lat n > 0, Δ_phys n = Δ_lat n / a_n, and ξ_lat n = 1 / Δ_lat n
  - Exact 0⁺/0⁺ trichotomy: gap collapse (Δ_phys → 0), UV divergence (Δ_phys → ∞),
    and finite positive survival (Δ_phys → Λ > 0), all with a_n → 0 and Δ_lat n → 0
  - Two-sided uniform scaling-window equivalence & critical slowing down (ξ_lat → ∞)
  - Conformal / IR fixed-point collapse (Δ_lat ≤ C * a² or a * ξ_lat → ∞ ⇒ Δ_phys → 0)
  - Ultrafinitist / pointwise-finite positivity vs. Martin-Löf Σ-type uniform
    continuum-gap witness ruling out Jaffe–Witten Footnote 2 gap collapse
-/

import YMNative.SpectrumGap

namespace YMNative

/-! ### 1. Rat Order & Arithmetic Helpers -/

theorem rat_lt_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b < a :=
  Rat.not_le.mp h

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1))

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca))

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

/-- Absolute value on Rat. -/
def ratAbs (q : Rat) : Rat :=
  if 0 ≤ q then q else -q

theorem ratAbs_nonneg (q : Rat) : 0 ≤ ratAbs q := by
  unfold ratAbs
  split
  · assumption
  · rename_i h
    have hle : q ≤ 0 := Rat.le_of_lt (rat_lt_of_not_le h)
    have h0 : q + (-q) ≤ 0 + (-q) := Rat.add_le_add_right.mpr hle
    rwa [Rat.add_neg_cancel, Rat.zero_add] at h0

theorem ratAbs_of_nonneg {q : Rat} (h : 0 ≤ q) : ratAbs q = q := by
  unfold ratAbs
  simp [h]

theorem ratAbs_lt_iff {q ε : Rat} : ratAbs q < ε ↔ -ε < q ∧ q < ε := by
  unfold ratAbs
  split
  · rename_i h0
    constructor
    · intro hlt
      refine ⟨?_, hlt⟩
      have hε : 0 < ε := rat_lt_of_le_of_lt h0 hlt
      have hneg : -ε < 0 := by
        have h1 : 0 + (-ε) < ε + (-ε) := Rat.add_lt_add_right.mpr hε
        rwa [Rat.zero_add, Rat.add_neg_cancel] at h1
      exact rat_lt_of_lt_of_le hneg h0
    · intro h
      exact h.2
  · rename_i h0
    have hq : q < 0 := rat_lt_of_not_le h0
    constructor
    · intro hlt
      refine ⟨?_, ?_⟩
      · have h1 : -q + (q - ε) < ε + (q - ε) := Rat.add_lt_add_right.mpr hlt
        have hL : -q + (q - ε) = -ε := by
          rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
        have hR : ε + (q - ε) = q := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm q (-ε), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rwa [hL, hR] at h1
      · have hneg_pos : 0 < -q := by
          have h1 : q + (-q) < 0 + (-q) := Rat.add_lt_add_right.mpr hq
          rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
        have hε : 0 < ε := rat_lt_trans hneg_pos hlt
        exact rat_lt_trans hq hε
    · intro ⟨h1, _⟩
      have h2 : -ε + (ε - q) < q + (ε - q) := Rat.add_lt_add_right.mpr h1
      have hL : -ε + (ε - q) = -q := by
        rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      have hR : q + (ε - q) = ε := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm ε (-q), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rwa [hL, hR] at h2

theorem rat_ne_zero_of_pos {q : Rat} (h : 0 < q) : q ≠ 0 := by
  intro heq
  rw [heq] at h
  exact Rat.lt_irrefl h

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_nat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  exact_mod_cast Nat.zero_le n

theorem rat_natSucc_pos (n : Nat) : (0 : Rat) < (n : Rat) + 1 := by
  have h0 : (0 : Rat) ≤ (n : Rat) := rat_nat_nonneg n
  have h1 : (0 : Rat) < 1 := by decide
  have h2 : (n : Rat) + 0 < (n : Rat) + 1 := Rat.add_lt_add_left.mpr h1
  rw [Rat.add_zero] at h2
  exact rat_lt_of_le_of_lt h0 h2

theorem rat_mul_div_cancel_left {c ε : Rat} (hc : c ≠ 0) : c * (ε / c) = ε := by
  rw [Rat.mul_comm, Rat.div_mul_cancel hc]

/-- Direct proof of invSucc monotonicity. -/
theorem invSucc_antitone_c {k n : Nat} (h : k ≤ n) : invSucc n ≤ invSucc k := by
  unfold invSucc
  have hk : (0 : Rat) < (k : Rat) + 1 := rat_natSucc_pos k
  have hn : (0 : Rat) < (n : Rat) + 1 := rat_natSucc_pos n
  have hle : (k : Rat) + 1 ≤ (n : Rat) + 1 := by
    have hkn : (k : Rat) ≤ (n : Rat) := by exact_mod_cast h
    exact Rat.add_le_add_right.mpr hkn
  have hne_n : (n : Rat) + 1 ≠ 0 := rat_ne_zero_of_pos hn
  have hne_k : (k : Rat) + 1 ≠ 0 := rat_ne_zero_of_pos hk
  have hinv_pos : 0 < ((n : Rat) + 1)⁻¹ * ((k : Rat) + 1)⁻¹ :=
    Rat.mul_pos (Rat.inv_pos.mpr hn) (Rat.inv_pos.mpr hk)
  have hmul := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hinv_pos)
  have hL : ((k : Rat) + 1) * (((n : Rat) + 1)⁻¹ * ((k : Rat) + 1)⁻¹) = 1 / ((n : Rat) + 1) := by
    rw [Rat.mul_comm ((n : Rat) + 1)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hne_k,
        Rat.one_mul, Rat.div_def, Rat.one_mul]
  have hR : ((n : Rat) + 1) * (((n : Rat) + 1)⁻¹ * ((k : Rat) + 1)⁻¹) = 1 / ((k : Rat) + 1) := by
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hne_n, Rat.one_mul, Rat.div_def, Rat.one_mul]
  rwa [hL, hR] at hmul

theorem invSucc_le_one_c (n : Nat) : invSucc n ≤ 1 := by
  have h0 : invSucc n ≤ invSucc 0 := invSucc_antitone_c (Nat.zero_le n)
  have h1 : invSucc 0 = 1 := by
    unfold invSucc
    grind
  rwa [h1] at h0

/-- Constructive Archimedean modulus bound for invSucc:
    for any ε > 0, invSucc ε.den < ε. -/
theorem invSucc_lt_of_den {ε : Rat} (hε : 0 < ε) : invSucc ε.den < ε := by
  unfold invSucc
  have hden_pos_nat : 0 < ε.den := Nat.pos_of_ne_zero ε.den_nz
  have hden_pos : (0 : Rat) < (ε.den : Rat) := by exact_mod_cast hden_pos_nat
  have hden1_pos : (0 : Rat) < (ε.den : Rat) + 1 := rat_natSucc_pos ε.den
  have hε_eq : ε = (ε.num : Rat) / (ε.den : Rat) := rat_eq_num_div_den ε
  have hne_d : (ε.den : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hne_d1 : (ε.den : Rat) + 1 ≠ 0 := rat_ne_zero_of_pos hden1_pos
  have hmul_eq : ε * (ε.den : Rat) = (ε.num : Rat) := by
    calc ε * (ε.den : Rat) = ((ε.num : Rat) / (ε.den : Rat)) * (ε.den : Rat) :=
          congrArg (· * (ε.den : Rat)) hε_eq
      _ = (ε.num : Rat) := Rat.div_mul_cancel hne_d
  have hnum_pos_rat : (0 : Rat) < (ε.num : Rat) := by
    have hmul : 0 < ε * (ε.den : Rat) := Rat.mul_pos hε hden_pos
    rwa [hmul_eq] at hmul
  have hnum_pos : (0 : Int) < ε.num := by exact_mod_cast hnum_pos_rat
  have hnum_ge1 : (1 : Int) ≤ ε.num := by omega
  have hnum_ge1_rat : (1 : Rat) ≤ (ε.num : Rat) := by exact_mod_cast hnum_ge1
  have hd_lt_d1 : (ε.den : Rat) < (ε.den : Rat) + 1 := by
    have h1 : (0 : Rat) < 1 := by decide
    have h2 : (ε.den : Rat) + 0 < (ε.den : Rat) + 1 := Rat.add_lt_add_left.mpr h1
    rwa [Rat.add_zero] at h2
  have hd1_le : (ε.den : Rat) + 1 ≤ ((ε.den : Rat) + 1) * (ε.num : Rat) := by
    have hmul := Rat.mul_le_mul_of_nonneg_left hnum_ge1_rat (Rat.le_of_lt hden1_pos)
    rwa [Rat.mul_one] at hmul
  have hstrict : (ε.den : Rat) < ((ε.den : Rat) + 1) * (ε.num : Rat) :=
    rat_lt_of_lt_of_le hd_lt_d1 hd1_le
  have hinv_pos : 0 < ((ε.den : Rat) + 1)⁻¹ * (ε.den : Rat)⁻¹ :=
    Rat.mul_pos (Rat.inv_pos.mpr hden1_pos) (Rat.inv_pos.mpr hden_pos)
  have hmul_lt := Rat.mul_lt_mul_of_pos_right hstrict hinv_pos
  have hL : (ε.den : Rat) * (((ε.den : Rat) + 1)⁻¹ * (ε.den : Rat)⁻¹) = 1 / ((ε.den : Rat) + 1) := by
    rw [Rat.mul_comm ((ε.den : Rat) + 1)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hne_d,
        Rat.one_mul, Rat.div_def, Rat.one_mul]
  have hR : (((ε.den : Rat) + 1) * (ε.num : Rat)) * (((ε.den : Rat) + 1)⁻¹ * (ε.den : Rat)⁻¹) = ε := by
    rw [Rat.mul_comm ((ε.den : Rat) + 1) (ε.num : Rat), Rat.mul_assoc,
        ← Rat.mul_assoc ((ε.den : Rat) + 1), Rat.mul_inv_cancel _ hne_d1, Rat.one_mul,
        ← Rat.div_def, ← hε_eq]
  rwa [hL, hR] at hmul_lt

/-! ### 2. Bishop Constructive Limits & Standard ε–N Limits over Rat -/

/-- Bishop constructive limit: carries an explicit computable modulus of convergence
    (modulus : (ε : Rat) → 0 < ε → Nat) rather than non-constructive compactness. -/
structure ConstructiveLimit (f : Nat → Rat) (L : Rat) where
  modulus : (ε : Rat) → 0 < ε → Nat
  spec : ∀ (ε : Rat) (hε : 0 < ε) (n : Nat), modulus ε hε ≤ n → ratAbs (f n - L) < ε

/-- Bishop constructive divergence to +∞: carries an explicit computable threshold modulus. -/
structure ConstructiveDiverges (f : Nat → Rat) where
  modulus : Rat → Nat
  spec : ∀ (M : Rat) (n : Nat), modulus M ≤ n → M < f n

/-- Standard Prop-level ε–N convergence of a rational sequence to a limit L. -/
def TendsTo (f : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (f n - L) < ε

/-- Prop-level convergence to 0. -/
def TendsToZero (f : Nat → Rat) : Prop :=
  TendsTo f 0

/-- Prop-level divergence to +∞. -/
def DivergesToInf (f : Nat → Rat) : Prop :=
  ∀ M : Rat, ∃ N : Nat, ∀ n : Nat, N ≤ n → M < f n

/-- Every Bishop constructive limit witnesses Prop-level TendsTo. -/
theorem ConstructiveLimit.toTendsTo {f : Nat → Rat} {L : Rat}
    (h : ConstructiveLimit f L) : TendsTo f L :=
  fun ε hε => ⟨h.modulus ε hε, h.spec ε hε⟩

/-- Every Bishop constructive divergence witnesses Prop-level DivergesToInf. -/
theorem ConstructiveDiverges.toDivergesToInf {f : Nat → Rat}
    (h : ConstructiveDiverges f) : DivergesToInf f :=
  fun M => ⟨h.modulus M, h.spec M⟩

/-- Helper: positive sequence tends to 0 iff eventually below every ε > 0. -/
theorem tendsToZero_of_pos_iff {f : Nat → Rat} (hpos : ∀ n, 0 < f n) :
    TendsToZero f ↔ ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → f n < ε := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    rw [rat_sub_zero, ratAbs_of_nonneg (Rat.le_of_lt (hpos n))] at hlt
    exact hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [rat_sub_zero, ratAbs_of_nonneg (Rat.le_of_lt (hpos n))]
    exact hN n hn

/-- Helper: build a ConstructiveLimit to 0 for a positive sequence. -/
def constructiveLimitZeroOfPos {f : Nat → Rat} (hpos : ∀ n, 0 < f n)
    (mod : (ε : Rat) → 0 < ε → Nat)
    (hspec : ∀ (ε : Rat) (hε : 0 < ε) (n : Nat), mod ε hε ≤ n → f n < ε) :
    ConstructiveLimit f 0 where
  modulus := mod
  spec := fun ε hε n hn => by
    rw [rat_sub_zero, ratAbs_of_nonneg (Rat.le_of_lt (hpos n))]
    exact hspec ε hε n hn

/-- Helper: extract pointwise bound from a ConstructiveLimit to 0 for a positive sequence. -/
theorem constructiveLimitZero_lt {f : Nat → Rat} (hpos : ∀ n, 0 < f n)
    (h : ConstructiveLimit f 0) {ε : Rat} (hε : 0 < ε) {n : Nat}
    (hn : h.modulus ε hε ≤ n) : f n < ε := by
  have hlt := h.spec ε hε n hn
  rwa [rat_sub_zero, ratAbs_of_nonneg (Rat.le_of_lt (hpos n))] at hlt

/-- Explicit Bishop constructive limit: invSucc n → 0 with computable modulus ε ↦ ε.den. -/
def invSucc_constructiveLimit : ConstructiveLimit invSucc 0 :=
  constructiveLimitZeroOfPos invSucc_pos (fun ε _ => ε.den) (fun _ hε _ hn =>
    rat_lt_of_le_of_lt (invSucc_antitone_c hn) (invSucc_lt_of_den hε))

/-- Explicit Bishop constructive limit: (invSucc n)² → 0 with computable modulus ε ↦ ε.den. -/
def invSucc_sq_constructiveLimit : ConstructiveLimit (fun n => invSucc n * invSucc n) 0 :=
  constructiveLimitZeroOfPos
    (fun n => Rat.mul_pos (invSucc_pos n) (invSucc_pos n))
    (fun ε _ => ε.den)
    (fun ε hε n hn => by
      have hmul : invSucc n * invSucc n ≤ invSucc n * 1 :=
        Rat.mul_le_mul_of_nonneg_left (invSucc_le_one_c n) (Rat.le_of_lt (invSucc_pos n))
      rw [Rat.mul_one] at hmul
      exact rat_lt_of_le_of_lt hmul (rat_lt_of_le_of_lt (invSucc_antitone_c hn) (invSucc_lt_of_den hε)))

/-- Constructive scaling of a limit to 0 by a positive constant c. -/
def mul_const_constructiveLimitZero {f : Nat → Rat} {c : Rat} (hc : 0 < c)
    (hpos : ∀ n, 0 < f n) (hf : ConstructiveLimit f 0) :
    ConstructiveLimit (fun n => c * f n) 0 :=
  constructiveLimitZeroOfPos
    (fun n => Rat.mul_pos hc (hpos n))
    (fun ε hε => hf.modulus (ε / c) (rat_div_pos hε hc))
    (fun ε hε n hn => by
      have hlt : f n < ε / c := constructiveLimitZero_lt hpos hf (rat_div_pos hε hc) hn
      have hmul : c * f n < c * (ε / c) := Rat.mul_lt_mul_of_pos_left hlt hc
      rwa [rat_mul_div_cancel_left (rat_ne_zero_of_pos hc)] at hmul)

/-- Explicit Bishop constructive divergence: (n : Rat) + 1 → +∞. -/
def natSucc_constructiveDiverges : ConstructiveDiverges (fun n => (n : Rat) + 1) where
  modulus := fun M => if M ≤ 0 then 0 else (1 / M).den
  spec := fun M n hn => by
    by_cases hM : M ≤ 0
    · exact rat_lt_of_le_of_lt hM (rat_natSucc_pos n)
    · simp only [hM, ↓reduceIte] at hn
      have hMpos : 0 < M := rat_lt_of_not_le hM
      have h1M : 0 < 1 / M := rat_div_pos (by decide) hMpos
      have hlt : invSucc n < 1 / M :=
        rat_lt_of_le_of_lt (invSucc_antitone_c hn) (invSucc_lt_of_den h1M)
      have hpos_n : (0 : Rat) < (n : Rat) + 1 := rat_natSucc_pos n
      have hne_n : (n : Rat) + 1 ≠ 0 := rat_ne_zero_of_pos hpos_n
      have hne_M : M ≠ 0 := rat_ne_zero_of_pos hMpos
      have hmul := Rat.mul_lt_mul_of_pos_right hlt (Rat.mul_pos hpos_n hMpos)
      have hL : invSucc n * (((n : Rat) + 1) * M) = M := by
        unfold invSucc
        rw [← Rat.mul_assoc, Rat.div_mul_cancel hne_n, Rat.one_mul]
      have hR : (1 / M) * (((n : Rat) + 1) * M) = (n : Rat) + 1 := by
        rw [Rat.mul_comm ((n : Rat) + 1) M, ← Rat.mul_assoc, Rat.div_mul_cancel hne_M, Rat.one_mul]
      rwa [hL, hR] at hmul

/-! ### 3. Lattice Scaling Family & Physical Mass Gap -/

/-- A sequence of lattice approximations with strictly positive spacings a_n → 0
    (carrying an explicit Bishop modulus of convergence) and strictly positive
    dimensionless lattice mass gaps Δ_lat n > 0. -/
structure LatticeSequence where
  a : Nat → Rat
  Δ_lat : Nat → Rat
  a_pos : ∀ n, 0 < a n
  a_limit_zero : ConstructiveLimit a 0
  Δ_lat_pos : ∀ n, 0 < Δ_lat n

namespace LatticeSequence

/-- Prop-level a_n → 0 derived from the constructive modulus. -/
theorem a_tends_zero (L : LatticeSequence) : TendsToZero L.a :=
  L.a_limit_zero.toTendsTo

/-- Physical mass gap at cutoff n: Δ_phys(n) = Δ_lat(g_0(a_n)) / a_n. -/
def Δ_phys (L : LatticeSequence) (n : Nat) : Rat :=
  L.Δ_lat n / L.a n

/-- Dimensionless lattice correlation length: ξ_lat(n) = 1 / Δ_lat(n). -/
def ξ_lat (L : LatticeSequence) (n : Nat) : Rat :=
  1 / L.Δ_lat n

theorem Δ_phys_pos (L : LatticeSequence) (n : Nat) : 0 < L.Δ_phys n :=
  rat_div_pos (L.Δ_lat_pos n) (L.a_pos n)

theorem ξ_lat_pos (L : LatticeSequence) (n : Nat) : 0 < L.ξ_lat n :=
  rat_div_pos (by decide) (L.Δ_lat_pos n)

theorem Δ_phys_mul_a (L : LatticeSequence) (n : Nat) : L.Δ_phys n * L.a n = L.Δ_lat n :=
  Rat.div_mul_cancel (rat_ne_zero_of_pos (L.a_pos n))

theorem Δ_lat_mul_ξ_lat (L : LatticeSequence) (n : Nat) : L.Δ_lat n * L.ξ_lat n = 1 := by
  unfold ξ_lat
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (rat_ne_zero_of_pos (L.Δ_lat_pos n))

end LatticeSequence

/-! ### 4. The 0⁺ / 0⁺ Continuum-Limit Trichotomy (Constructive Witnesses) -/

/-- Witness 1 (Gap Collapse): a_n = 1/(n+1), Δ_lat n = 1/(n+1)².
    Every finite lattice has a strictly positive gap, yet Δ_phys n = 1/(n+1) → 0. -/
def collapseSeq : LatticeSequence where
  a := invSucc
  Δ_lat := fun n => invSucc n * invSucc n
  a_pos := invSucc_pos
  a_limit_zero := invSucc_constructiveLimit
  Δ_lat_pos := fun n => Rat.mul_pos (invSucc_pos n) (invSucc_pos n)

def collapseSeq_Δ_lat_limit_zero : ConstructiveLimit collapseSeq.Δ_lat 0 :=
  invSucc_sq_constructiveLimit

theorem collapseSeq_Δ_phys_eq (n : Nat) : collapseSeq.Δ_phys n = invSucc n := by
  unfold LatticeSequence.Δ_phys collapseSeq
  dsimp
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos (invSucc_pos n)), Rat.mul_one]

def collapseSeq_gap_collapses_constructive : ConstructiveLimit collapseSeq.Δ_phys 0 :=
  constructiveLimitZeroOfPos collapseSeq.Δ_phys_pos (fun ε _ => ε.den) (fun ε hε n hn => by
    rw [collapseSeq_Δ_phys_eq]
    exact rat_lt_of_le_of_lt (invSucc_antitone_c hn) (invSucc_lt_of_den hε))

theorem collapseSeq_gap_collapses : TendsToZero collapseSeq.Δ_phys :=
  collapseSeq_gap_collapses_constructive.toTendsTo

/-- Witness 2 (UV Divergence): a_n = 1/(n+1)², Δ_lat n = 1/(n+1).
    Both a_n → 0 and Δ_lat n → 0 (genuine 0⁺/0⁺), yet Δ_phys n = n + 1 → +∞. -/
def uvDivergeSeq : LatticeSequence where
  a := fun n => invSucc n * invSucc n
  Δ_lat := invSucc
  a_pos := fun n => Rat.mul_pos (invSucc_pos n) (invSucc_pos n)
  a_limit_zero := invSucc_sq_constructiveLimit
  Δ_lat_pos := invSucc_pos

def uvDivergeSeq_Δ_lat_limit_zero : ConstructiveLimit uvDivergeSeq.Δ_lat 0 :=
  invSucc_constructiveLimit

theorem uvDivergeSeq_Δ_phys_eq (n : Nat) : uvDivergeSeq.Δ_phys n = (n : Rat) + 1 := by
  unfold LatticeSequence.Δ_phys uvDivergeSeq
  dsimp
  have hprod_ne : invSucc n * invSucc n ≠ 0 :=
    rat_ne_zero_of_pos (Rat.mul_pos (invSucc_pos n) (invSucc_pos n))
  have hmul : (invSucc n / (invSucc n * invSucc n)) * (invSucc n * invSucc n) =
              ((n : Rat) + 1) * (invSucc n * invSucc n) := by
    rw [Rat.div_mul_cancel hprod_ne]
    have h1 : ((n : Rat) + 1) * invSucc n = 1 := by
      unfold invSucc
      rw [Rat.mul_comm, Rat.div_mul_cancel (rat_ne_zero_of_pos (rat_natSucc_pos n))]
    rw [← Rat.mul_assoc, h1, Rat.one_mul]
  have hmul_inv := congrArg (fun z => z * (invSucc n * invSucc n)⁻¹) hmul
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hprod_ne, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hprod_ne, Rat.mul_one] at hmul_inv

def uvDivergeSeq_diverges_constructive : ConstructiveDiverges uvDivergeSeq.Δ_phys where
  modulus := natSucc_constructiveDiverges.modulus
  spec := fun M n hn => by
    rw [uvDivergeSeq_Δ_phys_eq]
    exact natSucc_constructiveDiverges.spec M n hn

theorem uvDivergeSeq_diverges : DivergesToInf uvDivergeSeq.Δ_phys :=
  uvDivergeSeq_diverges_constructive.toDivergesToInf

/-- Witness 3 (Finite Positive Continuum Gap): a_n = 1/(n+1), Δ_lat n = Λ / (n+1).
    Both a_n → 0 and Δ_lat n → 0, and Δ_phys n = Λ > 0 survives. -/
def surviveSeq (Λ : Rat) (hΛ : 0 < Λ) : LatticeSequence where
  a := invSucc
  Δ_lat := fun n => Λ * invSucc n
  a_pos := invSucc_pos
  a_limit_zero := invSucc_constructiveLimit
  Δ_lat_pos := fun n => Rat.mul_pos hΛ (invSucc_pos n)

def surviveSeq_Δ_lat_limit_zero {Λ : Rat} (hΛ : 0 < Λ) :
    ConstructiveLimit (surviveSeq Λ hΛ).Δ_lat 0 :=
  mul_const_constructiveLimitZero hΛ invSucc_pos invSucc_constructiveLimit

theorem surviveSeq_Δ_phys_eq {Λ : Rat} (hΛ : 0 < Λ) (n : Nat) :
    (surviveSeq Λ hΛ).Δ_phys n = Λ := by
  unfold LatticeSequence.Δ_phys surviveSeq
  dsimp
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos (invSucc_pos n)), Rat.mul_one]

def surviveSeq_constructiveLimit {Λ : Rat} (hΛ : 0 < Λ) :
    ConstructiveLimit (surviveSeq Λ hΛ).Δ_phys Λ where
  modulus := fun _ _ => 0
  spec := fun ε hε n _ => by
    rw [surviveSeq_Δ_phys_eq hΛ n, Rat.sub_self, ratAbs_of_nonneg Rat.le_refl]
    exact hε

theorem surviveSeq_tends_to {Λ : Rat} (hΛ : 0 < Λ) :
    TendsTo (surviveSeq Λ hΛ).Δ_phys Λ :=
  (surviveSeq_constructiveLimit hΛ).toTendsTo

/-- Master 0⁺/0⁺ Trichotomy Theorem (Prop form):
    All three continuum-limit outcomes (collapse to 0, UV divergence to +∞,
    and survival at a finite positive gap Λ > 0) occur among lattice sequences
    with a_n > 0, a_n → 0, Δ_lat n > 0, and Δ_lat n → 0. -/
theorem continuum_limit_0_over_0_trichotomy :
    (∃ L : LatticeSequence, TendsToZero L.Δ_lat ∧ TendsToZero L.Δ_phys) ∧
    (∃ L : LatticeSequence, TendsToZero L.Δ_lat ∧ DivergesToInf L.Δ_phys) ∧
    (∃ L : LatticeSequence, ∃ Λ : Rat, 0 < Λ ∧ TendsToZero L.Δ_lat ∧ TendsTo L.Δ_phys Λ) :=
  ⟨⟨collapseSeq, collapseSeq_Δ_lat_limit_zero.toTendsTo, collapseSeq_gap_collapses⟩,
   ⟨uvDivergeSeq, uvDivergeSeq_Δ_lat_limit_zero.toTendsTo, uvDivergeSeq_diverges⟩,
   ⟨surviveSeq 1 (by decide), 1, by decide,
    (surviveSeq_Δ_lat_limit_zero (by decide)).toTendsTo, surviveSeq_tends_to (by decide)⟩⟩

/-! ### 5. Two-Sided Uniform Scaling-Window Theorem & Critical Slowing Down -/

/-- Δ_phys eventually lies in the finite window [c₁, c₂]. -/
def InScalingWindow (L : LatticeSequence) (c₁ c₂ : Rat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → c₁ ≤ L.Δ_phys n ∧ L.Δ_phys n ≤ c₂

/-- Δ_lat eventually tracks the lattice spacing a within the two-sided linear band
    c₁ * a_n ≤ Δ_lat n ≤ c₂ * a_n. -/
def InLinearBand (L : LatticeSequence) (c₁ c₂ : Rat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → c₁ * L.a n ≤ L.Δ_lat n ∧ L.Δ_lat n ≤ c₂ * L.a n

/-- Exact Two-Sided Uniform Band Theorem:
    Δ_phys stays trapped in [c₁, c₂] eventually iff Δ_lat tracks a linearly in [c₁·a, c₂·a]. -/
theorem scalingWindow_iff_linearBand (L : LatticeSequence) (c₁ c₂ : Rat) :
    InScalingWindow L c₁ c₂ ↔ InLinearBand L c₁ c₂ := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have ha : 0 ≤ L.a n := Rat.le_of_lt (L.a_pos n)
    have hmul1 : c₁ * L.a n ≤ L.Δ_phys n * L.a n := Rat.mul_le_mul_of_nonneg_right h1 ha
    have hmul2 : L.Δ_phys n * L.a n ≤ c₂ * L.a n := Rat.mul_le_mul_of_nonneg_right h2 ha
    rw [L.Δ_phys_mul_a n] at hmul1 hmul2
    exact ⟨hmul1, hmul2⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have hinv_pos : 0 ≤ (L.a n)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (L.a_pos n))
    have hne : L.a n ≠ 0 := rat_ne_zero_of_pos (L.a_pos n)
    have hmul1 : (c₁ * L.a n) * (L.a n)⁻¹ ≤ L.Δ_lat n * (L.a n)⁻¹ :=
      Rat.mul_le_mul_of_nonneg_right h1 hinv_pos
    have hmul2 : L.Δ_lat n * (L.a n)⁻¹ ≤ (c₂ * L.a n) * (L.a n)⁻¹ :=
      Rat.mul_le_mul_of_nonneg_right h2 hinv_pos
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hmul1 hmul2
    unfold LatticeSequence.Δ_phys
    rw [Rat.div_def]
    exact ⟨hmul1, hmul2⟩

/-- Helper arithmetic for Λ/2 and 3Λ/2 bounds from |x - Λ| < Λ/2. -/
theorem window_of_abs_lt_half {x Λ : Rat} (h : ratAbs (x - Λ) < Λ / 2) :
    Λ / 2 ≤ x ∧ x ≤ 3 * Λ / 2 := by
  have ⟨h1, h2⟩ := ratAbs_lt_iff.mp h
  constructor <;> grind

/-- Constructive Dimensional Transmutation:
    From a Bishop ConstructiveLimit Δ_phys → Λ > 0, explicitly constructs a
    Bishop ConstructiveLimit Δ_lat → 0 (computing the modulus for Δ_lat directly). -/
def constructiveLimit_pos_implies_Δ_lat_limit_zero {L : LatticeSequence} {Λ : Rat}
    (hΛ : 0 < Λ) (hconv : ConstructiveLimit L.Δ_phys Λ) :
    ConstructiveLimit L.Δ_lat 0 :=
  have h2pos : (0 : Rat) < 2 := by decide
  have h3pos : (0 : Rat) < 3 := by decide
  have hhalf : 0 < Λ / 2 := rat_div_pos hΛ h2pos
  have hc : 0 < 3 * Λ / 2 := rat_div_pos (Rat.mul_pos h3pos hΛ) h2pos
  let N₁ := hconv.modulus (Λ / 2) hhalf
  constructiveLimitZeroOfPos L.Δ_lat_pos
    (fun ε hε => max N₁ (L.a_limit_zero.modulus (ε / (3 * Λ / 2)) (rat_div_pos hε hc)))
    (fun ε hε n hn => by
      have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hn2 : L.a_limit_zero.modulus (ε / (3 * Λ / 2)) (rat_div_pos hε hc) ≤ n :=
        Nat.le_trans (Nat.le_max_right _ _) hn
      have hwin := window_of_abs_lt_half (hconv.spec (Λ / 2) hhalf n hn1)
      have hband : L.Δ_lat n ≤ (3 * Λ / 2) * L.a n := by
        have hmul := Rat.mul_le_mul_of_nonneg_right hwin.2 (Rat.le_of_lt (L.a_pos n))
        rwa [L.Δ_phys_mul_a n] at hmul
      have ha_lt : L.a n < ε / (3 * Λ / 2) :=
        constructiveLimitZero_lt L.a_pos L.a_limit_zero (rat_div_pos hε hc) hn2
      have hmul_lt := Rat.mul_lt_mul_of_pos_left ha_lt hc
      rw [rat_mul_div_cancel_left (rat_ne_zero_of_pos hc)] at hmul_lt
      exact rat_lt_of_le_of_lt hband hmul_lt)

/-- Constructive Critical Slowing Down Theorem:
    From a Bishop ConstructiveLimit Δ_phys → Λ > 0, explicitly constructs a
    Bishop ConstructiveDiverges witness proving ξ_lat = 1 / Δ_lat → +∞. -/
def constructiveLimit_pos_implies_ξ_lat_diverges {L : LatticeSequence} {Λ : Rat}
    (hΛ : 0 < Λ) (hconv : ConstructiveLimit L.Δ_phys Λ) :
    ConstructiveDiverges L.ξ_lat :=
  let hΔ0 := constructiveLimit_pos_implies_Δ_lat_limit_zero hΛ hconv
  { modulus := fun M =>
      if hM : M ≤ 0 then 0
      else hΔ0.modulus (1 / M) (rat_div_pos (by decide) (rat_lt_of_not_le hM))
    spec := fun M n hn => by
      by_cases hM : M ≤ 0
      · exact rat_lt_of_le_of_lt hM (L.ξ_lat_pos n)
      · simp only [hM, ↓reduceDIte] at hn
        have hMpos : 0 < M := rat_lt_of_not_le hM
        have hinvM : 0 < 1 / M := rat_div_pos (by decide) hMpos
        have hlt : L.Δ_lat n < 1 / M := constructiveLimitZero_lt L.Δ_lat_pos hΔ0 hinvM hn
        have hmul := Rat.mul_lt_mul_of_pos_right hlt (Rat.mul_pos (L.ξ_lat_pos n) hMpos)
        have hL : L.Δ_lat n * (L.ξ_lat n * M) = M := by
          rw [← Rat.mul_assoc, L.Δ_lat_mul_ξ_lat n, Rat.one_mul]
        have hR : (1 / M) * (L.ξ_lat n * M) = L.ξ_lat n := by
          rw [Rat.mul_comm (L.ξ_lat n) M, ← Rat.mul_assoc,
              Rat.div_mul_cancel (rat_ne_zero_of_pos hMpos), Rat.one_mul]
        rwa [hL, hR] at hmul }

/-- Prop-level version: TendsTo Δ_phys Λ (Λ > 0) ⇒ InScalingWindow L (Λ/2) (3Λ/2). -/
theorem tendsTo_pos_implies_scalingWindow {L : LatticeSequence} {Λ : Rat}
    (hΛ : 0 < Λ) (hconv : TendsTo L.Δ_phys Λ) :
    InScalingWindow L (Λ / 2) (3 * Λ / 2) := by
  have hhalf : 0 < Λ / 2 := rat_div_pos hΛ (by decide)
  obtain ⟨N, hN⟩ := hconv (Λ / 2) hhalf
  exact ⟨N, fun n hn => window_of_abs_lt_half (hN n hn)⟩

/-- Prop-level Dimensional Transmutation Necessity:
    If Δ_phys → Λ > 0 as a → 0, then Δ_lat → 0. -/
theorem tendsTo_pos_implies_Δ_lat_tends_zero {L : LatticeSequence} {Λ : Rat}
    (hΛ : 0 < Λ) (hconv : TendsTo L.Δ_phys Λ) :
    TendsToZero L.Δ_lat := by
  have hwin := (scalingWindow_iff_linearBand L (Λ / 2) (3 * Λ / 2)).mp
    (tendsTo_pos_implies_scalingWindow hΛ hconv)
  obtain ⟨N₁, hN₁⟩ := hwin
  rw [tendsToZero_of_pos_iff L.Δ_lat_pos]
  intro ε hε
  have hc : 0 < 3 * Λ / 2 := rat_div_pos (Rat.mul_pos (by decide) hΛ) (by decide)
  have hεc := rat_div_pos hε hc
  let N₂ := L.a_limit_zero.modulus (ε / (3 * Λ / 2)) hεc
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hband := (hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)).2
  have ha_lt := constructiveLimitZero_lt L.a_pos L.a_limit_zero hεc
    (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hmul := Rat.mul_lt_mul_of_pos_left ha_lt hc
  rw [rat_mul_div_cancel_left (rat_ne_zero_of_pos hc)] at hmul
  exact rat_lt_of_le_of_lt hband hmul

/-- Prop-level Critical Slowing Down:
    If Δ_phys → Λ > 0 as a → 0, then ξ_lat = 1 / Δ_lat diverges to +∞. -/
theorem tendsTo_pos_implies_ξ_lat_diverges {L : LatticeSequence} {Λ : Rat}
    (hΛ : 0 < Λ) (hconv : TendsTo L.Δ_phys Λ) :
    DivergesToInf L.ξ_lat := by
  have hΔ0 := (tendsToZero_of_pos_iff L.Δ_lat_pos).mp (tendsTo_pos_implies_Δ_lat_tends_zero hΛ hconv)
  intro M
  by_cases hM : M ≤ 0
  · exact ⟨0, fun n _ => rat_lt_of_le_of_lt hM (L.ξ_lat_pos n)⟩
  · have hMpos : 0 < M := rat_lt_of_not_le hM
    have hinvM : 0 < 1 / M := rat_div_pos (by decide) hMpos
    obtain ⟨N, hN⟩ := hΔ0 (1 / M) hinvM
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    have hmul := Rat.mul_lt_mul_of_pos_right hlt (Rat.mul_pos (L.ξ_lat_pos n) hMpos)
    have hL : L.Δ_lat n * (L.ξ_lat n * M) = M := by
      rw [← Rat.mul_assoc, L.Δ_lat_mul_ξ_lat n, Rat.one_mul]
    have hR : (1 / M) * (L.ξ_lat n * M) = L.ξ_lat n := by
      rw [Rat.mul_comm (L.ξ_lat n) M, ← Rat.mul_assoc,
          Rat.div_mul_cancel (rat_ne_zero_of_pos hMpos), Rat.one_mul]
    rwa [hL, hR] at hmul

/-! ### 6. Conformal / IR Fixed-Point Collapse Theorems -/

/-- Constructive Superlinear Collapse Theorem (IR Conformal / Banks–Zaks Model):
    If Δ_lat n ≤ C * (a n)² for all n ≥ N₁ with C > 0, then Δ_phys n → 0
    with an explicit Bishop modulus. -/
def superlinear_gap_collapses_constructive {L : LatticeSequence} {C : Rat} (hC : 0 < C)
    (N₁ : Nat) (hbound : ∀ n : Nat, N₁ ≤ n → L.Δ_lat n ≤ C * (L.a n * L.a n)) :
    ConstructiveLimit L.Δ_phys 0 :=
  constructiveLimitZeroOfPos L.Δ_phys_pos
    (fun ε hε => max N₁ (L.a_limit_zero.modulus (ε / C) (rat_div_pos hε hC)))
    (fun ε hε n hn => by
      have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hn2 : L.a_limit_zero.modulus (ε / C) (rat_div_pos hε hC) ≤ n :=
        Nat.le_trans (Nat.le_max_right _ _) hn
      have hle := hbound n hn1
      have hinv_pos : 0 ≤ (L.a n)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (L.a_pos n))
      have hne_a : L.a n ≠ 0 := rat_ne_zero_of_pos (L.a_pos n)
      have hdiv : L.Δ_phys n ≤ C * L.a n := by
        have hmul := Rat.mul_le_mul_of_nonneg_right hle hinv_pos
        have hR : (C * (L.a n * L.a n)) * (L.a n)⁻¹ = C * L.a n := by
          rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hne_a, Rat.mul_one]
        rw [hR] at hmul
        unfold LatticeSequence.Δ_phys
        rwa [Rat.div_def]
      have ha_lt := constructiveLimitZero_lt L.a_pos L.a_limit_zero (rat_div_pos hε hC) hn2
      have hC_lt := Rat.mul_lt_mul_of_pos_left ha_lt hC
      rw [rat_mul_div_cancel_left (rat_ne_zero_of_pos hC)] at hC_lt
      exact rat_lt_of_le_of_lt hdiv hC_lt)

/-- Prop-level Superlinear Collapse Theorem. -/
theorem superlinear_gap_collapses {L : LatticeSequence} {C : Rat} (hC : 0 < C)
    (hbound : ∃ N : Nat, ∀ n : Nat, N ≤ n → L.Δ_lat n ≤ C * (L.a n * L.a n)) :
    TendsToZero L.Δ_phys := by
  obtain ⟨N₁, hN₁⟩ := hbound
  exact (superlinear_gap_collapses_constructive hC N₁ hN₁).toTendsTo

/-- Constructive General Correlation-Length Collapse Theorem:
    If the physical correlation length a_n * ξ_lat n constructively diverges to +∞,
    then Δ_phys n = 1 / (a_n * ξ_lat n) constructively collapses to 0. -/
def superlinear_corrLength_collapses_constructive {L : LatticeSequence}
    (hdiv : ConstructiveDiverges (fun n => L.a n * L.ξ_lat n)) :
    ConstructiveLimit L.Δ_phys 0 :=
  constructiveLimitZeroOfPos L.Δ_phys_pos
    (fun ε _ => hdiv.modulus (1 / ε))
    (fun ε hε n hn => by
      have hgt : 1 / ε < L.a n * L.ξ_lat n := hdiv.spec (1 / ε) n hn
      have hmul := Rat.mul_lt_mul_of_pos_right hgt (Rat.mul_pos (L.Δ_phys_pos n) hε)
      have hne_ε : ε ≠ 0 := rat_ne_zero_of_pos hε
      have hL : (1 / ε) * (L.Δ_phys n * ε) = L.Δ_phys n := by
        rw [Rat.mul_comm (L.Δ_phys n) ε, ← Rat.mul_assoc, Rat.div_mul_cancel hne_ε, Rat.one_mul]
      have hR : (L.a n * L.ξ_lat n) * (L.Δ_phys n * ε) = ε := by
        have h1 : (L.a n * L.ξ_lat n) * L.Δ_phys n = 1 := by
          have hcomm : (L.a n * L.ξ_lat n) * L.Δ_phys n = (L.Δ_phys n * L.a n) * L.ξ_lat n := by
            rw [Rat.mul_comm (L.a n) (L.ξ_lat n), Rat.mul_assoc, Rat.mul_comm (L.a n) (L.Δ_phys n),
                Rat.mul_comm (L.ξ_lat n)]
          rw [hcomm, L.Δ_phys_mul_a n, L.Δ_lat_mul_ξ_lat n]
        rw [← Rat.mul_assoc, h1, Rat.one_mul]
      rwa [hL, hR] at hmul)

/-- Prop-level General Correlation-Length Collapse Theorem. -/
theorem superlinear_corrLength_collapses {L : LatticeSequence}
    (hdiv : DivergesToInf (fun n => L.a n * L.ξ_lat n)) :
    TendsToZero L.Δ_phys := by
  rw [tendsToZero_of_pos_iff L.Δ_phys_pos]
  intro ε hε
  obtain ⟨N, hN⟩ := hdiv (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hgt : 1 / ε < L.a n * L.ξ_lat n := hN n hn
  have hmul := Rat.mul_lt_mul_of_pos_right hgt (Rat.mul_pos (L.Δ_phys_pos n) hε)
  have hne_ε : ε ≠ 0 := rat_ne_zero_of_pos hε
  have hL : (1 / ε) * (L.Δ_phys n * ε) = L.Δ_phys n := by
    rw [Rat.mul_comm (L.Δ_phys n) ε, ← Rat.mul_assoc, Rat.div_mul_cancel hne_ε, Rat.one_mul]
  have hR : (L.a n * L.ξ_lat n) * (L.Δ_phys n * ε) = ε := by
    have h1 : (L.a n * L.ξ_lat n) * L.Δ_phys n = 1 := by
      have hcomm : (L.a n * L.ξ_lat n) * L.Δ_phys n = (L.Δ_phys n * L.a n) * L.ξ_lat n := by
        rw [Rat.mul_comm (L.a n) (L.ξ_lat n), Rat.mul_assoc, Rat.mul_comm (L.a n) (L.Δ_phys n),
            Rat.mul_comm (L.ξ_lat n)]
      rw [hcomm, L.Δ_phys_mul_a n, L.Δ_lat_mul_ξ_lat n]
    rw [← Rat.mul_assoc, h1, Rat.one_mul]
  rwa [hL, hR] at hmul

/-! ### 7. Ultrafinitist / Pointwise-Finite vs. Martin-Löf / Bishop Uniform Continuum Gap -/

/-- Pointwise finite-lattice gap (ultrafinitist / fixed-cutoff level):
    for every finite cutoff a_n > 0, there exists some δ_n > 0 with Δ_phys(n) ≥ δ_n. -/
def PointwisePositiveGap (L : LatticeSequence) : Prop :=
  ∀ n : Nat, ∃ δ : Rat, 0 < δ ∧ δ ≤ L.Δ_phys n

/-- Uniform continuum gap (Jaffe–Witten a → 0 survival level):
    there exists a SINGLE cutoff-independent δ > 0 eventually bounding Δ_phys(n) from below. -/
def UniformContinuumGap (L : LatticeSequence) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ L.Δ_phys n

/-- Martin-Löf Σ-type uniform continuum-gap witness:
    carries the explicit cutoff-independent lower bound δ > 0, threshold N, and proof. -/
abbrev UniformGapWitness (L : LatticeSequence) : Type :=
  Σ δ : Rat, Σ N : Nat, PProd (0 < δ) (∀ n : Nat, N ≤ n → δ ≤ L.Δ_phys n)

/-- Martin-Löf Σ-type uniform linear lower-bound witness on Δ_lat(g_0(a_n)) ≥ δ · a_n. -/
abbrev UniformLinearLowerBoundWitness (L : LatticeSequence) : Type :=
  Σ δ : Rat, Σ N : Nat, PProd (0 < δ) (∀ n : Nat, N ≤ n → δ * L.a n ≤ L.Δ_lat n)

/-- Every positive lattice sequence trivially satisfies PointwisePositiveGap. -/
theorem every_latticeSequence_pointwisePositive (L : LatticeSequence) :
    PointwisePositiveGap L :=
  fun n => ⟨L.Δ_phys n, L.Δ_phys_pos n, Rat.le_refl⟩

/-- Uniform continuum gap implies pointwise positivity. -/
theorem uniformContinuumGap_implies_pointwisePositive (L : LatticeSequence) :
    UniformContinuumGap L → PointwisePositiveGap L :=
  fun _ => every_latticeSequence_pointwisePositive L

/-- Any lattice sequence whose physical gap tends to 0 fails UniformContinuumGap. -/
theorem tendsToZero_not_uniformContinuumGap {L : LatticeSequence}
    (h0 : TendsToZero L.Δ_phys) : ¬ UniformContinuumGap L := by
  rintro ⟨δ, hδ, N₁, hN₁⟩
  rw [tendsToZero_of_pos_iff L.Δ_phys_pos] at h0
  obtain ⟨N₂, hN₂⟩ := h0 δ hδ
  let n := max N₁ N₂
  have hge : δ ≤ L.Δ_phys n := hN₁ n (Nat.le_max_left N₁ N₂)
  have hlt : L.Δ_phys n < δ := hN₂ n (Nat.le_max_right N₁ N₂)
  exact Rat.lt_irrefl (rat_lt_of_le_of_lt hge hlt)

/-- A Martin-Löf UniformGapWitness directly rules out Footnote 2 gap collapse. -/
theorem uniformGapWitness_rules_out_collapse {L : LatticeSequence}
    (w : UniformGapWitness L) : ¬ TendsToZero L.Δ_phys := by
  rcases w with ⟨δ, N, hδ, hbound⟩
  exact fun h0 => tendsToZero_not_uniformContinuumGap h0 ⟨δ, hδ, N, hbound⟩

/-- Exact Quantifier Gap Theorem:
    Pointwise finite-lattice positivity (∀ a > 0, ∃ δ > 0) does NOT imply
    uniform continuum-gap survival (∃ δ > 0, ∀ small a > 0). -/
theorem pointwisePositive_not_implies_uniformContinuumGap :
    ¬ (∀ L : LatticeSequence, PointwisePositiveGap L → UniformContinuumGap L) := by
  intro hall
  have hunif : UniformContinuumGap collapseSeq :=
    hall collapseSeq (every_latticeSequence_pointwisePositive collapseSeq)
  exact tendsToZero_not_uniformContinuumGap collapseSeq_gap_collapses hunif

/-- Constructive Martin-Löf bridge: a uniform linear lower-bound witness on Δ_lat
    directly produces a UniformGapWitness on Δ_phys (and vice versa). -/
def uniformGapWitness_of_linearLowerBound {L : LatticeSequence}
    (w : UniformLinearLowerBoundWitness L) : UniformGapWitness L :=
  let ⟨δ, N, hδ, hbound⟩ := w
  ⟨δ, N, hδ, fun n hn => by
    have hle := hbound n hn
    have hinv_pos : 0 ≤ (L.a n)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (L.a_pos n))
    have hne : L.a n ≠ 0 := rat_ne_zero_of_pos (L.a_pos n)
    have hmul := Rat.mul_le_mul_of_nonneg_right hle hinv_pos
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hmul
    unfold LatticeSequence.Δ_phys
    rwa [Rat.div_def]⟩

def linearLowerBound_of_uniformGapWitness {L : LatticeSequence}
    (w : UniformGapWitness L) : UniformLinearLowerBoundWitness L :=
  let ⟨δ, N, hδ, hbound⟩ := w
  ⟨δ, N, hδ, fun n hn => by
    have hle := hbound n hn
    have ha : 0 ≤ L.a n := Rat.le_of_lt (L.a_pos n)
    have hmul := Rat.mul_le_mul_of_nonneg_right hle ha
    rwa [L.Δ_phys_mul_a n] at hmul⟩

/-- Exact Missing-Inequality Bridge (Prop form):
    Uniform continuum-gap survival holds iff Δ_lat satisfies a uniform linear lower bound
    Δ_lat(n) ≥ δ · a_n for some cutoff-independent δ > 0. -/
theorem uniformContinuumGap_iff_linearLowerBound (L : LatticeSequence) :
    UniformContinuumGap L ↔
      ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ * L.a n ≤ L.Δ_lat n := by
  constructor
  · rintro ⟨δ, hδ, N, hN⟩
    obtain ⟨δ', N', hδ', hN'⟩ := linearLowerBound_of_uniformGapWitness ⟨δ, N, hδ, hN⟩
    exact ⟨δ', hδ', N', hN'⟩
  · rintro ⟨δ, hδ, N, hN⟩
    obtain ⟨δ', N', hδ', hN'⟩ := uniformGapWitness_of_linearLowerBound ⟨δ, N, hδ, hN⟩
    exact ⟨δ', hδ', N', hN'⟩

end YMNative
