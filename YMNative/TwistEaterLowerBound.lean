/-
  YMNative/TwistEaterLowerBound.lean
  Rigorous algebraic and analytical lemmas for the 4D SU(2) twist-eater polynomial lower bound:

  1. Structural separation between a zero-action neighborhood polynomial lower bound
     Z(β) ≥ c₀ exp(-C) β^(-d/2) (as in 4D SU(2) around the twist-eater vacuum) and a
     positive-minimum-action exponential upper bound Z(β) ≤ exp(-β S_min) (as in 4D U(1)),
     including an explicit constructive threshold β₀ above which the polynomial bound strictly
     dominates the exponential decay.
  2. Exact algebraic SU(2) (unit quaternion) twist-eater construction on the 4D periodic torus
     (Fin L)^4 for every L ≥ 2, proving that every plaquette holonomy satisfies
     z_p · U_p(U*) = 1 and hence the total twisted Wilson action vanishes identically:
     S_-(U*) = 0.
  3. Bridge to BlockPushforwardInvariance.BlockingTower and the two-sided opposite-bound
     architecture (OneSidedRatioObstruction), making the bulk-exponent cancellation p_m - p_p
     and the uniform-in-L hypothesis completely explicit.

  Lean 4 (v4.37.0-rc1) with Mathlib (v4.37.0-rc1).
  No sorry, no grind, no native_decide, no custom axioms.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import YMNative.BlockPushforwardInvariance

namespace YMNative
namespace TwistEaterLowerBound

open Finset

/-! ### 1. Structural separation: polynomial lower bound vs. exponential upper bound -/

section StructuralSeparation

/-- If a partition function Z(β) admits a small-neighborhood lower bound
    Z(β) ≥ μB(ε) · exp(-β C ε²) for every ε ∈ (0, 1] with neighborhood volume
    μB(ε) ≥ c₀ ε^d, then setting ε = β^(-1/2) (for β ≥ 1) yields the strict
    polynomial lower bound Z(β) ≥ c₀ exp(-C) · β^(-d/2). -/
theorem neighborhood_poly_lower_bound
    (Z μB : ℝ → ℝ) (c0 C : ℝ) (d : ℕ) (β : ℝ)
    (hβ : 1 ≤ β)
    (hvol : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c0 * ε ^ d ≤ μB ε)
    (hZ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μB ε * Real.exp (-β * (C * ε ^ 2)) ≤ Z β) :
    c0 * Real.exp (-C) * β ^ (-(d : ℝ) / 2) ≤ Z β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  set ε : ℝ := (Real.sqrt β)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hsqrt_pos
  have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge1
  have hε_sq : ε ^ 2 = β⁻¹ := by
    dsimp [ε]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hβ_pos)]
  have hexp_arg : -β * (C * ε ^ 2) = -C := by
    rw [hε_sq]
    field_simp [ne_of_gt hβ_pos]
  have hpow : ε ^ d = β ^ (-(d : ℝ) / 2) := by
    dsimp [ε]
    rw [inv_pow, ← Real.rpow_natCast (Real.sqrt β) d, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hβ_pos), ← Real.rpow_neg (le_of_lt hβ_pos)]
    congr 1
    ring
  have h1 : c0 * ε ^ d * Real.exp (-β * (C * ε ^ 2)) ≤ μB ε * Real.exp (-β * (C * ε ^ 2)) :=
    mul_le_mul_of_nonneg_right (hvol ε hε_pos hε_le1) (le_of_lt (Real.exp_pos _))
  have h2 : c0 * ε ^ d * Real.exp (-β * (C * ε ^ 2)) ≤ Z β :=
    le_trans h1 (hZ ε hε_pos hε_le1)
  rw [hexp_arg, hpow] at h2
  linarith [h2, show c0 * Real.exp (-C) * β ^ (-(d : ℝ) / 2) =
    c0 * β ^ (-(d : ℝ) / 2) * Real.exp (-C) by ring]

/-- Conversely, for any normalized finite ensemble whose action is uniformly bounded below by
    Smin, the partition function decays at least exponentially as exp(-β Smin). -/
theorem positive_gap_exp_upper_bound {ι : Type*} [Fintype ι]
    (w S : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1)
    (β Smin : ℝ) (hβ : 0 ≤ β) (hS : ∀ i, Smin ≤ S i) :
    ∑ i, w i * Real.exp (-β * S i) ≤ Real.exp (-β * Smin) := by
  calc ∑ i, w i * Real.exp (-β * S i)
      ≤ ∑ i, w i * Real.exp (-β * Smin) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw i)
        have := mul_le_mul_of_nonneg_left (hS i) hβ
        linarith
    _ = (∑ i, w i) * Real.exp (-β * Smin) := by rw [← Finset.sum_mul]
    _ = Real.exp (-β * Smin) := by rw [hW, one_mul]

/-- Wilson action $S \ge 0$ + normalized weights $\Rightarrow$ $Z(\beta) \le 1$.
    Purpose: the periodic-sector upper bound from the definition of a Wilson
    partition function (nonnegative action, probability weights). This is not
    a renamed hypothesis; it is discharged by the action bound $S \ge 0$. -/
theorem wilson_partition_le_one {ι : Type*} [Fintype ι]
    (w S : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1)
    (β : ℝ) (hβ : 0 ≤ β) (hS : ∀ i, 0 ≤ S i) :
    ∑ i, w i * Real.exp (-β * S i) ≤ 1 := by
  have h := positive_gap_exp_upper_bound w S hw hW β 0 hβ hS
  simpa using h

/-- Explicit constructive dominance: for any positive prefactor c0 > 0, constant C,
    dimension d : ℕ, and positive action gap Smin > 0, there is an explicit threshold β0 ≥ 1
    above which the polynomial lower bound strictly exceeds the exponential decay exp(-β Smin). -/
theorem poly_dominates_exp (c0 C Smin : ℝ) (d : ℕ)
    (hc0 : 0 < c0) (hSmin : 0 < Smin) :
    ∃ β0 : ℝ, 1 ≤ β0 ∧ ∀ β : ℝ, β0 ≤ β →
      Real.exp (-β * Smin) < c0 * Real.exp (-C) * β ^ (-(d : ℝ) / 2) := by
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d + 1)
  have hcoef_pos : 0 < c0 * Real.exp (-C) * Smin ^ (d + 1) := by
    positivity
  refine ⟨max 1 (((d + 1).factorial : ℝ) / (c0 * Real.exp (-C) * Smin ^ (d + 1)) + 1),
    le_max_left _ _, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_big : ((d + 1).factorial : ℝ) / (c0 * Real.exp (-C) * Smin ^ (d + 1)) < β := by
    have h2 : ((d + 1).factorial : ℝ) / (c0 * Real.exp (-C) * Smin ^ (d + 1)) + 1 ≤ β :=
      le_trans (le_max_right _ _) hβ
    linarith
  have hmul : ((d + 1).factorial : ℝ) < β * (c0 * Real.exp (-C) * Smin ^ (d + 1)) :=
    (div_lt_iff₀ hcoef_pos).mp hβ_big
  have hβd_pos : 0 < β ^ d := pow_pos hβ_pos d
  have hpow_lt : β ^ d * ((d + 1).factorial : ℝ) <
      c0 * Real.exp (-C) * (β * Smin) ^ (d + 1) := by
    have h1 := mul_lt_mul_of_pos_left hmul hβd_pos
    have hrhs : β ^ d * (β * (c0 * Real.exp (-C) * Smin ^ (d + 1))) =
        c0 * Real.exp (-C) * (β * Smin) ^ (d + 1) := by
      rw [mul_pow, pow_succ]
      ring
    linarith
  have hdiv_lt : β ^ d <
      c0 * Real.exp (-C) * ((β * Smin) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
    have := (lt_div_iff₀ hfac_pos).mpr hpow_lt
    linarith [this, show c0 * Real.exp (-C) * (β * Smin) ^ (d + 1) / ((d + 1).factorial : ℝ) =
      c0 * Real.exp (-C) * ((β * Smin) ^ (d + 1) / ((d + 1).factorial : ℝ)) by ring]
  have htaylor : (β * Smin) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp (β * Smin) :=
    Real.pow_div_factorial_le_exp (β * Smin) (by positivity) (d + 1)
  have hβd_lt_exp : β ^ d < c0 * Real.exp (-C) * Real.exp (β * Smin) :=
    lt_of_lt_of_le hdiv_lt (mul_le_mul_of_nonneg_left htaylor (by positivity))
  have hrpow_le : β ^ ((d : ℝ) / 2) ≤ β ^ d := by
    rw [← Real.rpow_natCast β d]
    exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hrpow_lt : β ^ ((d : ℝ) / 2) < c0 * Real.exp (-C) * Real.exp (β * Smin) :=
    lt_of_le_of_lt hrpow_le hβd_lt_exp
  have hneg_rpow : β ^ (-(d : ℝ) / 2) = (β ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hβ_pos)]
  have hneg_exp : Real.exp (-β * Smin) = (Real.exp (β * Smin))⁻¹ := by
    rw [show -β * Smin = -(β * Smin) by ring, Real.exp_neg]
  rw [hneg_rpow, hneg_exp]
  have hpos1 : 0 < Real.exp (β * Smin) := Real.exp_pos _
  have hpos2 : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
  have hstep : (Real.exp (β * Smin))⁻¹ <
      c0 * Real.exp (-C) * (β ^ ((d : ℝ) / 2))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_lt_div_iff₀ hpos1 hpos2]
    linarith
  exact hstep

end StructuralSeparation

/-! ### 2. Exact algebraic SU(2) twist-eater zero-action theorem on (Fin L)^4 for all L ≥ 2 -/

section AlgebraicTwistEater

/-- Unit quaternion representation of SU(2) ≅ S³. The real part a equals (1/2) Tr(U). -/
@[ext]
structure SU2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  norm_sq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1

namespace SU2

/-- The identity element 1 ∈ SU(2). -/
def one : SU2 := ⟨1, 0, 0, 0, by norm_num⟩

/-- The nontrivial central element -1 ∈ SU(2). -/
def negOne : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩

/-- Unit quaternion i (representing -i σ₁ or i σ₁ in SU(2)). -/
def qi : SU2 := ⟨0, 1, 0, 0, by norm_num⟩

/-- Unit quaternion j (representing -i σ₂ or i σ₂ in SU(2)). -/
def qj : SU2 := ⟨0, 0, 1, 0, by norm_num⟩

/-- Unit quaternion k = i j. -/
def qk : SU2 := ⟨0, 0, 0, 1, by norm_num⟩

/-- Quaternion multiplication on SU(2). -/
def mul (p q : SU2) : SU2 where
  a := p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d
  b := p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c
  c := p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b
  d := p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a
  norm_sq := by
    have hp := p.norm_sq
    have hq := q.norm_sq
    nlinarith [sq_nonneg (p.a * q.a), hp, hq,
      show (p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d) ^ 2 +
           (p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c) ^ 2 +
           (p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b) ^ 2 +
           (p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a) ^ 2 =
           (p.a ^ 2 + p.b ^ 2 + p.c ^ 2 + p.d ^ 2) *
           (q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2) by ring]

/-- Quaternion inverse (= conjugate) on SU(2). -/
def inv (q : SU2) : SU2 where
  a := q.a
  b := -q.b
  c := -q.c
  d := -q.d
  norm_sq := by
    have hq := q.norm_sq
    linarith [show q.a ^ 2 + (-q.b) ^ 2 + (-q.c) ^ 2 + (-q.d) ^ 2 =
      q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 by ring]

/-- Central negation -q = (-1) · q. -/
def neg (q : SU2) : SU2 where
  a := -q.a
  b := -q.b
  c := -q.c
  d := -q.d
  norm_sq := by
    have hq := q.norm_sq
    linarith [show (-q.a) ^ 2 + (-q.b) ^ 2 + (-q.c) ^ 2 + (-q.d) ^ 2 =
      q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 by ring]

/-- Real part Re(q) = (1/2) Tr(U). -/
def re (q : SU2) : ℝ := q.a

theorem mul_one (q : SU2) : q.mul one = q := by
  ext <;> simp [mul, one]

theorem one_mul (q : SU2) : one.mul q = q := by
  ext <;> simp [mul, one]

theorem inv_one : one.inv = one := by
  ext <;> simp [inv, one]

theorem mul_inv_self (q : SU2) : q.mul q.inv = one := by
  ext
  · simp only [mul, inv, one]
    have hq := q.norm_sq
    linarith [show q.a * q.a - q.b * -q.b - q.c * -q.c - q.d * -q.d =
      q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 by ring]
  · simp only [mul, inv, one]; ring
  · simp only [mul, inv, one]; ring
  · simp only [mul, inv, one]; ring

/-- Fundamental anti-commutation identity [i, j] = i j i⁻¹ j⁻¹ = -1 in SU(2). -/
theorem comm_qi_qj : (qi.mul qj).mul (qi.inv.mul qj.inv) = negOne := by
  ext <;> simp [mul, inv, qi, qj, negOne]

theorem neg_negOne : negOne.neg = one := by
  ext <;> simp [neg, negOne, one]

/-- Twist sign multiplication: applies central -1 when b = true, identity when b = false. -/
def twistMul (b : Bool) (q : SU2) : SU2 :=
  if b then q.neg else q

/-- Numerical twist sign z_p ∈ {-1, +1}. -/
def twistSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem re_twistMul (b : Bool) (q : SU2) : (twistMul b q).re = twistSign b * q.re := by
  cases b <;> simp [twistMul, twistSign, neg, re]

end SU2

/-- A site on the 4D periodic hypercubic torus (Fin L)^4. -/
abbrev Site (L : ℕ) := Fin L × Fin L × Fin L × Fin L

/-- Lattice directions 0, 1, 2, 3. -/
abbrev Dir := Fin 4

/-- Shift a site by +1 (mod L) along direction μ. -/
def shiftSite {L : ℕ} (hL : 0 < L) (x : Site L) (μ : Dir) : Site L :=
  let inc (c : Fin L) : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ hL⟩
  match μ.val with
  | 0 => (inc x.1, x.2.1, x.2.2.1, x.2.2.2)
  | 1 => (x.1, inc x.2.1, x.2.2.1, x.2.2.2)
  | 2 => (x.1, x.2.1, inc x.2.2.1, x.2.2.2)
  | _ => (x.1, x.2.1, x.2.2.1, inc x.2.2.2)

/-- An SU(2) link configuration on (Fin L)^4. -/
abbrev LinkConfig (L : ℕ) := Site L → Dir → SU2

/-- Plaquette holonomy U_{μν}(x) = U_μ(x) U_ν(x+μ̂) U_μ(x+ν̂)⁻¹ U_ν(x)⁻¹. -/
def plaqHolonomy {L : ℕ} (hL : 0 < L) (U : LinkConfig L) (x : Site L) (μ ν : Dir) : SU2 :=
  ((U x μ).mul (U (shiftSite hL x μ) ν)).mul
    (((U (shiftSite hL x ν) μ).inv).mul ((U x ν).inv))

/-- Seam twist indicator for the single 't Hooft twist m_{01} = 1:
    true (z_p = -1) on the L² plaquettes in plane (0,1) at x₀ = x₁ = 0. -/
def isTwistedPlaq {L : ℕ} (x : Site L) (μ ν : Dir) : Bool :=
  (μ.val == 0) && (ν.val == 1) && (x.1.val == 0) && (x.2.1.val == 0)

/-- Explicit zero-action SU(2) twist-eater link configuration U* for any L ≥ 2:
    U*_0(x) = i on x₀ = 0, U*_1(x) = j on x₁ = 0, and 1 on all other links. -/
def twistEater {L : ℕ} : LinkConfig L := fun x μ =>
  if μ.val = 0 ∧ x.1.val = 0 then SU2.qi
  else if μ.val = 1 ∧ x.2.1.val = 0 then SU2.qj
  else SU2.one

/-- Local twisted Wilson plaquette action 1 - z_p Re(U_p). -/
def twistedPlaqAction {L : ℕ} (hL : 0 < L) (U : LinkConfig L) (x : Site L) (μ ν : Dir) : ℝ :=
  1 - SU2.twistSign (isTwistedPlaq x μ ν) * (plaqHolonomy hL U x μ ν).re

/-- Total twisted Wilson action summed over all L⁴ sites and all 6 oriented plaquette planes
    0 ≤ μ < ν ≤ 3. -/
def totalTwistedAction {L : ℕ} (hL : 0 < L) (U : LinkConfig L) : ℝ :=
  ∑ x : Site L, ∑ μ : Dir, ∑ ν : Dir,
    if μ.val < ν.val then twistedPlaqAction hL U x μ ν else 0

/-- Exact algebraic twist-eater theorem: for EVERY L ≥ 2, EVERY site x ∈ (Fin L)^4, and
    EVERY oriented plaquette plane 0 ≤ μ < ν ≤ 3, the twisted plaquette holonomy satisfies
    z_p · U_p(U*) = 1 identically. -/
theorem twistEater_plaq_holonomy {L : ℕ} (hL : 2 ≤ L) (x : Site L) (μ ν : Dir)
    (hμν : μ.val < ν.val) :
    SU2.twistMul (isTwistedPlaq x μ ν)
      (plaqHolonomy (lt_of_lt_of_le (by decide : 0 < 2) hL) twistEater x μ ν) = SU2.one := by
  rcases μ with ⟨m, hm⟩
  rcases ν with ⟨n, hn⟩
  have hmn : m < n := hμν
  have hcases : (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = 2) ∨ (m = 0 ∧ n = 3) ∨
      (m = 1 ∧ n = 2) ∨ (m = 1 ∧ n = 3) ∨ (m = 2 ∧ n = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  ·
    by_cases hx0 : x.1.val = 0 <;> by_cases hx1 : x.2.1.val = 0
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, hx1, SU2.comm_qi_qj, SU2.neg_negOne]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, hx1, SU2.mul_one, SU2.inv_one, SU2.mul_inv_self]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, hx1, SU2.one_mul, SU2.inv_one, SU2.mul_inv_self]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, hx1, SU2.one_mul, SU2.inv_one]
  ·
    by_cases hx0 : x.1.val = 0
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, SU2.mul_one, SU2.inv_one, SU2.mul_inv_self]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, SU2.mul_one, SU2.inv_one]
  ·
    by_cases hx0 : x.1.val = 0
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, SU2.mul_one, SU2.inv_one, SU2.mul_inv_self]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx0, SU2.mul_one, SU2.inv_one]
  ·
    by_cases hx1 : x.2.1.val = 0
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx1, SU2.mul_one, SU2.inv_one, SU2.mul_inv_self]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx1, SU2.mul_one, SU2.inv_one]
  ·
    by_cases hx1 : x.2.1.val = 0
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx1, SU2.mul_one, SU2.inv_one, SU2.mul_inv_self]
    · simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
        hx1, SU2.mul_one, SU2.inv_one]
  ·
    simp [plaqHolonomy, shiftSite, twistEater, isTwistedPlaq, SU2.twistMul,
      SU2.mul_one, SU2.inv_one]

/-- Every individual twisted plaquette action vanishes identically on twistEater for L ≥ 2. -/
theorem twistEater_plaq_action_zero {L : ℕ} (hL : 2 ≤ L) (x : Site L) (μ ν : Dir)
    (hμν : μ.val < ν.val) :
    twistedPlaqAction (lt_of_lt_of_le (by decide : 0 < 2) hL) twistEater x μ ν = 0 := by
  unfold twistedPlaqAction
  have h := congrArg SU2.re (twistEater_plaq_holonomy hL x μ ν hμν)
  rw [SU2.re_twistMul] at h
  simp only [SU2.re, SU2.one] at h ⊢
  linarith

/-- The total twisted Wilson action S_-(U*) vanishes identically on (Fin L)^4 for every L ≥ 2. -/
theorem twistEater_total_action_zero {L : ℕ} (hL : 2 ≤ L) :
    totalTwistedAction (lt_of_lt_of_le (by decide : 0 < 2) hL) twistEater = 0 := by
  unfold totalTwistedAction
  refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun μ _ => Finset.sum_eq_zero (fun ν _ => ?_)))
  split_ifs with hμν
  · exact twistEater_plaq_action_zero hL x μ ν hμν
  · rfl

end AlgebraicTwistEater

/-! ### 3. Bridge to BlockingTower and two-sided opposite-bound cancellation -/

section BlockingBridge

open BlockPushforwardInvariance

/-- If a blocking tower satisfies a polynomial lower bound c · β^(-p) at any coarse level k,
    then by exact pushforward invariance (BlockingTower.iterate_ratio_invariant), the identical
    polynomial lower bound holds at level 0 (and at every other level m). -/
theorem blockingTower_poly_lower_bound
    (T : BlockingTower) [∀ k, Fintype (T.Ω k)]
    (Wp Wm : T.Ω 0 → ℝ) (k : ℕ) (c β p : ℝ)
    (hcoarse : c * β ^ (-p) ≤
      (∑ V, T.iterateWeight Wm k V) / (∑ V, T.iterateWeight Wp k V)) :
    c * β ^ (-p) ≤ (∑ U, Wm U) / (∑ U, Wp U) := by
  rwa [T.iterate_ratio_invariant Wp Wm k] at hcoarse

/-- Real-valued opposite-bounds ratio lemma (mirroring OneSidedRatioObstruction):
    a lower bound ZmB ≤ Zm combined with an upper bound 0 < Zp ≤ ZpB implies
    ZmB / ZpB ≤ Zm / Zp. -/
theorem ratio_lower_of_opposite_bounds_real
    {Zp ZpB Zm ZmB : ℝ}
    (hZp_pos : 0 < Zp) (hZp_le : Zp ≤ ZpB)
    (hZmB_nonneg : 0 ≤ ZmB) (hZm_ge : ZmB ≤ Zm) :
    ZmB / ZpB ≤ Zm / Zp := by
  calc ZmB / ZpB
      ≤ ZmB / Zp := div_le_div_of_nonneg_left hZmB_nonneg hZp_pos hZp_le
    _ ≤ Zm / Zp := div_le_div_of_nonneg_right hZm_ge (le_of_lt hZp_pos)

/-- Combining BlockingTower.iterate_ratio_invariant with two-sided polynomial bounds at coarse
    level k (c_m β^(-p_m) ≤ Z_k(-) and 0 < Z_k(+) ≤ c_p β^(-p_p)): the bulk exponents
    cancel to p_m - p_p, yielding (c_m / c_p) β^(-(p_m - p_p)) ≤ Z_0(-) / Z_0(+).
    Achieving a uniform-in-L bound requires controlling both c_m / c_p and p_m - p_p
    uniformly in the lattice size L. -/
theorem blockingTower_poly_ratio_from_opposite_bounds
    (T : BlockingTower) [∀ k, Fintype (T.Ω k)]
    (Wp Wm : T.Ω 0 → ℝ) (k : ℕ)
    (c_m c_p β p_m p_p : ℝ)
    (hβ : 0 < β) (hcm : 0 ≤ c_m)
    (hZp_pos : 0 < ∑ V, T.iterateWeight Wp k V)
    (hZp_le : (∑ V, T.iterateWeight Wp k V) ≤ c_p * β ^ (-p_p))
    (hZm_ge : c_m * β ^ (-p_m) ≤ ∑ V, T.iterateWeight Wm k V) :
    (c_m / c_p) * β ^ (-(p_m - p_p)) ≤ (∑ U, Wm U) / (∑ U, Wp U) := by
  have hratio : (c_m * β ^ (-p_m)) / (c_p * β ^ (-p_p)) ≤
      (∑ V, T.iterateWeight Wm k V) / (∑ V, T.iterateWeight Wp k V) :=
    ratio_lower_of_opposite_bounds_real hZp_pos hZp_le
      (mul_nonneg hcm (le_of_lt (Real.rpow_pos_of_pos hβ _))) hZm_ge
  have hsimp : (c_m * β ^ (-p_m)) / (c_p * β ^ (-p_p)) =
      (c_m / c_p) * β ^ (-(p_m - p_p)) := by
    rw [mul_div_mul_comm, ← Real.rpow_sub hβ]
    congr 2
    ring
  rw [hsimp] at hratio
  exact blockingTower_poly_lower_bound T Wp Wm k (c_m / c_p) β (p_m - p_p) hratio

end BlockingBridge

end TwistEaterLowerBound
end YMNative
