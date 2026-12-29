import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace YMNative
namespace TwistEaterLowerBound

open Finset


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


/-- Any element g ∈ SU(2) commuting with the twist-eater generators i and j
    lies in the center {1, -1} = {±I}. -/
theorem twistEater_centralizer (g : SU2)
    (h1 : g.mul SU2.qi = SU2.qi.mul g)
    (h2 : g.mul SU2.qj = SU2.qj.mul g) :
    g = SU2.one ∨ g = SU2.negOne := by
  have hc : g.c = 0 := by
    have := congrArg SU2.d h1
    simp [SU2.mul, SU2.qi] at this
    linarith
  have hd : g.d = 0 := by
    have := congrArg SU2.c h1
    simp [SU2.mul, SU2.qi] at this
    linarith
  have hb : g.b = 0 := by
    have := congrArg SU2.d h2
    simp [SU2.mul, SU2.qj] at this
    linarith
  have hnorm := g.norm_sq
  rw [hb, hc, hd] at hnorm
  have ha2 : g.a ^ 2 = 1 := by linarith
  have ha : g.a = 1 ∨ g.a = -1 := by
    have hfac : (g.a - 1) * (g.a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  rcases ha with ha1 | ham1
  · left; ext <;> simp [SU2.one, ha1, hb, hc, hd]
  · right; ext <;> simp [SU2.negOne, ham1, hb, hc, hd]

/-- Exact characterization of the twist-eater centralizer: {g ∈ SU(2) | [g,i]=1, [g,j]=1} = {±I}. -/
theorem twistEater_centralizer_iff (g : SU2) :
    (g.mul SU2.qi = SU2.qi.mul g ∧ g.mul SU2.qj = SU2.qj.mul g) ↔
    (g = SU2.one ∨ g = SU2.negOne) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact twistEater_centralizer g h1 h2
  · rintro (rfl | rfl)
    · constructor <;> ext <;> simp [SU2.mul, SU2.one, SU2.qi, SU2.qj]
    · constructor <;> ext <;> simp [SU2.mul, SU2.negOne, SU2.qi, SU2.qj]

end AlgebraicTwistEater


end TwistEaterLowerBound
end YMNative
