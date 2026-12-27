/-
  YMNative/TimeInertiaExclusion.lean
  Structural analysis of unstable intermediate endpoints and of the massless
  continuous spectrum (Δ = 0), via 4D Euclidean time inertia T^t and S³ curvature
  rebound.  Pure Lean 4 (v4.37.0-rc1), ZERO Mathlib.

  HONESTY STATEMENT.  This file does NOT prove the Clay Yang–Mills mass gap.
  Every algebraic, spectral, dynamical and reduction theorem below is proved
  unconditionally.  The genuine non-perturbative 4D SU(2) input is isolated in the
  explicit structure TimeInertiaExclusionFrontier (Part 4), which is a HYPOTHESIS.

  Parts
  1. Transfer-matrix time inertia T^t and non-stationarity of excited modes.
  2. Dynamic rebound vs. fixed-point trapping for discrete RG dynamics.
  3. Structural dichotomy: power-law (massless) decay vs. exponential decay, and the
     near-vacuum sequence characterisation of Δ = 0.
  4. TimeInertiaExclusionFrontier discharging UniformGapWitness and ruling out
     Footnote 2 continuum-limit collapse, with bridges from the disorder route.
-/

import YMNative.Dim4BondMoving

namespace YMNative
namespace TimeInertia

/-! ### 0. Local rational helpers -/

theorem ti_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 : 0 < a⁻¹ := Rat.inv_pos.mpr ha
  have h2 : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hmul : a * (a⁻¹ * b⁻¹) ≤ b * (a⁻¹ * b⁻¹) := by
    have hsub : 0 ≤ (b - a) * (a⁻¹ * b⁻¹) :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.mul_pos h1 h2))
    grind
  have hca : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have hcb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  grind

theorem ti_inv_lt_inv {a b : Rat} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 : 0 < a⁻¹ := Rat.inv_pos.mpr ha
  have h2 : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hmul : a * (a⁻¹ * b⁻¹) < b * (a⁻¹ * b⁻¹) :=
    Rat.mul_lt_mul_of_pos_right hab (Rat.mul_pos h1 h2)
  have hca : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have hcb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have e1 : a * (a⁻¹ * b⁻¹) = b⁻¹ := by rw [← Rat.mul_assoc, hca, Rat.one_mul]
  have e2 : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [Rat.mul_comm a⁻¹, ← Rat.mul_assoc, hcb, Rat.one_mul]
  rw [e1, e2] at hmul
  exact hmul

theorem ti_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by exact_mod_cast h

theorem ti_natCast_succ (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
  rw [Rat.natCast_add]; rfl

theorem ti_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by exact_mod_cast h

/-- Upper bound for the ceiling witness: ratUpperNat q ≤ q + 1 for q > 0. -/
theorem ti_ratUpperNat_le_add_one {q : Rat} (hq : 0 < q) : (ratUpperNat q : Rat) ≤ q + 1 := by
  unfold ratUpperNat
  have hnq : ¬ q ≤ 0 := by grind
  simp only [hnq, ↓reduceIte]
  have hden_pos_nat : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hden_pos : (0 : Rat) < (q.den : Rat) := by exact_mod_cast hden_pos_nat
  have hq_eq : q = (q.num : Rat) / (q.den : Rat) := rat_eq_num_div_den q
  have hne_d : (q.den : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hmul_eq : q * (q.den : Rat) = (q.num : Rat) := by
    calc q * (q.den : Rat) = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := by
          exact congrArg (· * (q.den : Rat)) hq_eq
      _ = (q.num : Rat) := Rat.div_mul_cancel hne_d
  have hnum_pos_rat : (0 : Rat) < (q.num : Rat) := by
    have hmul : 0 < q * (q.den : Rat) := Rat.mul_pos hq hden_pos
    rwa [hmul_eq] at hmul
  have hnum_pos : (0 : Int) < q.num := by exact_mod_cast hnum_pos_rat
  have htoNat : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg (Int.le_of_lt hnum_pos)
  have hdm : q.den * (q.num.toNat / q.den) ≤ q.num.toNat := Nat.mul_div_le _ _
  have hdm_int : (q.den : Int) * ((q.num.toNat / q.den : Nat) : Int) ≤ q.num := by
    rw [← htoNat]; exact_mod_cast hdm
  have hdm_rat : (q.den : Rat) * ((q.num.toNat / q.den : Nat) : Rat) ≤ (q.num : Rat) := by
    have h1 : (((q.den : Int) * ((q.num.toNat / q.den : Nat) : Int) : Int) : Rat) ≤ ((q.num : Int) : Rat) := by
      exact_mod_cast hdm_int
    have e1 : (((q.den : Int) * ((q.num.toNat / q.den : Nat) : Int) : Int) : Rat) =
        (q.den : Rat) * ((q.num.toNat / q.den : Nat) : Rat) := by push_cast; rfl
    have e2 : ((q.num : Int) : Rat) = (q.num : Rat) := by simp
    rw [e1, e2] at h1
    exact h1
  have hinv_nonneg : (0 : Rat) ≤ (q.den : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hden_pos)
  have hdiv_le : ((q.num.toNat / q.den : Nat) : Rat) ≤ q := by
    have h := Rat.mul_le_mul_of_nonneg_right hdm_rat hinv_nonneg
    have hl : (q.den : Rat) * ((q.num.toNat / q.den : Nat) : Rat) * (q.den : Rat)⁻¹ =
        ((q.num.toNat / q.den : Nat) : Rat) := by
      rw [Rat.mul_comm (q.den : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ hne_d, Rat.mul_one]
    have hr : (q.num : Rat) * (q.den : Rat)⁻¹ = q := by
      rw [← hmul_eq, Rat.mul_assoc, Rat.mul_inv_cancel _ hne_d, Rat.mul_one]
    rw [hl, hr] at h
    exact h
  have hs : ((q.num.toNat / q.den + 1 : Nat) : Rat) = ((q.num.toNat / q.den : Nat) : Rat) + 1 :=
    ti_natCast_succ _
  rw [hs]
  grind

/-! ### Exponential model helpers -/

/-- E (n · x) = E(x)^n. -/
theorem ti_E_nat_mul (M : ExpModel) (x : Rat) : ∀ n : Nat, M.E ((n : Rat) * x) = ratPow (M.E x) n
  | 0 => by
    have h : ((0 : Nat) : Rat) * x = 0 := by
      have : ((0 : Nat) : Rat) = 0 := rfl
      rw [this]; grind
    rw [h, M.E_zero]; rfl
  | n + 1 => by
    have h : ((n + 1 : Nat) : Rat) * x = (n : Rat) * x + x := by
      rw [ti_natCast_succ]; grind
    rw [h, M.E_add, ti_E_nat_mul M x n, ratPow_succ]

/-- E is strictly monotone. -/
theorem ti_E_strict_mono (M : ExpModel) {x y : Rat} (hxy : x < y) : M.E x < M.E y := by
  have ht := M.E_convex_tangent x y
  have hpos := M.E_pos x
  have h1 : 0 < M.E x * (y - x) := Rat.mul_pos hpos (by grind)
  have h2 : M.E x < M.E x * (1 + (y - x)) := by grind
  exact rat_lt_of_lt_of_le h2 ht

/-- E (-x) < 1 for x > 0. -/
theorem ti_E_neg_lt_one (M : ExpModel) {x : Rat} (hx : 0 < x) : M.E (-x) < 1 := by
  have h := ti_E_strict_mono M (x := -x) (y := 0) (by grind)
  rwa [M.E_zero] at h

/-- Reflection of an exponential inequality: E a ≤ E b → a ≤ b. -/
theorem ti_le_of_E_le (M : ExpModel) {a b : Rat} (h : M.E a ≤ M.E b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hlt : b < a := rat_lt_of_not_le hn
  have := ti_E_strict_mono M hlt
  grind

/-!
## Part 1 — 4D Transfer-Matrix Time Inertia (T^t) & Non-Stationarity
-/

/-- Finite sum ∑_{i < n} f i. -/
def sumBelow (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) : ∀ n, 0 ≤ sumBelow f n
  | 0 => by show (0:Rat) ≤ 0; grind
  | n + 1 => by
    show 0 ≤ sumBelow f n + f n
    have h1 := sumBelow_nonneg hf n
    have h2 := hf n
    grind

theorem sumBelow_le {f g : Nat → Rat} (h : ∀ i, f i ≤ g i) : ∀ n, sumBelow f n ≤ sumBelow g n
  | 0 => by show (0:Rat) ≤ 0; grind
  | n + 1 => by
    show sumBelow f n + f n ≤ sumBelow g n + g n
    have h1 := sumBelow_le h n
    have h2 := h n
    grind

/-- Bounded version: only indices below n matter. -/
theorem sumBelow_le_below {f g : Nat → Rat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sumBelow f n ≤ sumBelow g n
  | 0, _ => by show (0:Rat) ≤ 0; grind
  | n + 1, h => by
    show sumBelow f n + f n ≤ sumBelow g n + g n
    have h1 := sumBelow_le_below n (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem sumBelow_mul_right (f : Nat → Rat) (c : Rat) :
    ∀ n, sumBelow (fun i => f i * c) n = sumBelow f n * c
  | 0 => by show (0:Rat) = 0 * c; grind
  | n + 1 => by
    show sumBelow (fun i => f i * c) n + f n * c = (sumBelow f n + f n) * c
    rw [sumBelow_mul_right f c n]
    grind

/-- Discrete-time reflection-positive transfer-matrix spectral model:
    vacuum mode 0 with eigenvalue λ₀ = 1 and positive weight, plus nExcited
    excited modes 1 … nExcited with nonnegative weights and eigenvalues in [0, 1]
    (reflection positivity makes T positive self-adjoint and contractive). -/
structure TransferSpectrum where
  nExcited : Nat
  w : Nat → Rat
  lam : Nat → Rat
  w_nonneg : ∀ _i, 0 ≤ w _i
  w_vac_pos : 0 < w 0
  lam_vac : lam 0 = 1
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_le_one : ∀ i, lam i ≤ 1

/-- Connected two-point correlator G_conn(t) = ∑_{i ≥ 1} w_i λ_i^t. -/
def TransferSpectrum.Gconn (S : TransferSpectrum) (t : Nat) : Rat :=
  sumBelow (fun i => S.w (i + 1) * ratPow (S.lam (i + 1)) t) S.nExcited

theorem TransferSpectrum.Gconn_nonneg (S : TransferSpectrum) (t : Nat) : 0 ≤ S.Gconn t :=
  sumBelow_nonneg (f := fun i => S.w (i + 1) * ratPow (S.lam (i + 1)) t)
    (fun i => Rat.mul_nonneg (S.w_nonneg (i + 1)) (ratPow_nonneg (S.lam_nonneg (i + 1)) _)) _

/-- Time inertia of a mode: λ^{t+1} = λ^t · λ. -/
theorem time_inertia_step (lam : Rat) (t : Nat) : ratPow lam (t + 1) = ratPow lam t * lam := rfl

/-- Strict decay per Euclidean time step for an excited mode 0 < λ < 1. -/
theorem time_inertia_strict_decay {lam : Rat} (h0 : 0 < lam) (h1 : lam < 1) (t : Nat) :
    ratPow lam (t + 1) < ratPow lam t := by
  rw [ratPow_succ]
  have hp := ratPow_pos h0 t
  have := Rat.mul_lt_mul_of_pos_left h1 hp
  grind

/-- Non-strict decay per step for 0 ≤ λ ≤ 1. -/
theorem time_inertia_decay {lam : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (t : Nat) :
    ratPow lam (t + 1) ≤ ratPow lam t := by
  rw [ratPow_succ]
  have hp := ratPow_nonneg h0 t
  have := Rat.mul_le_mul_of_nonneg_left h1 hp
  grind

/-- 0 ≤ λ^t ≤ λ for t ≥ 1, 0 ≤ λ ≤ 1 (the stated "λ^t ≤ λ^t" bound is the trivial
    reflexive one; this is the informative version). -/
theorem time_inertia_le_lam {lam : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {t : Nat} (ht : 1 ≤ t) :
    0 ≤ ratPow lam t ∧ ratPow lam t ≤ lam :=
  ⟨ratPow_nonneg h0 t, ratPow_le_self_of_unit h0 h1 ht⟩

theorem time_inertia_nonneg_le_one {lam : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (t : Nat) :
    0 ≤ ratPow lam t ∧ ratPow lam t ≤ 1 := by
  refine ⟨ratPow_nonneg h0 t, ?_⟩
  have := ratPow_mono_base h0 h1 t
  rwa [ratPow_one_base] at this

/-- Antitone in time: s ≤ t → λ^t ≤ λ^s for 0 ≤ λ ≤ 1. -/
theorem time_inertia_antitone {lam : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {s t : Nat} (hst : s ≤ t) :
    ratPow lam t ≤ ratPow lam s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [ratPow_add_exp]
  have hs := ratPow_nonneg h0 s
  have hd1 : ratPow lam d ≤ 1 := (time_inertia_nonneg_le_one h0 h1 d).2
  have h2 := Rat.mul_le_mul_of_nonneg_left hd1 hs
  grind

/-- Explicit finite time after which λ^t < ε, for 0 ≤ λ < 1, ε > 0. -/
def timeInertiaHorizon (lam ε : Rat) : Nat :=
  if lam ≤ 0 then 1 else ratUpperNat ((1 / ε) / ((1 - lam) / lam)) + 1

/-- Iterated Time-Inertia Vanishing: every excited mode with 0 ≤ λ < 1 satisfies
    λ^t < ε for all t beyond an explicit finite horizon, for every ε > 0.
    Hence no excited (in particular no intermediate) mode with λ < 1 is stationary
    under Euclidean time evolution. -/
theorem time_inertia_eventually_small {lam ε : Rat} (h0 : 0 ≤ lam) (h1 : lam < 1) (hε : 0 < ε) :
    ∀ t : Nat, timeInertiaHorizon lam ε ≤ t → ratPow lam t < ε := by
  intro t ht
  by_cases hz : lam ≤ 0
  · have hl0 : lam = 0 := by grind
    subst hl0
    have ht1 : 1 ≤ t := by unfold timeInertiaHorizon at ht; simpa using ht
    rw [ratPow_zero_base ht1]
    exact hε
  · have hpos : 0 < lam := rat_lt_of_not_le hz
    let δ : Rat := (1 - lam) / lam
    have hδ : 0 < δ := rat_div_pos (by grind) hpos
    unfold timeInertiaHorizon at ht
    simp only [hz, ↓reduceIte] at ht
    have hup : (1 / ε) / δ ≤ (ratUpperNat ((1 / ε) / δ) : Rat) := rat_le_ratUpperNat _
    have htR : (ratUpperNat ((1 / ε) / δ) : Rat) + 1 ≤ (t : Rat) := by
      have := ti_natCast_le ht
      rwa [ti_natCast_succ] at this
    have ht1 : 1 ≤ t := by omega
    have htpos : (0 : Rat) < (t : Rat) := ti_natCast_pos (by omega)
    have hbound := ratPow_sub_unit_upper_bound hpos h1 t
    have htδ : (1 / ε) < (t : Rat) * δ := by
      have hlt : (1 / ε) / δ < (t : Rat) := by grind
      have hmul := Rat.mul_lt_mul_of_pos_right hlt hδ
      have hcancel : (1 / ε) / δ * δ = 1 / ε := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hδ), Rat.mul_one]
      rw [hcancel] at hmul
      exact hmul
    have hD : 0 < 1 + (t : Rat) * δ := by
      have := Rat.mul_pos htpos hδ
      grind
    have hinvε_pos : 0 < 1 / ε := rat_div_pos (by decide) hε
    have hlt2 : 1 / (1 + (t : Rat) * δ) < ε := by
      have hεt : 1 / ε < 1 + (t : Rat) * δ := by grind
      have hinv := ti_inv_lt_inv hinvε_pos hεt
      have hcancel : (1 / ε)⁻¹ = ε := by
        rw [Rat.div_def, Rat.one_mul, Rat.inv_inv]
      rw [hcancel] at hinv
      rw [Rat.div_def, Rat.one_mul]
      exact hinv
    have hb' : ratPow lam t ≤ 1 / (1 + (t : Rat) * δ) := hbound
    exact rat_lt_of_le_of_lt hb' hlt2

/-- The vacuum mode λ = 1 is the only stationary one: 1^t = 1 for all t. -/
theorem vacuum_mode_stationary (t : Nat) : ratPow 1 t = 1 := ratPow_one_base t

/-- A mode is stationary under time inertia (λ^{t+1} = λ^t for all t ≥ 1 ... ) only in the
    degenerate cases.  Precise form: if 0 ≤ λ ≤ 1 and λ^{t+1} = λ^t for some t, then either
    λ = 1 or λ^t = 0. -/
theorem stationary_mode_dichotomy {lam : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {t : Nat}
    (hst : ratPow lam (t + 1) = ratPow lam t) : lam = 1 ∨ ratPow lam t = 0 := by
  by_cases hl : lam = 1
  · exact Or.inl hl
  · right
    have hlt : lam < 1 := by grind
    by_cases hz : lam ≤ 0
    · have hl0 : lam = 0 := by grind
      subst hl0
      rw [ratPow_zero_base (by omega)] at hst
      exact hst.symm
    · have hpos : 0 < lam := rat_lt_of_not_le hz
      have := time_inertia_strict_decay hpos hlt t
      grind

/-! ### Transfer-matrix gap theorem -/

/-- Uniform spectral ceiling λ_max on the excited sector Ω⊥: ∀ i ≥ 1, λ_i ≤ λ_max. -/
def TransferSpectrum.ExcitedCeiling (S : TransferSpectrum) (lamMax : Rat) : Prop :=
  ∀ i : Nat, i < S.nExcited → S.lam (i + 1) ≤ lamMax

/-- Transfer-Matrix Gap Theorem: a uniform excited ceiling 0 ≤ λ_max gives
    G_conn(t) ≤ G_conn(0) · λ_max^t for every t, without computing individual
    excited states or intermediate crossover details. -/
theorem transfer_matrix_gap {S : TransferSpectrum} {lamMax : Rat} (_hl0 : 0 ≤ lamMax)
    (hceil : S.ExcitedCeiling lamMax) (t : Nat) :
    S.Gconn t ≤ S.Gconn 0 * ratPow lamMax t := by
  unfold TransferSpectrum.Gconn
  have hpt : ∀ i, i < S.nExcited → S.w (i + 1) * ratPow (S.lam (i + 1)) t ≤
      S.w (i + 1) * ratPow (S.lam (i + 1)) 0 * ratPow lamMax t := by
    intro i hi
    have hle : ratPow (S.lam (i + 1)) t ≤ ratPow lamMax t :=
      ratPow_mono_base (S.lam_nonneg _) (hceil i hi) t
    have hw := S.w_nonneg (i + 1)
    have hm := Rat.mul_le_mul_of_nonneg_left hle hw
    have e0 : ratPow (S.lam (i + 1)) 0 = 1 := rfl
    rw [e0]
    grind
  have hs := sumBelow_le_below S.nExcited hpt
  rw [sumBelow_mul_right] at hs
  exact hs

/-- Exponential clustering from the transfer-matrix gap: if the excited ceiling satisfies
    λ_max ≤ E(-Δ) for a mass Δ, then G_conn(t) ≤ G_conn(0) · E(-Δ · t). -/
theorem transfer_matrix_exponential_clustering (M : ExpModel) {S : TransferSpectrum}
    {lamMax Δ : Rat} (hl0 : 0 ≤ lamMax) (hceil : S.ExcitedCeiling lamMax)
    (hΔ : lamMax ≤ M.E (-Δ)) (t : Nat) :
    S.Gconn t ≤ S.Gconn 0 * M.E (-Δ * (t : Rat)) := by
  have h1 := transfer_matrix_gap hl0 hceil t
  have h2 : ratPow lamMax t ≤ ratPow (M.E (-Δ)) t := ratPow_mono_base hl0 hΔ t
  have h3 : ratPow (M.E (-Δ)) t = M.E (-Δ * (t : Rat)) := by
    rw [← ti_E_nat_mul]
    congr 1
    grind
  rw [h3] at h2
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (S.Gconn_nonneg 0)
  exact Rat.le_trans h1 h4

/-- A ceiling λ_max ≤ E(-Δ) with Δ > 0 is strictly sub-unit. -/
theorem ceiling_lt_one_of_gap (M : ExpModel) {lamMax Δ : Rat} (hΔ : 0 < Δ)
    (hle : lamMax ≤ M.E (-Δ)) : lamMax < 1 :=
  rat_lt_of_le_of_lt hle (ti_E_neg_lt_one M hΔ)

/-- Conversely a strictly sub-unit ceiling 0 < λ_max < 1 is bounded by E(-Δ) for the
    explicit positive mass Δ = (1 - λ_max)/λ_max ... in the form λ_max ≤ 1/(1+Δ) ≤ E(-Δ)
    is not needed; instead: λ_max < 1 gives eventual decay of G_conn below any ε > 0
    (provided G_conn(0) is controlled), stated next. -/
theorem transfer_gap_correlator_eventually_small {S : TransferSpectrum} {lamMax ε : Rat}
    (hl0 : 0 ≤ lamMax) (hl1 : lamMax < 1) (hceil : S.ExcitedCeiling lamMax) (hε : 0 < ε) :
    ∃ t₀ : Nat, ∀ t : Nat, t₀ ≤ t → S.Gconn t < ε := by
  let G0 := S.Gconn 0
  by_cases hG : G0 ≤ 0
  · refine ⟨0, fun t _ => ?_⟩
    have h1 := transfer_matrix_gap hl0 hceil t
    have h2 : G0 * ratPow lamMax t ≤ 0 :=
      (by
        have := Rat.mul_le_mul_of_nonneg_right hG (ratPow_nonneg hl0 t)
        grind)
    grind
  · have hGpos : 0 < G0 := rat_lt_of_not_le hG
    have hεG : 0 < ε / G0 := rat_div_pos hε hGpos
    refine ⟨timeInertiaHorizon lamMax (ε / G0), fun t ht => ?_⟩
    have hsmall := time_inertia_eventually_small hl0 hl1 hεG t ht
    have h1 := transfer_matrix_gap hl0 hceil t
    have h2 := Rat.mul_lt_mul_of_pos_left hsmall hGpos
    have h3 : G0 * (ε / G0) = ε := by
      rw [Rat.mul_comm, Rat.div_mul_cancel (rat_ne_zero_of_pos hGpos)]
    rw [h3] at h2
    exact rat_lt_of_le_of_lt h1 h2


/-!
## Part 2 — Dynamic Rebound vs. Fixed-Point Trapping
-/

/-- Iteration of a discrete scale-evolution map F: g_{k+1} = F(g_k). -/
def iterateMap (F : Rat → Rat) : Nat → Rat → Rat
  | 0, g => g
  | k + 1, g => F (iterateMap F k g)

theorem iterateMap_succ (F : Rat → Rat) (k : Nat) (g : Rat) :
    iterateMap F (k + 1) g = iterateMap F k (F g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    show F (iterateMap F (k + 1) g) = iterateMap F (k + 1) (F g)
    rw [ih g]
    rfl

/-- iterateMap F (k + j) g = iterateMap F j (iterateMap F k g). -/
theorem iterateMap_add (F : Rat → Rat) (j : Nat) :
    ∀ (k : Nat) (g : Rat), iterateMap F (k + j) g = iterateMap F j (iterateMap F k g) := by
  induction j with
  | zero => intro k g; rw [Nat.add_zero]; rfl
  | succ j ih =>
    intro k g
    rw [← Nat.add_assoc]
    show F (iterateMap F (k + j) g) = F (iterateMap F j (iterateMap F k g))
    rw [ih k g]

/-- Explicit escape horizon for a uniform positive drift δ on a region of width W. -/
def driftHorizon (W δ : Rat) : Nat := ratUpperNat (W / δ) + 1

/-- Core drift lemma: if F(g) ≥ g + δ (δ > 0) whenever the current value is ≤ b and ≥ a,
    and the trajectory starts at g₀ ≥ a, then as long as it has not passed b it grows
    linearly: either some earlier value exceeded b, or g_k ≥ g₀ + k δ. -/
theorem drift_linear_growth {F : Rat → Rat} {a b δ g₀ : Rat} (hδ : 0 < δ) (hg₀ : a ≤ g₀)
    (hdrift : ∀ g : Rat, a ≤ g → g ≤ b → g + δ ≤ F g) :
    ∀ k : Nat, (∃ j : Nat, j ≤ k ∧ b < iterateMap F j g₀) ∨
      g₀ + (k : Rat) * δ ≤ iterateMap F k g₀ := by
  intro k
  induction k with
  | zero =>
    right
    show g₀ + ((0 : Nat) : Rat) * δ ≤ g₀
    have : ((0 : Nat) : Rat) = 0 := rfl
    rw [this]; grind
  | succ k ih =>
    rcases ih with ⟨j, hj, hbj⟩ | hlin
    · exact Or.inl ⟨j, by omega, hbj⟩
    · by_cases hb : b < iterateMap F k g₀
      · exact Or.inl ⟨k, by omega, hb⟩
      · right
        have hkb : iterateMap F k g₀ ≤ b := by grind
        have hka : a ≤ iterateMap F k g₀ := by
          have : 0 ≤ (k : Rat) * δ := Rat.mul_nonneg (rat_nat_nonneg k) (Rat.le_of_lt hδ)
          grind
        have hd := hdrift _ hka hkb
        show g₀ + ((k + 1 : Nat) : Rat) * δ ≤ F (iterateMap F k g₀)
        rw [ti_natCast_succ]
        grind

/-- Exit bound: under a uniform drift δ > 0 on [a, b], any trajectory starting at g₀ ≥ a
    exceeds b within driftHorizon (b - a) δ steps. -/
theorem drift_exits_region {F : Rat → Rat} {a b δ g₀ : Rat} (hδ : 0 < δ) (hg₀ : a ≤ g₀)
    (hdrift : ∀ g : Rat, a ≤ g → g ≤ b → g + δ ≤ F g) :
    ∃ j : Nat, j ≤ driftHorizon (b - a) δ ∧ b < iterateMap F j g₀ := by
  let K := driftHorizon (b - a) δ
  rcases drift_linear_growth hδ hg₀ hdrift K with h | hlin
  · exact h
  · refine ⟨K, Nat.le_refl _, ?_⟩
    by_cases hW : b - a ≤ 0
    · have hK1 : 1 ≤ K := by
        show 1 ≤ ratUpperNat ((b - a) / δ) + 1
        omega
      have hKpos : (0 : Rat) < (K : Rat) := ti_natCast_pos (by omega)
      have hKδ : 0 < (K : Rat) * δ := Rat.mul_pos hKpos hδ
      grind
    · have hWpos : 0 < b - a := rat_lt_of_not_le hW
      have hq : 0 < (b - a) / δ := rat_div_pos hWpos hδ
      have hup : (b - a) / δ ≤ (ratUpperNat ((b - a) / δ) : Rat) := rat_le_ratUpperNat _
      have hK : (ratUpperNat ((b - a) / δ) : Rat) + 1 = (K : Rat) := by
        show _ = ((ratUpperNat ((b - a) / δ) + 1 : Nat) : Rat)
        rw [ti_natCast_succ]
      have hgt : (b - a) / δ < (K : Rat) := by rw [← hK]; grind
      have hmul := Rat.mul_lt_mul_of_pos_right hgt hδ
      have hcancel : (b - a) / δ * δ = b - a := Rat.div_mul_cancel (rat_ne_zero_of_pos hδ)
      rw [hcancel] at hmul
      -- g₀ + K δ > g₀ + (b - a) ≥ b
      have : b ≤ g₀ + (b - a) := by grind
      grind

/-- No-Trap Theorem for an unstable intermediate region [g_a, g_b]:
    if the dynamics has a strictly positive drift F(g) ≥ g + δ (δ > 0) throughout
    [g_a, g_b] (in particular no fixed point there), then EVERY trajectory that is at some
    time inside [g_a, g_b] leaves the region to the right within an explicit number of
    steps: it can never terminate inside [g_a, g_b]. -/
theorem no_trap_unstable_intermediate {F : Rat → Rat} {ga gb δ : Rat} (hδ : 0 < δ)
    (hdrift : ∀ g : Rat, ga ≤ g → g ≤ gb → g + δ ≤ F g)
    (g₀ : Rat) (k₀ : Nat) (hin_lo : ga ≤ iterateMap F k₀ g₀) :
    ∃ j : Nat, j ≤ driftHorizon (gb - ga) δ ∧ gb < iterateMap F (k₀ + j) g₀ := by
  obtain ⟨j, hj, hbj⟩ := drift_exits_region (F := F) (b := gb) hδ hin_lo hdrift
  refine ⟨j, hj, ?_⟩
  rw [iterateMap_add]
  exact hbj

/-- Consequence: the trajectory cannot stay in [g_a, g_b] for all times after entering. -/
theorem unstable_intermediate_not_endpoint {F : Rat → Rat} {ga gb δ : Rat} (hδ : 0 < δ)
    (hdrift : ∀ g : Rat, ga ≤ g → g ≤ gb → g + δ ≤ F g)
    (g₀ : Rat) (k₀ : Nat) (hin_lo : ga ≤ iterateMap F k₀ g₀) :
    ¬ (∀ k : Nat, k₀ ≤ k → iterateMap F k g₀ ≤ gb) := by
  intro hall
  obtain ⟨j, _, hbj⟩ := no_trap_unstable_intermediate hδ hdrift g₀ k₀ hin_lo
  have := hall (k₀ + j) (by omega)
  grind

/-- No fixed point inside a region with strictly positive drift. -/
theorem drift_no_fixed_point {F : Rat → Rat} {ga gb δ : Rat} (hδ : 0 < δ)
    (hdrift : ∀ g : Rat, ga ≤ g → g ≤ gb → g + δ ≤ F g) :
    ∀ g : Rat, ga ≤ g → g ≤ gb → F g ≠ g := by
  intro g h1 h2 heq
  have := hdrift g h1 h2
  grind

/-- Unstable UV repeller at g = 0 (cubic form): if F(g) ≥ g + c·g³ for all g > 0 (c > 0),
    then every trajectory starting at g₀ > 0 passes any threshold g₁ in an explicit finite
    number of steps.  So g = 0 cannot be an IR endpoint of a trajectory starting at g₀ > 0. -/
theorem uv_repeller_cubic_escapes {F : Rat → Rat} {c g₀ g₁ : Rat} (hc : 0 < c) (hg₀ : 0 < g₀)
    (hrep : ∀ g : Rat, 0 < g → g + c * (g * g * g) ≤ F g) :
    ∃ j : Nat, j ≤ driftHorizon (g₁ - g₀) (c * (g₀ * g₀ * g₀)) ∧ g₁ < iterateMap F j g₀ := by
  have hcube : 0 < g₀ * g₀ * g₀ := Rat.mul_pos (Rat.mul_pos hg₀ hg₀) hg₀
  have hδ : 0 < c * (g₀ * g₀ * g₀) := Rat.mul_pos hc hcube
  apply drift_exits_region (a := g₀) hδ (Rat.le_refl)
  intro g hg hg1
  have hr := hrep g (by grind)
  have hg2 : g₀ * g₀ ≤ g * g :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hg (Rat.le_of_lt hg₀))
        (Rat.mul_le_mul_of_nonneg_left hg (by grind))
  have hg3 : g₀ * g₀ * g₀ ≤ g * g * g :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hg2 (Rat.le_of_lt hg₀))
      (Rat.mul_le_mul_of_nonneg_left hg (Rat.mul_nonneg (by grind) (by grind)))
  have := Rat.mul_le_mul_of_nonneg_left hg3 (Rat.le_of_lt hc)
  grind

/-- Unstable UV repeller, uniform-repulsion form: if F(g) ≥ g + δ (δ > 0) on (0, g₁],
    every trajectory starting at g₀ > 0 passes g₁ in finitely many explicit steps. -/
theorem uv_repeller_uniform_escapes {F : Rat → Rat} {δ g₀ g₁ : Rat} (hδ : 0 < δ) (hg₀ : 0 < g₀)
    (hrep : ∀ g : Rat, 0 < g → g ≤ g₁ → g + δ ≤ F g) :
    ∃ j : Nat, j ≤ driftHorizon (g₁ - g₀) δ ∧ g₁ < iterateMap F j g₀ :=
  drift_exits_region (a := g₀) hδ (Rat.le_refl) (fun g hg hgb => hrep g (by grind) hgb)

/-- The cubic asymptotic-freedom rebound of pure SU(2) in the variable g = u (one-loop
    β(u) = -b₀ u², discrete step δ_RG: u ↦ u + δ_RG b₀ u²) is covered by the uniform form
    only on intervals away from 0, and by the curvature rebound theorem of
    CurvatureRebound.lean globally; we record the link: pure SU(N) escapes u = 0. -/
theorem pure_su2_rg_escapes_zero {u₀ U_strong : Rat} (hu₀ : 0 < u₀) :
    ∀ k : Nat, reboundStepWitness 1 (b0_suN 2 0) u₀ U_strong ≤ k →
      U_strong ≤ rgFlow (beta2_suN 2 0) 1 k u₀ :=
  pure_suN_rg_rebounds_to_strong_coupling (N := 2) (δ := 1) (by decide) (by decide) hu₀

/-- Contrast: a genuine fixed point F(g*) = g* traps its trajectory forever. -/
theorem fixed_point_traps {F : Rat → Rat} {gstar : Rat} (hfix : F gstar = gstar) :
    ∀ k : Nat, iterateMap F k gstar = gstar := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show F (iterateMap F k gstar) = gstar
    rw [ih, hfix]

/-- A stationary transfer eigenvalue λ = 1 (marginal / massless mode) has no time-inertia
    decay: its contribution w · 1^t = w stays constant, i.e. Δ = 0. -/
theorem marginal_mode_no_decay (w : Nat → Rat) (t : Nat) : w t * ratPow 1 t = w t := by
  rw [ratPow_one_base]; grind

/-- Conformal-window witness (Banks–Zaks): for b₀ > 0, b₁ < 0 the 2-loop beta function
    has an IR fixed point u* = -b₀/b₁ > 0 with β₂(u*) = 0, hence the RG step map
    u ↦ u + δ(-β₂(u)) fixes u*, and the constant trajectory stays there forever. -/
theorem banks_zaks_fixed_point_trapped {b0 b1 δ : Rat} (hb0 : 0 < b0) (hb1 : b1 < 0) :
    0 < banksZaksFixedPoint b0 b1 ∧
    beta2Of b0 b1 (banksZaksFixedPoint b0 b1) = 0 ∧
    ∀ k : Nat, rgFlow (beta2Of b0 b1) δ k (banksZaksFixedPoint b0 b1) = banksZaksFixedPoint b0 b1 := by
  obtain ⟨hpos, hzero⟩ := conformal_window_ir_fixed_point hb0 hb1
  refine ⟨hpos, hzero, fun k => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    show rgFlow (beta2Of b0 b1) δ k (banksZaksFixedPoint b0 b1) +
      δ * (-beta2Of b0 b1 (rgFlow (beta2Of b0 b1) δ k (banksZaksFixedPoint b0 b1))) = _
    rw [ih, hzero]
    grind


/-!
## Part 3 — Structural Dichotomy: Massless Power-Law Decay vs. Exponential Decay
-/

/-- Power-law decay profile c / (1 + t)^p (massless continuous spectrum signature). -/
def powerLaw (c : Rat) (p t : Nat) : Rat := c / ratPow ((t : Rat) + 1) p

theorem one_add_nat_pos (t : Nat) : (0 : Rat) < (t : Rat) + 1 := rat_natSucc_pos t

theorem ratPow_one_add_nat_pos (t p : Nat) : 0 < ratPow ((t : Rat) + 1) p :=
  ratPow_pos (one_add_nat_pos t) p

theorem powerLaw_pos {c : Rat} (hc : 0 < c) (p t : Nat) : 0 < powerLaw c p t :=
  rat_div_pos hc (ratPow_one_add_nat_pos t p)

/-- 1 ≤ (1 + t)^p. -/
theorem one_le_ratPow_one_add (t p : Nat) : 1 ≤ ratPow ((t : Rat) + 1) p := by
  have h := ratPow_mono_base (a := 1) (b := (t : Rat) + 1) (by decide)
    (by have := rat_nat_nonneg t; grind) p
  rwa [ratPow_one_base] at h

/-- Explicit time at which G₀ · λ^t drops below c / (1 + t)^p. -/
def powerLawBeatTime (G0 c lam : Rat) (p : Nat) : Nat :=
  if lam ≤ 0 then 1
  else
    let m := p + 1
    let δ := (1 - lam) / lam
    let A := (if 0 < G0 then G0 else 1) * ratPow ((m : Rat) + 1) p
    m * (ratUpperNat (A / (c * ratPow δ m)) + 1)

/-- Power-Law Beats Exponential Decay (constructive, over Rat): for every G₀, c > 0,
    p and 0 ≤ λ < 1 there is an explicit time t with G₀ · λ^t < c / (1 + t)^p.
    Hence no correlator bounded by G₀ λ_max^t with λ_max < 1 can follow a power-law
    (massless) lower envelope for all times. -/
theorem power_law_beats_exponential {G0 c lam : Rat} (hc : 0 < c) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (p : Nat) :
    G0 * ratPow lam (powerLawBeatTime G0 c lam p) < powerLaw c p (powerLawBeatTime G0 c lam p) := by
  by_cases hz : lam ≤ 0
  · have hl : lam = 0 := by grind
    subst hl
    have ht : powerLawBeatTime G0 c 0 p = 1 := by
      unfold powerLawBeatTime; simp
    rw [ht, ratPow_zero_base (by omega)]
    have := powerLaw_pos hc p 1
    grind
  · have hlpos : 0 < lam := rat_lt_of_not_le hz
    let m := p + 1
    let δ := (1 - lam) / lam
    have hδ : 0 < δ := rat_div_pos (by grind) hlpos
    let G0' := if 0 < G0 then G0 else 1
    have hG0' : 0 < G0' := by
      show 0 < (if 0 < G0 then G0 else 1)
      split
      · assumption
      · decide
    have hG0_le : G0 ≤ G0' := by
      show G0 ≤ (if 0 < G0 then G0 else 1)
      split
      · exact Rat.le_refl
      · rename_i h; grind
    let A := G0' * ratPow ((m : Rat) + 1) p
    have hA : 0 < A := Rat.mul_pos hG0' (ratPow_pos (by have := rat_nat_nonneg m; grind) p)
    let s := ratUpperNat (A / (c * ratPow δ m)) + 1
    have hs1 : 1 ≤ s := by show 1 ≤ ratUpperNat _ + 1; omega
    have hspos : (0 : Rat) < (s : Rat) := ti_natCast_pos (by omega)
    have ht : powerLawBeatTime G0 c lam p = m * s := by
      unfold powerLawBeatTime
      simp only [hz, ↓reduceIte]
      rfl
    rw [ht]
    -- lower bound on s
    have hden : 0 < c * ratPow δ m := Rat.mul_pos hc (ratPow_pos hδ m)
    have hq : 0 < A / (c * ratPow δ m) := rat_div_pos hA hden
    have hup : A / (c * ratPow δ m) ≤ (ratUpperNat (A / (c * ratPow δ m)) : Rat) :=
      rat_le_ratUpperNat _
    have hs_gt : A / (c * ratPow δ m) < (s : Rat) := by
      have : ((s : Nat) : Rat) = (ratUpperNat (A / (c * ratPow δ m)) : Rat) + 1 :=
        ti_natCast_succ _
      rw [this]; grind
    have hkey : A < (s : Rat) * (c * ratPow δ m) := by
      have := Rat.mul_lt_mul_of_pos_right hs_gt hden
      have hcancel : A / (c * ratPow δ m) * (c * ratPow δ m) = A :=
        Rat.div_mul_cancel (rat_ne_zero_of_pos hden)
      rw [hcancel] at this
      exact this
    -- λ^(m s) bound
    have hlam_s : ratPow lam s ≤ 1 / (1 + (s : Rat) * δ) := ratPow_sub_unit_upper_bound hlpos hl1 s
    have hD : 0 < 1 + (s : Rat) * δ := by
      have := Rat.mul_pos hspos hδ; grind
    have hsδ_pos : 0 < (s : Rat) * δ := Rat.mul_pos hspos hδ
    have hlam_s2 : ratPow lam s ≤ 1 / ((s : Rat) * δ) :=
      Rat.le_trans hlam_s (by
        rw [Rat.div_def, Rat.div_def]
        have := ti_inv_le_inv hsδ_pos (show (s : Rat) * δ ≤ 1 + (s : Rat) * δ by grind)
        grind)
    have hpow : ratPow lam (m * s) = ratPow (ratPow lam s) m := by rw [ratPow_mul_exp, Nat.mul_comm]
    have hpow_le : ratPow lam (m * s) ≤ ratPow (1 / ((s : Rat) * δ)) m := by
      rw [hpow]
      exact ratPow_mono_base (ratPow_nonneg hl0 s) hlam_s2 m
    have hinv_pow : ratPow (1 / ((s : Rat) * δ)) m * ratPow ((s : Rat) * δ) m = 1 := by
      rw [← ratPow_mul_base]
      have : 1 / ((s : Rat) * δ) * ((s : Rat) * δ) = 1 := by
        rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hsδ_pos)]
      rw [this, ratPow_one_base]
    have hsδ_pow : ratPow ((s : Rat) * δ) m = ratPow (s : Rat) m * ratPow δ m :=
      ratPow_mul_base _ _ _
    -- polynomial comparison
    have hms : ((m * s : Nat) : Rat) + 1 ≤ ((m : Rat) + 1) * (s : Rat) := by
      rw [Rat.natCast_mul]
      have h1 : (1 : Rat) ≤ (s : Rat) := by
        have := ti_natCast_le hs1
        simpa using this
      grind
    have hpoly : ratPow (((m * s : Nat) : Rat) + 1) p ≤
        ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p := by
      have := ratPow_mono_base (Rat.le_of_lt (one_add_nat_pos _)) hms p
      rwa [ratPow_mul_base] at this
    -- assemble: show G0 λ^t · (1+t)^p < c
    have hP_pos := ratPow_one_add_nat_pos (m * s) p
    have hgoal_iff : G0 * ratPow lam (m * s) < c / ratPow (((m * s : Nat) : Rat) + 1) p ↔
        G0 * ratPow lam (m * s) * ratPow (((m * s : Nat) : Rat) + 1) p < c := by
      constructor
      · intro h
        have := Rat.mul_lt_mul_of_pos_right h hP_pos
        rwa [Rat.div_mul_cancel (rat_ne_zero_of_pos hP_pos)] at this
      · intro h
        have hinv := Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hP_pos)
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hP_pos), Rat.mul_one] at hinv
        rw [Rat.div_def]
        exact hinv
    show G0 * ratPow lam (m * s) < powerLaw c p (m * s)
    unfold powerLaw
    rw [hgoal_iff]
    -- upper bound the left side by G0' · (1/(sδ))^m · ((m+1) s)^p
    have hlam_nn := ratPow_nonneg hl0 (m * s)
    by_cases hG : G0 ≤ 0
    · have h1 : G0 * ratPow lam (m * s) ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right hG hlam_nn
        grind
      have h2 : G0 * ratPow lam (m * s) * ratPow (((m * s : Nat) : Rat) + 1) p ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hP_pos)
        grind
      grind
    · have hGpos : 0 < G0 := rat_lt_of_not_le hG
      -- G0 λ ≤ G0' / (s δ)^m
      have hinvδm_pos : 0 < ratPow (1 / ((s : Rat) * δ)) m := ratPow_pos (rat_div_pos (by decide) hsδ_pos) m
      have step1 : G0 * ratPow lam (m * s) ≤ G0' * ratPow (1 / ((s : Rat) * δ)) m := by
        have a1 : G0 * ratPow lam (m * s) ≤ G0 * ratPow (1 / ((s : Rat) * δ)) m :=
          Rat.mul_le_mul_of_nonneg_left hpow_le (Rat.le_of_lt hGpos)
        have a2 : G0 * ratPow (1 / ((s : Rat) * δ)) m ≤ G0' * ratPow (1 / ((s : Rat) * δ)) m :=
          Rat.mul_le_mul_of_nonneg_right hG0_le (Rat.le_of_lt hinvδm_pos)
        exact Rat.le_trans a1 a2
      have step2 : G0 * ratPow lam (m * s) * ratPow (((m * s : Nat) : Rat) + 1) p ≤
          G0' * ratPow (1 / ((s : Rat) * δ)) m *
            (ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p) := by
        have b1 := Rat.mul_le_mul_of_nonneg_right step1 (Rat.le_of_lt hP_pos)
        have lhs_nn : 0 ≤ G0' * ratPow (1 / ((s : Rat) * δ)) m :=
          Rat.mul_nonneg (Rat.le_of_lt hG0') (Rat.le_of_lt hinvδm_pos)
        have b2 := Rat.mul_le_mul_of_nonneg_left hpoly lhs_nn
        exact Rat.le_trans b1 b2
      -- multiply by (s δ)^m > 0 and compare
      have hsd_pow_pos : 0 < ratPow ((s : Rat) * δ) m := ratPow_pos hsδ_pos m
      have hsp_eq : ratPow (s : Rat) m = ratPow (s : Rat) p * (s : Rat) := by
        show ratPow (s : Rat) (p + 1) = _
        rw [ratPow_succ]
      -- RHS · (sδ)^m = A · s
      have hrhs : G0' * ratPow (1 / ((s : Rat) * δ)) m *
            (ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p) * ratPow ((s : Rat) * δ) m =
          A * ratPow (s : Rat) p := by
        rw [hsδ_pow]
        have e : ratPow (1 / ((s : Rat) * δ)) m * (ratPow (s : Rat) m * ratPow δ m) =
            1 := by
          rw [← hsδ_pow, hinv_pow]
        show _ = G0' * ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p
        calc G0' * ratPow (1 / ((s : Rat) * δ)) m *
            (ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p) *
            (ratPow (s : Rat) m * ratPow δ m)
            = G0' * ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p *
              (ratPow (1 / ((s : Rat) * δ)) m * (ratPow (s : Rat) m * ratPow δ m)) := by grind
          _ = G0' * ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p * 1 := by rw [e]
          _ = G0' * ratPow ((m : Rat) + 1) p * ratPow (s : Rat) p := by grind
      -- c · (sδ)^m = c δ^m s^m = c δ^m s^p s
      have hcrhs : c * ratPow ((s : Rat) * δ) m = c * ratPow δ m * (ratPow (s : Rat) p * (s : Rat)) := by
        rw [hsδ_pow, ← hsp_eq]; grind
      have hcmp : A * ratPow (s : Rat) p < c * ratPow δ m * (ratPow (s : Rat) p * (s : Rat)) := by
        have hsp := ratPow_pos hspos p
        have := Rat.mul_lt_mul_of_pos_right hkey hsp
        -- A s^p < s (c δ^m) s^p
        calc A * ratPow (s : Rat) p < (s : Rat) * (c * ratPow δ m) * ratPow (s : Rat) p := this
          _ = c * ratPow δ m * (ratPow (s : Rat) p * (s : Rat)) := by grind
      have hfinal : G0 * ratPow lam (m * s) * ratPow (((m * s : Nat) : Rat) + 1) p *
          ratPow ((s : Rat) * δ) m < c * ratPow ((s : Rat) * δ) m := by
        have h1 := Rat.mul_le_mul_of_nonneg_right step2 (Rat.le_of_lt hsd_pow_pos)
        rw [hrhs, hcrhs] at *
        exact rat_lt_of_le_of_lt h1 hcmp
      -- cancel positive factor
      apply Classical.byContradiction
      intro hn
      have hge : c ≤ G0 * ratPow lam (m * s) * ratPow (((m * s : Nat) : Rat) + 1) p := by grind
      have := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt hsd_pow_pos)
      grind

/-- Consequence: a correlator with power-law lower envelope G(t) ≥ c/(1+t)^p (c > 0)
    for all t cannot satisfy G(t) ≤ G₀ λ^t for all t with 0 ≤ λ < 1. -/
theorem power_law_excludes_exponential_bound {G G0 : Nat → Rat} {c lam : Rat} {p : Nat}
    (hc : 0 < c) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hpow : ∀ t, powerLaw c p t ≤ G t) (hexp : ∀ t, G t ≤ G0 t * ratPow lam t)
    (hG0 : ∀ t, G0 t ≤ G0 0) : False := by
  let t := powerLawBeatTime (G0 0) c lam p
  have h1 := power_law_beats_exponential (G0 := G0 0) hc hl0 hl1 p
  have h2 := hpow t
  have h3 := hexp t
  have h4 : G0 t * ratPow lam t ≤ G0 0 * ratPow lam t :=
    Rat.mul_le_mul_of_nonneg_right (hG0 t) (ratPow_nonneg hl0 t)
  grind

/-- Transfer-matrix form: if the excited sector has a uniform ceiling λ_max < 1, then the
    connected correlator cannot dominate any power law c/(1+t)^p with c > 0 at all times. -/
theorem spectral_ceiling_excludes_power_law {S : TransferSpectrum} {lamMax c : Rat} {p : Nat}
    (hl0 : 0 ≤ lamMax) (hl1 : lamMax < 1) (hceil : S.ExcitedCeiling lamMax) (hc : 0 < c) :
    ¬ (∀ t : Nat, powerLaw c p t ≤ S.Gconn t) := by
  intro hpow
  exact power_law_excludes_exponential_bound (G := S.Gconn) (G0 := fun _ => S.Gconn 0)
    hc hl0 hl1 hpow (fun t => transfer_matrix_gap hl0 hceil t) (fun _ => Rat.le_refl)

/-! ### Near-vacuum sequence characterisation of Δ = 0 -/

/-- An excited-sector Rayleigh profile: R : Nat → Rat assigns to each excited state its
    transfer-matrix Rayleigh quotient ⟨ψ, Tψ⟩ / ‖ψ‖², with 0 ≤ R ψ ≤ 1. -/
structure RayleighProfile where
  R : Nat → Rat
  R_nonneg : ∀ ψ, 0 ≤ R ψ
  R_le_one : ∀ ψ, R ψ ≤ 1

/-- Uniform spectral gap (Δ > 0 side): some ceiling λ_max < 1 bounds all excited Rayleigh
    quotients. -/
def RayleighProfile.HasUniformCeiling (P : RayleighProfile) : Prop :=
  ∃ lamMax : Rat, lamMax < 1 ∧ ∀ ψ, P.R ψ ≤ lamMax

/-- Massless near-vacuum sequence (Δ = 0 side): for every k there is an excited state
    whose Rayleigh quotient exceeds 1 - 1/(k+1). -/
def RayleighProfile.HasNearVacuumSequence (P : RayleighProfile) : Prop :=
  ∀ k : Nat, ∃ ψ, 1 - invSucc k < P.R ψ

/-- Exact structural dichotomy: failure of a uniform spectral ceiling is equivalent to the
    existence of a massless near-vacuum sequence. -/
theorem no_uniform_ceiling_iff_near_vacuum (P : RayleighProfile) :
    ¬ P.HasUniformCeiling ↔ P.HasNearVacuumSequence := by
  constructor
  · intro h k
    apply Classical.byContradiction
    intro hnone
    apply h
    refine ⟨1 - invSucc k, by have := invSucc_pos k; grind, fun ψ => ?_⟩
    apply Classical.byContradiction
    intro hgt
    exact hnone ⟨ψ, rat_lt_of_not_le hgt⟩
  · intro hseq ⟨lamMax, hlt, hbound⟩
    -- choose k with invSucc k < 1 - lamMax
    have hpos : 0 < 1 - lamMax := by grind
    obtain ⟨k, hk⟩ := exists_invSucc_lt hpos
    obtain ⟨ψ, hψ⟩ := hseq k
    have := hbound ψ
    grind

/-- The near-vacuum Rayleigh quotients approach 1 from below: 1 - 1/(k+1) < R ψ_k ≤ 1. -/
theorem near_vacuum_between {P : RayleighProfile} (h : P.HasNearVacuumSequence) (k : Nat) :
    ∃ ψ, 1 - invSucc k < P.R ψ ∧ P.R ψ ≤ 1 := by
  obtain ⟨ψ, hψ⟩ := h k
  exact ⟨ψ, hψ, P.R_le_one ψ⟩

/-- A uniform ceiling is exactly a positive mass gap in the transfer spectrum: if all
    excited Rayleigh quotients are ≤ λ_max ≤ E(-Δ) with Δ > 0 then the gap is positive. -/
theorem uniform_ceiling_gives_gap (M : ExpModel) {lamMax Δ : Rat} (hΔ : 0 < Δ)
    (hle : lamMax ≤ M.E (-Δ)) : lamMax < 1 ∧ 0 < Δ :=
  ⟨ceiling_lt_one_of_gap M hΔ hle, hΔ⟩

/-- d = 4 pinning: the near-vacuum characterisation holds in every dimension, but only in
    d = 4 do the three structural ingredients (3D spatial monopole cubes d ≥ 3, propagating
    transverse gluons d - 2 > 0, and scale-invariant Haar shift L^(d-4) = 1) coexist.
    This is a conjunction: it locates the obstacle, it does not exclude it. -/
theorem dim4_near_vacuum_dichotomy (P : RayleighProfile) (d : Nat) :
    (¬ P.HasUniformCeiling ↔ P.HasNearVacuumSequence) ∧
    ((3 ≤ d ∧ 0 < transversePolarizations d ∧ (∀ L : Nat, 1 ≤ L → dimHaarShiftScaling d L = 1)) ↔
      d = 4) :=
  ⟨no_uniform_ceiling_iff_near_vacuum P, dim4_unique_critical_window d⟩


/-!
## Part 4 — Structural Frontier `TimeInertiaExclusionFrontier`
-/

/-- 0 < 1/2. -/
theorem half_pos : (0 : Rat) < 1 / 2 := rat_div_pos (by decide) (by decide)

/-- Explicit lattice step count k(n) = ⌈(t_phys / 2) / a(n)⌉ + 1 ... precisely
    ratUpperNat ((t_phys/2)/a(n)), used so that t_phys/2 ≤ k(n)·a(n). -/
def frontierSteps (t_phys : Rat) (a : Nat → Rat) (n : Nat) : Nat :=
  ratUpperNat ((t_phys / 2) / a n)

/-- TimeInertiaExclusionFrontier: uniform physical-time spectral contraction of the
    excited sector along the lattice sequence a(n) → 0.

    Data: a fixed physical time t_phys > 0, lattice step counts k(n) with
    k(n) · a(n) ≤ t_phys, an exponential model, a mass Δ₀ > 0 and a physical-time
    contraction ceiling λ_phys with 0 ≤ λ_phys ≤ E(-Δ₀ · t_phys) (hence λ_phys < 1).

    Hypothesis (the non-perturbative 4D SU(2) input): eventually, the excited-sector
    transfer eigenvalue ceiling λ_lat(n) of T_{a(n)}, raised to k(n) lattice steps,
    is ≤ λ_phys, where λ_lat(n) = E(-Δ_lat(n)) is the transfer eigenvalue attached to
    the lattice gap of the sequence. -/
structure TimeInertiaExclusionFrontier (L_seq : LatticeSequence) where
  expModel : ExpModel
  t_phys : Rat
  ht_phys : 0 < t_phys
  kSteps : Nat → Nat
  lam_phys : Rat
  Δ0 : Rat
  hΔ0 : 0 < Δ0
  N0 : Nat
  hlam_phys_nonneg : 0 ≤ lam_phys
  hlam_phys_le : lam_phys ≤ expModel.E (-(Δ0 * t_phys))
  physical_slice : ∀ n : Nat, N0 ≤ n → (kSteps n : Rat) * L_seq.a n ≤ t_phys
  lam_lat : Nat → Rat
  transfer_gap_identification : ∀ n : Nat, N0 ≤ n → lam_lat n = expModel.E (- L_seq.Δ_lat n)
  excited_contraction : ∀ n : Nat, N0 ≤ n → ratPow (lam_lat n) (kSteps n) ≤ lam_phys

/-- The physical-time ceiling is strictly sub-unit. -/
theorem TimeInertiaExclusionFrontier.lam_phys_lt_one {L_seq : LatticeSequence}
    (F : TimeInertiaExclusionFrontier L_seq) : F.lam_phys < 1 :=
  rat_lt_of_le_of_lt F.hlam_phys_le (ti_E_neg_lt_one F.expModel (Rat.mul_pos F.hΔ0 F.ht_phys))

/-- Core estimate: the frontier forces Δ₀ · (k(n) a(n)) ≤ Δ_lat(n) · k(n) ... in the form
    Δ₀ · t_phys ≤ Δ_phys(n) · t_phys, hence Δ_phys(n) ≥ Δ₀. -/
theorem time_inertia_frontier_gap_bound {L_seq : LatticeSequence}
    (F : TimeInertiaExclusionFrontier L_seq) {n : Nat} (hn : F.N0 ≤ n) :
    F.Δ0 ≤ L_seq.Δ_phys n := by
  have hc := F.excited_contraction n hn
  rw [F.transfer_gap_identification n hn, ← ti_E_nat_mul] at hc
  have hle := Rat.le_trans hc F.hlam_phys_le
  have harg := ti_le_of_E_le F.expModel hle
  -- -(k Δ_lat) ≤ -(Δ0 t_phys)
  have h1 : F.Δ0 * F.t_phys ≤ (F.kSteps n : Rat) * L_seq.Δ_lat n := by grind
  have hΔlat : L_seq.Δ_lat n = L_seq.Δ_phys n * L_seq.a n := (L_seq.Δ_phys_mul_a n).symm
  have hslice := F.physical_slice n hn
  have hphys_pos := L_seq.Δ_phys_pos n
  -- Δ_phys n * t_phys ≥ Δ_phys n * (k a n) = k Δ_lat n ≥ Δ0 t_phys
  have h2 : L_seq.Δ_phys n * ((F.kSteps n : Rat) * L_seq.a n) ≤ L_seq.Δ_phys n * F.t_phys :=
    Rat.mul_le_mul_of_nonneg_left hslice (Rat.le_of_lt hphys_pos)
  have h3 : (F.kSteps n : Rat) * L_seq.Δ_lat n = L_seq.Δ_phys n * ((F.kSteps n : Rat) * L_seq.a n) := by
    rw [hΔlat]; grind
  have h4 : F.Δ0 * F.t_phys ≤ L_seq.Δ_phys n * F.t_phys := by
    rw [← h3] at h2
    exact Rat.le_trans h1 h2
  apply Classical.byContradiction
  intro hn'
  have hlt : L_seq.Δ_phys n < F.Δ0 := rat_lt_of_not_le hn'
  have := Rat.mul_lt_mul_of_pos_right hlt F.ht_phys
  grind

/-- TimeInertiaExclusionFrontier discharges ContinuumLimit.UniformGapWitness. -/
def time_inertia_uniform_gap_witness {L_seq : LatticeSequence}
    (F : TimeInertiaExclusionFrontier L_seq) : UniformGapWitness L_seq :=
  ⟨F.Δ0, F.N0, F.hΔ0, fun _ hn => time_inertia_frontier_gap_bound F hn⟩

/-- TimeInertiaExclusionFrontier rules out Footnote 2 continuum-limit collapse. -/
theorem time_inertia_rules_out_collapse {L_seq : LatticeSequence}
    (F : TimeInertiaExclusionFrontier L_seq) : ¬ TendsToZero L_seq.Δ_phys :=
  uniformGapWitness_rules_out_collapse (time_inertia_uniform_gap_witness F)

/-- Bridge from a uniform gap witness to the time-inertia frontier.
    Given Δ_phys(n) ≥ δ > 0 eventually, choose t_phys = 1 and
    k(n) = ratUpperNat ((1/2)/a(n)). Eventually a(n) ≤ 1/2, so
    1/2 ≤ k(n) a(n) ≤ 1/2 + a(n) ≤ 1 = t_phys, and
    k(n) Δ_lat(n) = Δ_phys(n) k(n) a(n) ≥ δ/2. Hence the excited contraction
    E(-Δ_lat(n))^{k(n)} = E(-k Δ_lat) ≤ E(-δ/2). -/
def time_inertia_frontier_of_uniform_gap_witness {L_seq : LatticeSequence}
    (M : ExpModel) (w : UniformGapWitness L_seq) : TimeInertiaExclusionFrontier L_seq :=
  let δ := w.1
  let N := w.2.1
  let hδ := w.2.2.1
  let hbound := w.2.2.2
  let Na := L_seq.a_limit_zero.modulus (1 / 2) half_pos
  { expModel := M
    t_phys := 1
    ht_phys := by decide
    kSteps := frontierSteps 1 L_seq.a
    lam_phys := M.E (-(δ / 2 * 1))
    Δ0 := δ / 2
    hΔ0 := rat_div_pos hδ (by decide)
    N0 := max N Na
    hlam_phys_nonneg := Rat.le_of_lt (M.E_pos _)
    hlam_phys_le := Rat.le_refl
    physical_slice := by
      intro n hn
      have hnNa : Na ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have ha_lt : L_seq.a n < 1 / 2 :=
        constructiveLimitZero_lt L_seq.a_pos L_seq.a_limit_zero half_pos hnNa
      have ha := L_seq.a_pos n
      have hq : 0 < ((1 : Rat) / 2) / L_seq.a n := rat_div_pos (half_pos) ha
      have hk := ti_ratUpperNat_le_add_one hq
      have hka : (frontierSteps 1 L_seq.a n : Rat) * L_seq.a n ≤ (((1 : Rat) / 2) / L_seq.a n + 1) * L_seq.a n :=
        Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt ha)
      have hcancel : ((1 : Rat) / 2) / L_seq.a n * L_seq.a n = 1 / 2 :=
        Rat.div_mul_cancel (rat_ne_zero_of_pos ha)
      have hexp : (((1 : Rat) / 2) / L_seq.a n + 1) * L_seq.a n = 1 / 2 + L_seq.a n := by
        have : (((1 : Rat) / 2) / L_seq.a n + 1) * L_seq.a n =
            ((1 : Rat) / 2) / L_seq.a n * L_seq.a n + L_seq.a n := by grind
        rw [this, hcancel]
      rw [hexp] at hka
      grind
    lam_lat := fun n => M.E (- L_seq.Δ_lat n)
    transfer_gap_identification := fun _ _ => rfl
    excited_contraction := by
      intro n hn
      have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hgap : δ ≤ L_seq.Δ_phys n := hbound n hnN
      have ha := L_seq.a_pos n
      -- k a ≥ 1/2
      have hq : ((1 : Rat) / 2) / L_seq.a n ≤ (frontierSteps 1 L_seq.a n : Rat) :=
        rat_le_ratUpperNat _
      have hka_ge : (1 : Rat) / 2 ≤ (frontierSteps 1 L_seq.a n : Rat) * L_seq.a n := by
        have := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt ha)
        have hcancel : ((1 : Rat) / 2) / L_seq.a n * L_seq.a n = 1 / 2 :=
          Rat.div_mul_cancel (rat_ne_zero_of_pos ha)
        rw [hcancel] at this
        exact this
      rw [← ti_E_nat_mul]
      apply M.E_mono
      -- need -(δ/2 * 1) ≤ k * (-Δ_lat)
      have hΔlat : L_seq.Δ_lat n = L_seq.Δ_phys n * L_seq.a n := (L_seq.Δ_phys_mul_a n).symm
      have hk_nn : (0 : Rat) ≤ (frontierSteps 1 L_seq.a n : Rat) := rat_nat_nonneg _
      have hprod : δ * (1 / 2) ≤ L_seq.Δ_phys n * ((frontierSteps 1 L_seq.a n : Rat) * L_seq.a n) := by
        have b1 : δ * (1 / 2) ≤ L_seq.Δ_phys n * (1 / 2) :=
          Rat.mul_le_mul_of_nonneg_right hgap (Rat.le_of_lt half_pos)
        have b2 : L_seq.Δ_phys n * (1 / 2) ≤ L_seq.Δ_phys n * ((frontierSteps 1 L_seq.a n : Rat) * L_seq.a n) :=
          Rat.mul_le_mul_of_nonneg_left hka_ge (Rat.le_of_lt (L_seq.Δ_phys_pos n))
        exact Rat.le_trans b1 b2
      rw [hΔlat]
      grind }

/-- Compatibility bridge: DisorderDominanceFrontier implies TimeInertiaExclusionFrontier. -/
def disorder_frontier_to_time_inertia {L_seq : LatticeSequence}
    (M : ExpModel) (D : DisorderDominanceFrontier L_seq) : TimeInertiaExclusionFrontier L_seq :=
  time_inertia_frontier_of_uniform_gap_witness M (disorder_dominance_uniform_gap_witness D)

/-- Compatibility bridge: BondMovingInterpolationFrontier implies TimeInertiaExclusionFrontier,
    unifying the vortex/disorder route and the 4D time-inertia spectral route. -/
def bond_moving_to_time_inertia {L_seq : LatticeSequence}
    (M : ExpModel) (B : BondMovingInterpolationFrontier L_seq) : TimeInertiaExclusionFrontier L_seq :=
  time_inertia_frontier_of_uniform_gap_witness M (bond_moving_uniform_gap_witness B)

/-- Converse bridge: TimeInertiaExclusionFrontier yields the uniform gap witness, so the
    time-inertia frontier and the uniform continuum gap are equivalent in strength
    (both are conditional on the same non-perturbative input). -/
def time_inertia_to_uniform_gap_witness {L_seq : LatticeSequence}
    (F : TimeInertiaExclusionFrontier L_seq) : UniformGapWitness L_seq :=
  time_inertia_uniform_gap_witness F

end TimeInertia
end YMNative
