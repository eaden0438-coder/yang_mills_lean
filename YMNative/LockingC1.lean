/-
  YMNative/LockingC1.lean
  Native, constructive formalization of the uniform continuum lower bound
  c1 > 0  (c1 * a ≤ Δ_lat(g₀(a), V))  for pure 4D SU(N) lattice Yang–Mills,
  under the official Clay (Jaffe–Witten) rules: Osterwalder–Schrader reflection
  positivity, Footnote 2 (the continuum gap must not collapse). No P vs NP
  finite-budget / cut-free templates are imported or imitated.

  Part 1 — White-box strong-coupling lower bound (β small), in the spirit of the
           Wilson character expansion / Osterwalder–Seiler strong coupling:
           explicit plaquette activity ratio r(β) = β/(4N), explicit cluster radius,
           volume-independent positive rational gap bound, concrete SU(2) numbers,
           and the exact radius beyond which the cluster certificate is void.
  Part 2 — Exact RG blocking (a → 2a) step-scaling reduction:
           iterating the blocking inequality Δ(β) ≥ ((1-η)/2) · Δ(R β) and the
           scale matching 2^k · a ≤ C_scale yields c1 = κ · c_strong / C_scale,
           packaged as a genuine ContinuumLimit.UniformGapWitness.
  Part 3 — Stress test of the crossover window [β_strong, β_weak]:
           a Tomboulis-style reflection-positivity / chessboard / center-vortex
           free-energy criterion discharging the Part 2 hypotheses; the exact
           large-field obstruction of naive (absolute-value) error control; the
           logical non-implication "UV small-field + IR strong-coupling ⇏ crossover";
           and the signed (positive) large-field sector bound tied to the
           Lichnerowicz cost λ₁ ≥ 3/4 on SU(2) ≅ S³.

  HONESTY NOTE. Every theorem below is either (a) an unconditional rational
  inequality / arithmetic fact, or (b) an implication whose physical inputs
  (cluster certificate, blocking inequality, scale matching, crossover bound,
  signed large-field bound) are explicit hypotheses. Nothing here proves those
  hypotheses for pure SU(N); the single remaining crossover inequality is stated
  as a hypothesis and shown to be exactly what is missing.
-/

import YMNative.CurvatureRebound

namespace YMNative

/-! ### 0. Rational power and order helpers -/

theorem rat_pow_nonneg {b : Rat} (hb : 0 ≤ b) : ∀ n : Nat, 0 ≤ b ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (rat_pow_nonneg hb n) hb

theorem rat_pow_le_pow_left {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ]
      have hb : 0 ≤ b := Rat.le_trans ha hab
      have h1 : a ^ n * a ≤ b ^ n * a :=
        Rat.mul_le_mul_of_nonneg_right (rat_pow_le_pow_left ha hab n) ha
      have h2 : b ^ n * a ≤ b ^ n * b :=
        Rat.mul_le_mul_of_nonneg_left hab (rat_pow_nonneg hb n)
      exact Rat.le_trans h1 h2

theorem rat_pow_ge_one {b : Rat} (hb : 1 ≤ b) : ∀ n : Nat, 1 ≤ b ^ n
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
      rw [Rat.pow_succ]
      have hb0 : 0 ≤ b := Rat.le_trans (by decide) hb
      have h1 : (1 : Rat) * 1 ≤ b ^ n * 1 :=
        Rat.mul_le_mul_of_nonneg_right (rat_pow_ge_one hb n) (by decide)
      have h2 : b ^ n * 1 ≤ b ^ n * b :=
        Rat.mul_le_mul_of_nonneg_left hb (rat_pow_nonneg hb0 n)
      rw [Rat.mul_one] at h1
      exact Rat.le_trans h1 h2

/-- x / y ≤ z ↔ x ≤ z * y, for y > 0. -/
theorem rat_div_le_iff {x y z : Rat} (hy : 0 < y) : x / y ≤ z ↔ x ≤ z * y := by
  have hy0 : y ≠ 0 := rat_ne_zero_of_pos hy
  have hyi : 0 ≤ y⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hy)
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hy)
    rwa [Rat.div_mul_cancel hy0] at h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h hyi
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hy0, Rat.mul_one, ← Rat.div_def] at h1
    exact h1

/-- z ≤ x / y ↔ z * y ≤ x, for y > 0. -/
theorem rat_le_div_iff {x y z : Rat} (hy : 0 < y) : z ≤ x / y ↔ z * y ≤ x := by
  have hy0 : y ≠ 0 := rat_ne_zero_of_pos hy
  have hyi : 0 ≤ y⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hy)
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hy)
    rwa [Rat.div_mul_cancel hy0] at h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h hyi
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hy0, Rat.mul_one, ← Rat.div_def] at h1
    exact h1

theorem rat_div_le_div_of_le {x y z : Rat} (h : x ≤ y) (hz : 0 < z) : x / z ≤ y / z := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hz))

theorem rat_half_pow_eq_inv : ∀ n : Nat, ((1 : Rat) / 2) ^ n = 1 / (2 : Rat) ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ, rat_half_pow_eq_inv n, Rat.div_def, Rat.div_def, Rat.div_def,
          Rat.inv_mul_rev]
      grind

/-- 2^n ≥ n + 1. -/
theorem natSucc_le_two_pow : ∀ n : Nat, (n : Rat) + 1 ≤ (2 : Rat) ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      have ih := natSucc_le_two_pow n
      have hone : (1 : Rat) ≤ (2 : Rat) ^ n := rat_pow_ge_one (by decide) n
      rw [Rat.natCast_add]
      grind

theorem half_pow_le_invSucc (n : Nat) : ((1 : Rat) / 2) ^ n ≤ invSucc n := by
  rw [rat_half_pow_eq_inv]
  unfold invSucc
  have hpos : 0 < (n : Rat) + 1 := rat_natSucc_pos n
  have h2pos : 0 < (2 : Rat) ^ n := rat_pow_pos (by decide) n
  have hle := natSucc_le_two_pow n
  rw [rat_div_le_iff h2pos]
  rw [Rat.div_def]
  have hne : (n : Rat) + 1 ≠ 0 := rat_ne_zero_of_pos hpos
  have e : 1 * ((n : Rat) + 1)⁻¹ * (2 : Rat) ^ n = (2 : Rat) ^ n / ((n : Rat) + 1) := by
    rw [Rat.div_def]; grind
  rw [e, rat_le_div_iff hpos, Rat.one_mul]
  exact hle


/-! ### 1. Part 1 — White-box strong-coupling lower bound -/

/-- Plaquette character-expansion activity ratio r(β) = β / (4N).
    (For the Wilson action the fundamental character coefficient is bounded by a
    constant multiple of β/N at small β; 4 is the conventional normalization used here.) -/
def plaquetteRatio (N : Nat) (β : Rat) : Rat := β / (4 * (N : Rat))

/-- Cluster / Peierls polymer activity ρ(β) = e_comb · r(β); e_comb is the combinatorial
    connectivity constant of the plaquette polymer gas, independent of the volume. -/
def polymerActivity (eComb N : Nat) (β : Rat) : Rat :=
  (eComb : Rat) * plaquetteRatio N β

/-- Rational strong-coupling mass-gap certificate c_strong(β) = 1 − ρ(β).
    It is a legitimate lower bound for the decay rate −log ρ(β), because −log ρ ≥ 1 − ρ. -/
def cStrong (eComb N : Nat) (β : Rat) : Rat := 1 - polymerActivity eComb N β

/-- Cluster convergence radius: the coupling β_crit at which ρ(β_crit) = 1. -/
def betaCrit (eComb N : Nat) : Rat := 4 * (N : Rat) / (eComb : Rat)

theorem fourN_pos {N : Nat} (hN : 0 < N) : 0 < 4 * (N : Rat) := by
  have hNr : (0 : Rat) < (N : Rat) := by exact_mod_cast hN
  exact Rat.mul_pos (by decide) hNr

theorem eComb_pos {eComb : Nat} (he : 0 < eComb) : (0 : Rat) < (eComb : Rat) := by
  exact_mod_cast he

/-- ρ(β) = β / β_crit : the activity is the coupling measured in units of the radius. -/
theorem polymerActivity_eq_div_betaCrit {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N)
    (β : Rat) : polymerActivity eComb N β = β / betaCrit eComb N := by
  unfold polymerActivity plaquetteRatio betaCrit
  have h4N : 4 * (N : Rat) ≠ 0 := rat_ne_zero_of_pos (fourN_pos hN)
  have he0 : (eComb : Rat) ≠ 0 := rat_ne_zero_of_pos (eComb_pos he)
  grind

theorem betaCrit_pos {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N) :
    0 < betaCrit eComb N :=
  rat_div_pos (fourN_pos hN) (eComb_pos he)

/-- Inside the radius: ρ(β) < 1 ↔ β < β_crit. -/
theorem polymerActivity_lt_one_iff {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N)
    (β : Rat) : polymerActivity eComb N β < 1 ↔ β < betaCrit eComb N := by
  rw [polymerActivity_eq_div_betaCrit he hN, Rat.div_lt_iff (betaCrit_pos he hN), Rat.one_mul]

/-- At or beyond the radius: 1 ≤ ρ(β) ↔ β_crit ≤ β. -/
theorem one_le_polymerActivity_iff {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N)
    (β : Rat) : 1 ≤ polymerActivity eComb N β ↔ betaCrit eComb N ≤ β := by
  rw [polymerActivity_eq_div_betaCrit he hN, rat_le_div_iff (betaCrit_pos he hN), Rat.one_mul]

/-- ρ is monotone in β (for the activity coefficient e_comb ≥ 0, automatic). -/
theorem polymerActivity_mono {eComb N : Nat} (hN : 0 < N) {β₁ β₂ : Rat} (h : β₁ ≤ β₂) :
    polymerActivity eComb N β₁ ≤ polymerActivity eComb N β₂ := by
  unfold polymerActivity plaquetteRatio
  have h4N := fourN_pos hN
  have hinv : 0 ≤ (4 * (N : Rat))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h4N)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h hinv) (rat_nat_nonneg eComb)

/-! #### The cluster / Peierls certificate as an explicit hypothesis -/

/-- A lattice gap family Δ(β, V) (dimensionless lattice mass gap at inverse coupling β
    and lattice volume V) obeys the strong-coupling cluster / Peierls certificate when,
    inside the convergence radius ρ(β) < 1, the gap is at least the rational certificate
    1 − ρ(β) for EVERY volume V. This is the rational form of the Osterwalder–Seiler
    strong-coupling cluster estimate (gap ≥ −log ρ(β) ≥ 1 − ρ(β)); it is the physical
    input of Part 1, stated explicitly rather than assumed silently. -/
def ClusterGapCertificate (Δ : Rat → Nat → Rat) (eComb N : Nat) : Prop :=
  ∀ β : Rat, ∀ V : Nat, 0 < β → polymerActivity eComb N β < 1 →
    cStrong eComb N β ≤ Δ β V

/-- Strong-coupling threshold β_strong chosen strictly inside the cluster radius. -/
structure StrongCouplingWindow (eComb N : Nat) where
  β_strong : Rat
  hβ_strong_pos : 0 < β_strong
  hβ_strong_lt_crit : β_strong < betaCrit eComb N

/-- The volume-independent strong-coupling constant c_strong := c_strong(β_strong). -/
def StrongCouplingWindow.c_strong {eComb N : Nat} (W : StrongCouplingWindow eComb N) : Rat :=
  cStrong eComb N W.β_strong

theorem StrongCouplingWindow.c_strong_pos {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N)
    (W : StrongCouplingWindow eComb N) : 0 < W.c_strong := by
  unfold StrongCouplingWindow.c_strong cStrong
  have h := (polymerActivity_lt_one_iff he hN W.β_strong).mpr W.hβ_strong_lt_crit
  grind

/-- Part 1, main theorem (white-box strong-coupling lower bound):
    under the cluster certificate, for every 0 < β ≤ β_strong < β_crit and EVERY volume V,
      Δ(β, V) ≥ c_strong(β) ≥ c_strong(β_strong) = c_strong > 0,
    with c_strong a single rational independent of β and of V. -/
theorem strong_coupling_white_box_lower_bound {Δ : Rat → Nat → Rat} {eComb N : Nat}
    (he : 0 < eComb) (hN : 0 < N) (hcert : ClusterGapCertificate Δ eComb N)
    (W : StrongCouplingWindow eComb N) :
    ∀ β : Rat, ∀ V : Nat, 0 < β → β ≤ W.β_strong →
      W.c_strong ≤ cStrong eComb N β ∧ cStrong eComb N β ≤ Δ β V ∧ 0 < W.c_strong := by
  intro β V hβ hle
  have hρmono := polymerActivity_mono (eComb := eComb) hN hle
  have hβlt : β < betaCrit eComb N := rat_lt_of_le_of_lt hle W.hβ_strong_lt_crit
  have hρlt := (polymerActivity_lt_one_iff he hN β).mpr hβlt
  refine ⟨?_, hcert β V hβ hρlt, W.c_strong_pos he hN⟩
  unfold StrongCouplingWindow.c_strong cStrong
  grind

/-! #### Concrete SU(2) instance: e_comb = 16, β_strong = 1/4 -/

def su2Window : StrongCouplingWindow 16 2 where
  β_strong := 1 / 4
  hβ_strong_pos := by grind
  hβ_strong_lt_crit := by unfold betaCrit; grind

theorem su2_betaCrit_eq : betaCrit 16 2 = 1 / 2 := by unfold betaCrit; grind
theorem su2_activity_at_strong : polymerActivity 16 2 (1 / 4) = 1 / 2 := by
  unfold polymerActivity plaquetteRatio; grind
theorem su2_c_strong_eq : su2Window.c_strong = 1 / 2 := by
  unfold StrongCouplingWindow.c_strong cStrong polymerActivity plaquetteRatio su2Window; grind

/-- Concrete verified SU(2) strong-coupling bound: c_strong = 1/2 > 0 and
    Δ(β, V) ≥ 1/2 for all 0 < β ≤ 1/4 and all volumes V (given the cluster certificate). -/
theorem su2_strong_coupling_bound {Δ : Rat → Nat → Rat}
    (hcert : ClusterGapCertificate Δ 16 2) :
    ∀ β : Rat, ∀ V : Nat, 0 < β → β ≤ 1 / 4 → (1 / 2 : Rat) ≤ Δ β V := by
  intro β V hβ hle
  have h := strong_coupling_white_box_lower_bound (by decide) (by decide) hcert su2Window β V hβ hle
  have hc : su2Window.c_strong = 1 / 2 := su2_c_strong_eq
  have h1 := h.1
  have h2 := h.2.1
  rw [hc] at h1
  exact Rat.le_trans h1 h2

/-! #### Why the bound fails at and beyond the cluster radius -/

/-- Beyond the radius the rational certificate is non-positive: 1 − ρ(β) ≤ 0. -/
theorem cStrong_nonpos_of_betaCrit_le {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N)
    {β : Rat} (hβ : betaCrit eComb N ≤ β) : cStrong eComb N β ≤ 0 := by
  have h := (one_le_polymerActivity_iff he hN β).mpr hβ
  unfold cStrong
  grind

/-- Beyond the radius the polymer envelope ρ^t never drops below 1, so it cannot
    certify any decay of correlations (let alone exponential decay). -/
theorem polymer_envelope_not_decaying {eComb N : Nat} (he : 0 < eComb) (hN : 0 < N)
    {β : Rat} (hβ : betaCrit eComb N ≤ β) : ∀ t : Nat, 1 ≤ polymerActivity eComb N β ^ t :=
  rat_pow_ge_one ((one_le_polymerActivity_iff he hN β).mpr hβ)

/-- Exact radius boundary, SU(2), e_comb = 16: at β = β_crit = 1/2 the certificate is 0,
    and at β = 1 > β_crit it is negative (−1). -/
theorem su2_certificate_void_at_radius : cStrong 16 2 (1 / 2) = 0 := by
  unfold cStrong polymerActivity plaquetteRatio; grind
theorem su2_certificate_negative_past_radius : cStrong 16 2 1 = -1 := by
  unfold cStrong polymerActivity plaquetteRatio; grind

/-- The cluster certificate is silent beyond the radius: there is a gap family satisfying
    the certificate whose value at β = 1 ≥ β_crit is 0 (no positive lower bound follows).
    Witness: Δ(β, V) = max(c_strong(β), 0) inside, 0 outside — here simply
    Δ(β, V) = if ρ(β) < 1 then 1 − ρ(β) else 0. -/
def radiusBoundaryFamily (eComb N : Nat) (β : Rat) (_V : Nat) : Rat :=
  if polymerActivity eComb N β < 1 then cStrong eComb N β else 0

theorem radiusBoundaryFamily_satisfies_certificate (eComb N : Nat) :
    ClusterGapCertificate (radiusBoundaryFamily eComb N) eComb N := by
  intro β V _ hρ
  unfold radiusBoundaryFamily
  rw [ite_eq_left hρ]
  exact Rat.le_refl

theorem su2_radiusBoundaryFamily_zero_past_radius (V : Nat) :
    radiusBoundaryFamily 16 2 1 V = 0 := by
  unfold radiusBoundaryFamily
  rw [ite_eq_right]
  unfold polymerActivity plaquetteRatio
  grind


/-! ### 2. Part 2 — Exact RG blocking (a → 2a) step-scaling reduction -/

/-- Iterating a blocking step with gap-preservation factor q ≥ 0:
    if q · b(j+1) ≤ b(j) for every step j, then q^k · b(k) ≤ b(0).
    With q = (1 − η)/2 this is the iteration of Δ(β) ≥ ((1−η)/2) · Δ(R β). -/
theorem blocking_iterate {b : Nat → Rat} {q : Rat} (hq : 0 ≤ q)
    (hstep : ∀ j : Nat, q * b (j + 1) ≤ b j) :
    ∀ k : Nat, q ^ k * b k ≤ b 0
  | 0 => by rw [Rat.pow_zero, Rat.one_mul]; exact Rat.le_refl
  | k + 1 => by
      rw [Rat.pow_succ]
      have h1 : q ^ k * q * b (k + 1) = q ^ k * (q * b (k + 1)) := by grind
      rw [h1]
      have h2 : q ^ k * (q * b (k + 1)) ≤ q ^ k * b k :=
        Rat.mul_le_mul_of_nonneg_left (hstep k) (rat_pow_nonneg hq k)
      exact Rat.le_trans h2 (blocking_iterate hq hstep k)

/-- Same iteration, needing the step inequality only for steps j < k. -/
theorem blocking_iterate_lt {b : Nat → Rat} {q : Rat} (hq : 0 ≤ q) :
    ∀ k : Nat, (∀ j : Nat, j < k → q * b (j + 1) ≤ b j) → q ^ k * b k ≤ b 0
  | 0, _ => by rw [Rat.pow_zero, Rat.one_mul]; exact Rat.le_refl
  | k + 1, hstep => by
      rw [Rat.pow_succ]
      have h1 : q ^ k * q * b (k + 1) = q ^ k * (q * b (k + 1)) := by grind
      rw [h1]
      have h2 : q ^ k * (q * b (k + 1)) ≤ q ^ k * b k :=
        Rat.mul_le_mul_of_nonneg_left (hstep k (Nat.lt_succ_self k)) (rat_pow_nonneg hq k)
      have h3 : q ^ k * b k ≤ b 0 :=
        blocking_iterate_lt hq k (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      exact Rat.le_trans h2 h3

/-- Scale matching 2^k · a ≤ C_scale gives a / C_scale ≤ (1/2)^k. -/
theorem scale_matching_inv {a C : Rat} (hC : 0 < C) (k : Nat)
    (h : (2 : Rat) ^ k * a ≤ C) : a / C ≤ ((1 : Rat) / 2) ^ k := by
  have h2 : 0 < (2 : Rat) ^ k := rat_pow_pos (by decide) k
  rw [rat_half_pow_eq_inv, rat_div_le_iff hC, Rat.div_def, Rat.one_mul]
  have hgoal : a ≤ ((2 : Rat) ^ k)⁻¹ * C ↔ a * C⁻¹ ≤ ((2 : Rat) ^ k)⁻¹ := by
    constructor
    · intro h0
      have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt (Rat.inv_pos.mpr hC))
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hC), Rat.mul_one] at this
    · intro h0
      have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hC)
      rwa [Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hC), Rat.mul_one] at this
  rw [hgoal]
  have h1 := Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.mpr h2) (Rat.inv_pos.mpr hC)))
  have hL : (2 : Rat) ^ k * a * (((2 : Rat) ^ k)⁻¹ * C⁻¹) = a * C⁻¹ := by
    have e : (2 : Rat) ^ k * a * (((2 : Rat) ^ k)⁻¹ * C⁻¹) =
        ((2 : Rat) ^ k * ((2 : Rat) ^ k)⁻¹) * (a * C⁻¹) := by grind
    rw [e, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos h2), Rat.one_mul]
  have hR : C * (((2 : Rat) ^ k)⁻¹ * C⁻¹) = ((2 : Rat) ^ k)⁻¹ := by
    have e : C * (((2 : Rat) ^ k)⁻¹ * C⁻¹) = ((2 : Rat) ^ k)⁻¹ * (C * C⁻¹) := by grind
    rw [e, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hC), Rat.mul_one]
  rw [hL, hR] at h1
  exact h1

/-- Data of an exact RG blocking reduction for a lattice sequence L (cutoffs n, spacing a_n):
    - blocked n j is the dimensionless gap after j blocking steps starting from cutoff n
      (in units of the blocked lattice), with blocked n 0 = Δ_lat n;
    - each blocking step a → 2a preserves the gap up to the factor q = (1−η)/2:
        q · blocked n (j+1) ≤ blocked n j;
    - the cumulative loss factor relative to exact halving is bounded below by κ > 0:
        κ · (1/2)^k ≤ q^k  (for q = 1/2 this holds with κ = 1);
    - after k(n) steps the blocked coupling lies in the strong-coupling window, where the
      white-box bound gives blocked n (k n) ≥ c_strong > 0;
    - scale matching: 2^(k n) · a_n ≤ C_scale. -/
structure RGBlockingLock (L : LatticeSequence) where
  q : Rat
  hq : 0 ≤ q
  κ : Rat
  hκ : 0 < κ
  c_strong : Rat
  hc : 0 < c_strong
  C_scale : Rat
  hC : 0 < C_scale
  k : Nat → Nat
  blocked : Nat → Nat → Rat
  N₀ : Nat
  start : ∀ n : Nat, blocked n 0 = L.Δ_lat n
  step : ∀ n j : Nat, j < k n → q * blocked n (j + 1) ≤ blocked n j
  cumulative : ∀ n : Nat, N₀ ≤ n → κ * ((1 : Rat) / 2) ^ (k n) ≤ q ^ (k n)
  reached : ∀ n : Nat, N₀ ≤ n → c_strong ≤ blocked n (k n)
  scale : ∀ n : Nat, N₀ ≤ n → (2 : Rat) ^ (k n) * L.a n ≤ C_scale

/-- The locked uniform constant c1 = κ · c_strong / C_scale. -/
def RGBlockingLock.c1 {L : LatticeSequence} (B : RGBlockingLock L) : Rat :=
  B.κ * B.c_strong / B.C_scale

theorem RGBlockingLock.c1_pos {L : LatticeSequence} (B : RGBlockingLock L) : 0 < B.c1 :=
  rat_div_pos (Rat.mul_pos B.hκ B.hc) B.hC

/-- Exact Reduction Theorem (linear form): the blocking lock gives
    c1 · a_n ≤ Δ_lat n for all n ≥ N₀, with c1 = κ · c_strong / C_scale > 0
    independent of n (hence of a and, via Part 1, of the volume). -/
theorem rg_blocking_locks_linear_bound {L : LatticeSequence} (B : RGBlockingLock L) :
    ∀ n : Nat, B.N₀ ≤ n → B.c1 * L.a n ≤ L.Δ_lat n := by
  intro n hn
  have hit := blocking_iterate_lt B.hq (B.k n) (B.step n)
  have hreach := B.reached n hn
  have hcum := B.cumulative n hn
  have hsc := scale_matching_inv B.hC (B.k n) (B.scale n hn)
  have hqk : 0 ≤ B.q ^ B.k n := rat_pow_nonneg B.hq _
  have hA : B.q ^ B.k n * B.c_strong ≤ L.Δ_lat n := by
    have h1 : B.q ^ B.k n * B.c_strong ≤ B.q ^ B.k n * B.blocked n (B.k n) :=
      Rat.mul_le_mul_of_nonneg_left hreach hqk
    rw [← B.start n]
    exact Rat.le_trans h1 hit
  have hB : B.κ * ((1 : Rat) / 2) ^ B.k n * B.c_strong ≤ B.q ^ B.k n * B.c_strong :=
    Rat.mul_le_mul_of_nonneg_right hcum (Rat.le_of_lt B.hc)
  have hκc : 0 ≤ B.κ * B.c_strong := Rat.le_of_lt (Rat.mul_pos B.hκ B.hc)
  have hD : B.κ * B.c_strong * (L.a n / B.C_scale) ≤
      B.κ * B.c_strong * ((1 : Rat) / 2) ^ B.k n :=
    Rat.mul_le_mul_of_nonneg_left hsc hκc
  have e1 : B.c1 * L.a n = B.κ * B.c_strong * (L.a n / B.C_scale) := by
    unfold RGBlockingLock.c1; rw [Rat.div_def, Rat.div_def]; grind
  have e2 : B.κ * B.c_strong * ((1 : Rat) / 2) ^ B.k n =
      B.κ * ((1 : Rat) / 2) ^ B.k n * B.c_strong := by grind
  rw [e1]
  exact Rat.le_trans hD (by rw [e2]; exact Rat.le_trans hB hA)

/-- Exact Reduction Theorem, Martin-Löf form: the blocking lock produces a genuine
    ContinuumLimit.UniformLinearLowerBoundWitness carrying c1 = κ · c_strong / C_scale. -/
def rg_blocking_locks_linearLowerBoundWitness {L : LatticeSequence} (B : RGBlockingLock L) :
    UniformLinearLowerBoundWitness L :=
  ⟨B.c1, B.N₀, B.c1_pos, rg_blocking_locks_linear_bound B⟩

/-- Exact Reduction Theorem rg_blocking_locks_uniform_c1:
    the blocking lock produces a genuine ContinuumLimit.UniformGapWitness on Δ_phys,
    with explicit δ = c1 = κ · c_strong / C_scale > 0. -/
def rg_blocking_locks_uniform_c1 {L : LatticeSequence} (B : RGBlockingLock L) :
    UniformGapWitness L :=
  uniformGapWitness_of_linearLowerBound (rg_blocking_locks_linearLowerBoundWitness B)

/-- The locked witness rules out Jaffe–Witten Footnote 2 continuum gap collapse. -/
theorem rg_blocking_locks_rules_out_collapse {L : LatticeSequence} (B : RGBlockingLock L) :
    ¬ TendsToZero L.Δ_phys :=
  uniformGapWitness_rules_out_collapse (rg_blocking_locks_uniform_c1 B)

/-- The locked δ of the witness is exactly c1. -/
theorem rg_blocking_locks_uniform_c1_value {L : LatticeSequence} (B : RGBlockingLock L) :
    (rg_blocking_locks_uniform_c1 B).1 = B.κ * B.c_strong / B.C_scale := rfl

/-! #### Concrete computable blocking trajectory (dyadic), SU(2) c_strong = 1/2 -/

/-- Dyadic cutoff sequence a_n = (1/2)^n, Δ_lat n = (1/2)^(n+1). -/
def dyadicSeq : LatticeSequence where
  a := fun n => ((1 : Rat) / 2) ^ n
  Δ_lat := fun n => ((1 : Rat) / 2) ^ (n + 1)
  a_pos := fun n => rat_pow_pos (by grind) n
  a_limit_zero :=
    { modulus := fun ε _ => ε.den
      spec := fun ε hε n hn => by
        have hp : 0 < ((1 : Rat) / 2) ^ n := rat_pow_pos (by grind) n
        rw [rat_sub_zero, ratAbs_of_nonneg (Rat.le_of_lt hp)]
        exact rat_lt_of_le_of_lt (Rat.le_trans (half_pow_le_invSucc n) (invSucc_antitone_c hn))
          (invSucc_lt_of_den hε) }
  Δ_lat_pos := fun n => rat_pow_pos (by grind) (n + 1)

/-- Blocking trajectory on the dyadic sequence: k(n) = n steps, exact halving q = 1/2,
    blocked gap after j steps = (1/2)^(n+1−j). -/
def dyadicLock : RGBlockingLock dyadicSeq where
  q := 1 / 2
  hq := by grind
  κ := 1
  hκ := by grind
  c_strong := 1 / 2
  hc := by grind
  C_scale := 1
  hC := by grind
  k := fun n => n
  blocked := fun n j => ((1 : Rat) / 2) ^ (n + 1 - j)
  N₀ := 0
  start := fun n => by simp [dyadicSeq]
  step := fun n j _ => by
    show (1 / 2 : Rat) * ((1 : Rat) / 2) ^ (n + 1 - (j + 1)) ≤ ((1 : Rat) / 2) ^ (n + 1 - j)
    by_cases h : j < n + 1
    · have e : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
      rw [e, Rat.pow_succ]
      grind
    · have e1 : n + 1 - (j + 1) = 0 := by omega
      have e2 : n + 1 - j = 0 := by omega
      rw [e1, e2, Rat.pow_zero]
      grind
  cumulative := fun n _ => by rw [Rat.one_mul]; exact Rat.le_refl
  reached := fun n _ => by
    show (1 / 2 : Rat) ≤ ((1 : Rat) / 2) ^ (n + 1 - n)
    have e : n + 1 - n = 1 := by omega
    rw [e, Rat.pow_one]
    exact Rat.le_refl
  scale := fun n _ => by
    show (2 : Rat) ^ n * ((1 : Rat) / 2) ^ n ≤ 1
    rw [rat_half_pow_eq_inv, Rat.div_def, Rat.one_mul,
        Rat.mul_inv_cancel _ (rat_ne_zero_of_pos (rat_pow_pos (by decide) n))]
    exact Rat.le_refl

/-- Exact locked value on the dyadic trajectory: c1 = 1 · (1/2) / 1 = 1/2. -/
theorem dyadicLock_c1_eq : dyadicLock.c1 = 1 / 2 := by
  unfold RGBlockingLock.c1 dyadicLock; grind

theorem dyadicLock_witness_value : (rg_blocking_locks_uniform_c1 dyadicLock).1 = 1 / 2 := by
  rw [rg_blocking_locks_uniform_c1_value]; unfold dyadicLock; grind

/-- Numerical check: at cutoff n = 5, a = 1/32, Δ_lat = 1/64, and c1 · a = 1/64 (tight). -/
theorem dyadic_numeric_check :
    dyadicSeq.a 5 = 1 / 32 ∧ dyadicSeq.Δ_lat 5 = 1 / 64 ∧
    dyadicLock.c1 * dyadicSeq.a 5 = 1 / 64 := by
  unfold dyadicSeq dyadicLock RGBlockingLock.c1
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind


/-! ### 3. Part 3 — Stress test of the crossover window [β_strong, β_weak] -/

/-! #### 3a. Tomboulis-style reflection-positivity / chessboard / center-vortex criterion -/

/-- A blocking trajectory datum: the purely descriptive data of Part 2 (blocked gaps,
    step count, constants), WITHOUT the step inequality and WITHOUT the
    "reached strong coupling" bound. Those two are exactly what the crossover must supply. -/
structure RGBlockingData (L : LatticeSequence) where
  q : Rat
  hq : 0 ≤ q
  κ : Rat
  hκ : 0 < κ
  c_strong : Rat
  hc : 0 < c_strong
  C_scale : Rat
  hC : 0 < C_scale
  k : Nat → Nat
  blocked : Nat → Nat → Rat
  N₀ : Nat
  start : ∀ n : Nat, blocked n 0 = L.Δ_lat n

/-- A Tomboulis-style crossover criterion on blocking data D.
    Reflection positivity gives the chessboard estimate, which controls the blocked gap
    through the center-vortex free energy F_v. The criterion records:
    - vortex free-energy threshold: f₀ ≤ F_v at every blocking step j < k(n) of every
      trajectory n (center-vortex disorder persisting, i.e. no bulk deconfining
      phase transition across the crossover window);
    - the chessboard consequence: a positive vortex threshold yields the blocking
      step inequality with factor q;
    - no bulk transition: the blocked coupling keeps flowing to strong coupling, so
      after k(n) steps the Part 1 strong-coupling bound is reached;
    - cumulative loss control and asymptotic-freedom scale matching. -/
structure VortexCrossoverCriterion (L : LatticeSequence) (D : RGBlockingData L) where
  F_v : Nat → Nat → Rat
  f₀ : Rat
  hf₀ : 0 < f₀
  vortex_threshold : ∀ n j : Nat, j < D.k n → f₀ ≤ F_v n j
  chessboard_step : ∀ n j : Nat, j < D.k n → f₀ ≤ F_v n j →
    D.q * D.blocked n (j + 1) ≤ D.blocked n j
  no_bulk_transition_reaches_strong : ∀ n : Nat, D.N₀ ≤ n →
    (∀ j : Nat, j < D.k n → f₀ ≤ F_v n j) → D.c_strong ≤ D.blocked n (D.k n)
  cumulative_loss_controlled : ∀ n : Nat, D.N₀ ≤ n →
    D.κ * ((1 : Rat) / 2) ^ (D.k n) ≤ D.q ^ (D.k n)
  asymptotic_freedom_scale : ∀ n : Nat, D.N₀ ≤ n →
    (2 : Rat) ^ (D.k n) * L.a n ≤ D.C_scale

/-- If the Tomboulis-style vortex criterion holds across the crossover window, the
    step-scaling hypotheses of Part 2 are discharged: the blocking data becomes a
    genuine RGBlockingLock. -/
def lock_of_vortex_criterion {L : LatticeSequence} {D : RGBlockingData L}
    (V : VortexCrossoverCriterion L D) : RGBlockingLock L where
  q := D.q
  hq := D.hq
  κ := D.κ
  hκ := D.hκ
  c_strong := D.c_strong
  hc := D.hc
  C_scale := D.C_scale
  hC := D.hC
  k := D.k
  blocked := D.blocked
  N₀ := D.N₀
  start := D.start
  step := fun n j hj => V.chessboard_step n j hj (V.vortex_threshold n j hj)
  cumulative := V.cumulative_loss_controlled
  reached := fun n hn =>
    V.no_bulk_transition_reaches_strong n hn (fun j hj => V.vortex_threshold n j hj)
  scale := V.asymptotic_freedom_scale

/-- Vortex criterion ⇒ c1 > 0 locked: a genuine UniformGapWitness with
    δ = κ · c_strong / C_scale. (The criterion's fields are hypotheses about pure
    SU(N); they are not proved here.) -/
def vortex_criterion_locks_uniform_c1 {L : LatticeSequence} {D : RGBlockingData L}
    (V : VortexCrossoverCriterion L D) : UniformGapWitness L :=
  rg_blocking_locks_uniform_c1 (lock_of_vortex_criterion V)

theorem vortex_criterion_rules_out_collapse {L : LatticeSequence} {D : RGBlockingData L}
    (V : VortexCrossoverCriterion L D) : ¬ TendsToZero L.Δ_phys :=
  uniformGapWitness_rules_out_collapse (vortex_criterion_locks_uniform_c1 V)

/-! #### 3b. The exact large-field obstruction for naive (absolute-value) error control -/

/-- Rational model of the large-field plaquette suppression weight e^(−c·β):
    w(β) = 1 / (1 + β), strictly decreasing, small for large β (UV) and of order 1
    at β_eff ~ O(1). -/
def largeFieldWeight (β : Rat) : Rat := 1 / (1 + β)

theorem largeFieldWeight_pos {β : Rat} (hβ : 0 ≤ β) : 0 < largeFieldWeight β := by
  unfold largeFieldWeight
  exact rat_div_pos (by decide) (by grind)

/-- UV small-field regime: for every ε > 0 the weight drops below ε once β ≥ 1/ε. -/
theorem largeFieldWeight_small_in_UV {ε : Rat} (hε : 0 < ε) {β : Rat} (hβ : 1 / ε ≤ β) :
    largeFieldWeight β < ε := by
  unfold largeFieldWeight
  have h1ε : 0 < 1 / ε := rat_div_pos (by decide) hε
  have hpos : 0 < 1 + β := by grind
  rw [Rat.div_lt_iff hpos]
  have hmul : 1 / ε * ε = 1 := Rat.div_mul_cancel (rat_ne_zero_of_pos hε)
  have h2 : 1 / ε * ε ≤ β * ε := Rat.mul_le_mul_of_nonneg_right hβ (Rat.le_of_lt hε)
  rw [hmul] at h2
  grind

/-- At β_eff ~ O(1) the weight is not small: w(1) = 1/2, w(0) = 1. -/
theorem largeFieldWeight_order_one : largeFieldWeight 1 = 1 / 2 ∧ largeFieldWeight 0 = 1 := by
  unfold largeFieldWeight; grind

/-- Naive perturbative bookkeeping: the gap lower bound is
      (small-field contribution) − (large-field error),
    where the large-field error is controlled only in absolute value by C_lf · w(β). -/
def naiveLargeFieldBound (small C_lf β : Rat) : Rat := small - C_lf * largeFieldWeight β

/-- Exact large-field obstruction: if at some crossover coupling the absolute-value
    large-field error C_lf · w(β) is at least the small-field contribution, the naive
    bound is ≤ 0 and certifies no positive gap, no matter how good the UV bound is. -/
theorem naive_large_field_bound_nonpos {small C_lf β : Rat}
    (h : small ≤ C_lf * largeFieldWeight β) : naiveLargeFieldBound small C_lf β ≤ 0 := by
  unfold naiveLargeFieldBound
  grind

/-- Concrete numbers: small-field contribution 1/4, C_lf = 1.
    UV (β = 99): naive bound 1/4 − 1/100 = 6/25 > 0.
    Crossover (β = 1): naive bound 1/4 − 1/2 = −1/4 < 0. -/
theorem naive_bound_UV_positive : naiveLargeFieldBound (1 / 4) 1 99 = 6 / 25 := by
  unfold naiveLargeFieldBound largeFieldWeight; grind
theorem naive_bound_crossover_negative : naiveLargeFieldBound (1 / 4) 1 1 = -(1 / 4) := by
  unfold naiveLargeFieldBound largeFieldWeight; grind

/-! #### 3c. UV small-field + IR strong-coupling bounds do not imply the crossover bound -/

/-- Counterexample family Δ_m, m ∈ Nat, on couplings β:
    IR strong coupling β ≤ 1/2 : value 1/2;
    UV small-field   β ≥ 2   : value 1/2;
    crossover        1/2 < β < 2 : value 1/(m+1), which can be arbitrarily small. -/
def crossoverFamily (m : Nat) (β : Rat) : Rat :=
  if β ≤ 1 / 2 then 1 / 2 else if 2 ≤ β then 1 / 2 else 1 / ((m : Rat) + 1)

def IRStrongBound (Δ : Rat → Rat) (cIR : Rat) : Prop := ∀ β : Rat, β ≤ 1 / 2 → cIR ≤ Δ β
def UVSmallFieldBound (Δ : Rat → Rat) (cUV : Rat) : Prop := ∀ β : Rat, 2 ≤ β → cUV ≤ Δ β
def CrossoverBound (Δ : Rat → Rat) (cX : Rat) : Prop :=
  ∀ β : Rat, 1 / 2 ≤ β → β ≤ 2 → cX ≤ Δ β

theorem crossoverFamily_IR (m : Nat) : IRStrongBound (crossoverFamily m) (1 / 2) := by
  intro β hβ
  unfold crossoverFamily
  rw [ite_eq_left hβ]
  exact Rat.le_refl

theorem crossoverFamily_UV (m : Nat) : UVSmallFieldBound (crossoverFamily m) (1 / 2) := by
  intro β hβ
  unfold crossoverFamily
  have hnot : ¬ β ≤ 1 / 2 := by
    intro h
    have : (2 : Rat) ≤ 1 / 2 := Rat.le_trans hβ h
    exact absurd this (by grind)
  rw [ite_eq_right hnot, ite_eq_left hβ]
  exact Rat.le_refl

theorem crossoverFamily_mid (m : Nat) : crossoverFamily m 1 = 1 / ((m : Rat) + 1) := by
  unfold crossoverFamily
  rw [ite_eq_right (by grind), ite_eq_right (by grind)]

/-- Logical non-implication: no positive crossover constant cX is forced by the IR
    strong-coupling bound and the UV small-field bound together. For every candidate
    cX > 0 some member of the family satisfies both endpoint bounds (with 1/2) but
    violates the crossover bound at β = 1. Hence a genuinely non-perturbative
    middle-regime bound is indispensable. -/
theorem uv_ir_bounds_do_not_imply_crossover :
    ¬ ∃ cX : Rat, 0 < cX ∧ ∀ Δ : Rat → Rat,
      IRStrongBound Δ (1 / 2) → UVSmallFieldBound Δ (1 / 2) → CrossoverBound Δ cX := by
  rintro ⟨cX, hcX, hall⟩
  have hX := hall (crossoverFamily cX.den) (crossoverFamily_IR _) (crossoverFamily_UV _)
  have h1 : cX ≤ crossoverFamily cX.den 1 := hX 1 (by grind) (by grind)
  rw [crossoverFamily_mid] at h1
  have h2 : 1 / ((cX.den : Rat) + 1) < cX := invSucc_lt_of_den hcX
  exact Rat.lt_irrefl (rat_lt_of_le_of_lt h1 h2)


/-! #### 3d. Signed (positive) large-field contribution vs. absolute-value error control

    Naive perturbative RG (Balaban-style) splits the blocked gap as
        Δ = (small-field contribution) + (large-field contribution)
    and treats the large-field sector as an ERROR, bounding it only in absolute value by
    C_lf · w(β). That bound is useless once w(β_eff) ~ O(1) (3b).

    A positive-curvature mechanism on compact SU(2) ≅ S³ treats the large-field sector
    differently: configurations wandering far from 1 feel the positive curvature /
    Lichnerowicz spectral cost λ₁ ≥ 3/4 (CurvatureRebound.su2_lichnerowicz_gap), so the
    large-field sector can contribute a SIGNED, non-negative amount to the gap instead
    of a negative error. The inequality that locks c1 across the crossover is then a
    signed lower bound on the large-field sector's contribution, not an absolute-value
    suppression bound. -/

/-- Sector decomposition of a gap: small-field part + signed large-field part. -/
def sectorSum (small large : Rat) : Rat := small + large

/-- Signed large-field bound: if the large-field sector contributes at least
    ℓ_lf (which may be 0, i.e. merely non-negative) and the small-field sector at
    least s, the gap is at least s + ℓ_lf — with NO smallness requirement on the
    large-field weight w(β). -/
theorem signed_large_field_lower_bound {small large s ℓ : Rat}
    (hs : s ≤ small) (hl : ℓ ≤ large) : s + ℓ ≤ sectorSum small large := by
  unfold sectorSum
  grind

/-- The naive absolute-value bound is never better than the signed bound when the
    large-field sector is non-negative, and is strictly worse when the large-field
    sector is positive: naive = small − err ≤ small ≤ small + large = signed total,
    provided err ≥ 0 and large ≥ 0. -/
theorem naive_bound_le_signed_total {small large err : Rat}
    (herr : 0 ≤ err) (hl : 0 ≤ large) :
    small - err ≤ sectorSum small large := by
  unfold sectorSum
  grind

/-- Positive curvature input: if the large-field sector contribution is bounded below
    by a non-negative weight ω times the Lichnerowicz eigenvalue λ of SU(2) ≅ S³, and λ
    satisfies the Bochner–Lichnerowicz hypotheses, then the large-field sector is
    non-negative (in fact ≥ ω · 3/4). This is the precise sense in which large-field
    fluctuations on compact positively curved S³ can HELP the gap. -/
theorem su2_signed_large_field_from_lichnerowicz {large ω lam sqN E : Rat}
    (hω : 0 ≤ ω) (hlam : 0 < lam) (hN : 0 < sqN) (hDirichlet : E = lam * sqN)
    (hBochner : (1 / 3) * (lam * lam * sqN) + (1 / 2) * E ≤ lam * E)
    (hsigned : ω * lam ≤ large) :
    0 ≤ ω * (3 / 4) ∧ ω * (3 / 4) ≤ large := by
  have hL := su2_lichnerowicz_gap hlam hN hDirichlet hBochner
  have h1 : ω * (3 / 4) ≤ ω * lam := Rat.mul_le_mul_of_nonneg_left hL hω
  exact ⟨Rat.mul_nonneg hω (by grind), Rat.le_trans h1 hsigned⟩

/-- The exact remaining crossover inequality, stated as a signed hypothesis:
    across the crossover window the large-field sector contributes a signed amount
    bounded below by ℓ_lf, and the small-field sector by s, with s + ℓ_lf ≥ c_cross > 0.
    If this holds, the gap is bounded below by c_cross throughout the window. -/
theorem signed_crossover_bound {Δ small large : Rat → Rat} {s ℓ c_cross : Rat}
    (hdecomp : ∀ β : Rat, Δ β = sectorSum (small β) (large β))
    (hs : ∀ β : Rat, 1 / 2 ≤ β → β ≤ 2 → s ≤ small β)
    (hsigned : ∀ β : Rat, 1 / 2 ≤ β → β ≤ 2 → ℓ ≤ large β)
    (hcross : c_cross ≤ s + ℓ) :
    CrossoverBound Δ c_cross := by
  intro β h1 h2
  rw [hdecomp β]
  exact Rat.le_trans hcross (signed_large_field_lower_bound (hs β h1 h2) (hsigned β h1 h2))

/-- Contrast: the same conclusion CANNOT be obtained from the absolute-value bound
    alone at β = 1, where the naive bound is negative (naive_bound_crossover_negative),
    while a signed non-negative large-field contribution keeps the full small-field
    contribution 1/4. Concrete witness: small = 1/4, large = 1/8, naive error 1/2. -/
theorem signed_vs_naive_numeric :
    naiveLargeFieldBound (1 / 4) 1 1 = -(1 / 4) ∧
    sectorSum (1 / 4) (1 / 8) = 3 / 8 ∧
    naiveLargeFieldBound (1 / 4) 1 1 < sectorSum (1 / 4) (1 / 8) := by
  unfold naiveLargeFieldBound largeFieldWeight sectorSum
  grind

/-- HONESTY: the signed bound is a genuine hypothesis, not a consequence of the
    endpoint bounds. The counterexample family of 3c has, in sector language,
    large-field contribution 1/(m+1) − 1/2 < 0 in the middle for m ≥ 2, so a negative
    signed large-field contribution is logically compatible with the IR and UV bounds. -/
theorem negative_signed_large_field_compatible_with_endpoints (m : Nat) (hm : 2 ≤ m) :
    crossoverFamily m 1 - 1 / 2 < 0 := by
  rw [crossoverFamily_mid]
  have hm' : (2 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hpos : 0 < (m : Rat) + 1 := by grind
  have h : 1 / ((m : Rat) + 1) ≤ 1 / 3 := by
    rw [rat_div_le_iff hpos]
    grind
  grind


/-! ### 4. Part 4 — Global Trend Across the Crossover Window
       (No Interior Valley, Free-Energy Convexity, and Non-Abelian Monotonicity)

    HONESTY NOTE FOR PART 4.
    * Convexity of the free energy f(β) = (1/|Λ|) log Z(β) in β holds for every β,
      for any finite lattice and any gauge group, because f''(β) = Var(S) ≥ 0.
      Here it is an explicit hypothesis (ConvexFreeEnergy); what is PROVED is the
      consequence: the discrete derivative (average plaquette) is non-decreasing.
    * Plaquette monotonicity does NOT by itself give a lower bound on the mass gap.
      The global trend needed for the gap is NoInteriorValley for the gap profile
      (or for the physical ratio Δ_lat/a) across [β_strong, β_weak]. Whether pure
      non-Abelian SU(N) satisfies that — a GKS-style monotonicity for the mass gap —
      is the exact remaining global target; it is a hypothesis in the bridge below. -/

/-! #### 4a. Free-energy convexity ⇒ global plaquette monotonicity -/

/-- Cross-multiplication for two ratios with positive denominators. -/
theorem rat_div_le_div_iff {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have hb0 := rat_ne_zero_of_pos hb
  have hd0 := rat_ne_zero_of_pos hd
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos hb hd))
    have eL : a / b * (b * d) = a * d := by
      rw [Rat.div_def]
      have : a * b⁻¹ * (b * d) = a * (b⁻¹ * b) * d := by grind
      rw [this, Rat.inv_mul_cancel _ hb0, Rat.mul_one]
    have eR : c / d * (b * d) = c * b := by
      rw [Rat.div_def]
      have : c * d⁻¹ * (b * d) = c * (d⁻¹ * d) * b := by grind
      rw [this, Rat.inv_mul_cancel _ hd0, Rat.mul_one]
    rwa [eL, eR] at h1
  · intro h
    have hbd : 0 < b * d := Rat.mul_pos hb hd
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hbd))
    have eL : a * d * (b * d)⁻¹ = a / b := by
      rw [Rat.inv_mul_rev, Rat.div_def]
      have : a * d * (d⁻¹ * b⁻¹) = a * (d * d⁻¹) * b⁻¹ := by grind
      rw [this, Rat.mul_inv_cancel _ hd0, Rat.mul_one]
    have eR : c * b * (b * d)⁻¹ = c / d := by
      rw [Rat.inv_mul_rev, Rat.div_def]
      have : c * b * (d⁻¹ * b⁻¹) = c * (b * b⁻¹) * d⁻¹ := by grind
      rw [this, Rat.mul_inv_cancel _ hb0, Rat.mul_one]
    rwa [eL, eR] at h1

/-- Secant (slope) convexity of a free energy f on β > 0:
    for 0 < x < y < z, slope(x,y) ≤ slope(y,z). For the Wilson free energy the slope
    is the average plaquette, and convexity follows from f'' = Var(S) ≥ 0. -/
def ConvexFreeEnergy (f : Rat → Rat) : Prop :=
  ∀ x y z : Rat, 0 < x → x < y → y < z →
    (f y - f x) / (y - x) ≤ (f z - f y) / (z - y)

/-- Discrete derivative of f with step h > 0 (average plaquette at resolution h). -/
def plaquetteExp (f : Rat → Rat) (h : Rat) (β : Rat) : Rat := (f (β + h) - f β) / h

/-- Three-point chord inequality: slope(x,y) ≤ slope(x,z) for x < y < z. -/
theorem convex_slope_left {f : Rat → Rat} (hf : ConvexFreeEnergy f) {x y z : Rat}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (f y - f x) / (y - x) ≤ (f z - f x) / (z - x) := by
  have hs := (rat_div_le_div_iff (a := f y - f x) (b := y - x) (c := f z - f y) (d := z - y)
    (by grind) (by grind)).mp (hf x y z hx hxy hyz)
  apply (rat_div_le_div_iff (by grind) (by grind)).mpr
  grind

/-- Three-point chord inequality: slope(x,z) ≤ slope(y,z) for x < y < z. -/
theorem convex_slope_right {f : Rat → Rat} (hf : ConvexFreeEnergy f) {x y z : Rat}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (f z - f x) / (z - x) ≤ (f z - f y) / (z - y) := by
  have hs := (rat_div_le_div_iff (a := f y - f x) (b := y - x) (c := f z - f y) (d := z - y)
    (by grind) (by grind)).mp (hf x y z hx hxy hyz)
  apply (rat_div_le_div_iff (by grind) (by grind)).mpr
  grind

/-- Slopes increase when both endpoints move right: slope(x, x+h) ≤ slope(y, y+h)
    for 0 < x ≤ y and h > 0. -/
theorem convex_forward_slope_mono {f : Rat → Rat} (hf : ConvexFreeEnergy f) {h : Rat}
    (hh : 0 < h) {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) :
    (f (x + h) - f x) / h ≤ (f (y + h) - f y) / h := by
  -- normalize denominators
  have nx : (f (x + h) - f x) / (x + h - x) = (f (x + h) - f x) / h := by congr 1; grind
  have ny : (f (y + h) - f y) / (y + h - y) = (f (y + h) - f y) / h := by congr 1; grind
  by_cases hxy' : x < y
  · by_cases hsep : x + h ≤ y
    · by_cases heq : x + h < y
      · -- x < x+h < y < y+h
        have a1 := hf x (x + h) y hx (by grind) heq
        have a2 := convex_slope_left hf (x := x + h) (y := y) (z := y + h) (by grind) heq
          (by grind)
        have a3 := convex_slope_right hf (x := x + h) (y := y) (z := y + h) (by grind) heq
          (by grind)
        rw [nx] at a1
        rw [ny] at a3
        exact Rat.le_trans a1 (Rat.le_trans a2 a3)
      · -- y = x + h
        have hyx : y = x + h := Rat.le_antisymm (Rat.not_lt.mp heq) hsep
        subst hyx
        have a1 := hf x (x + h) (x + h + h) hx (by grind) (by grind)
        have a3 : (f (x + h) - f x) / (x + h - x) = (f (x + h) - f x) / h := by
          congr 1
        have a4 : (f (x + h + h) - f (x + h)) / (x + h + h - (x + h)) =
            (f (x + h + h) - f (x + h)) / h := by
          congr 1
        rw [a3, a4] at a1
        exact a1
    · -- x < y < x+h < y+h
      have hyh : y < x + h := Rat.not_le.mp hsep
      have a1 := convex_slope_right hf hx hxy' hyh
      have a2 := convex_slope_left hf (x := y) (y := x + h) (z := y + h) (by grind) hyh
        (by grind)
      rw [nx] at a1
      rw [ny] at a2
      exact Rat.le_trans a1 a2
  · have hyx : y = x := Rat.le_antisymm (Rat.not_lt.mp hxy') hxy
    rw [hyx]
    exact Rat.le_refl

/-- Free-energy convexity ⇒ the average plaquette is globally monotonically
    non-decreasing in β > 0, for every resolution h > 0. -/
theorem convex_freeEnergy_implies_monotone_plaquette {f : Rat → Rat}
    (hf : ConvexFreeEnergy f) {h : Rat} (hh : 0 < h) :
    ∀ β₁ β₂ : Rat, 0 < β₁ → β₁ ≤ β₂ → plaquetteExp f h β₁ ≤ plaquetteExp f h β₂ :=
  fun _ _ h1 h2 => convex_forward_slope_mono hf hh h1 h2

/-! #### 4b. No interior valley -/

/-- Minimum of two rationals. -/
def ratMin (a b : Rat) : Rat := if a ≤ b then a else b

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin
  split
  · exact Rat.le_refl
  · rename_i h; exact Rat.le_of_lt (Rat.not_le.mp h)

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin
  split
  · rename_i h; exact h
  · exact Rat.le_refl

theorem le_ratMin {a b c : Rat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ ratMin a b := by
  unfold ratMin
  split
  · exact ha
  · exact hb

theorem ratMin_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < ratMin a b := by
  unfold ratMin
  split
  · exact ha
  · exact hb

/-- No interior valley on [b_lo, b_hi]: every interior value is at least the
    smaller endpoint value. -/
def NoInteriorValley (R : Rat → Rat) (b_lo b_hi : Rat) : Prop :=
  ∀ b : Rat, b_lo ≤ b → b ≤ b_hi → ratMin (R b_lo) (R b_hi) ≤ R b

def MonotoneOn (R : Rat → Rat) (b_lo b_hi : Rat) : Prop :=
  ∀ x y : Rat, b_lo ≤ x → x ≤ y → y ≤ b_hi → R x ≤ R y

/-- Monotone decreasing — the typical shape of the lattice mass gap / string tension
    in lattice units as β grows. -/
def AntitoneOn (R : Rat → Rat) (b_lo b_hi : Rat) : Prop :=
  ∀ x y : Rat, b_lo ≤ x → x ≤ y → y ≤ b_hi → R y ≤ R x

/-- Quasi-concavity: no interior valley on EVERY subinterval of [b_lo, b_hi]. -/
def QuasiConcaveOn (R : Rat → Rat) (b_lo b_hi : Rat) : Prop :=
  ∀ x y : Rat, b_lo ≤ x → x ≤ y → y ≤ b_hi → NoInteriorValley R x y

theorem monotone_implies_noInteriorValley {R : Rat → Rat} {b_lo b_hi : Rat}
    (hm : MonotoneOn R b_lo b_hi) : NoInteriorValley R b_lo b_hi := by
  intro b hb1 hb2
  exact Rat.le_trans (ratMin_le_left _ _) (hm b_lo b Rat.le_refl hb1 hb2)

theorem antitone_implies_noInteriorValley {R : Rat → Rat} {b_lo b_hi : Rat}
    (hm : AntitoneOn R b_lo b_hi) : NoInteriorValley R b_lo b_hi := by
  intro b hb1 hb2
  exact Rat.le_trans (ratMin_le_right _ _) (hm b b_hi hb1 hb2 Rat.le_refl)

theorem quasiconcave_implies_noInteriorValley {R : Rat → Rat} {b_lo b_hi : Rat}
    (hlo : b_lo ≤ b_hi) (hq : QuasiConcaveOn R b_lo b_hi) : NoInteriorValley R b_lo b_hi :=
  hq b_lo b_hi Rat.le_refl hlo Rat.le_refl

/-- Antitone profiles are quasi-concave. -/
theorem antitone_implies_quasiconcave {R : Rat → Rat} {b_lo b_hi : Rat}
    (hm : AntitoneOn R b_lo b_hi) : QuasiConcaveOn R b_lo b_hi := by
  intro x y hx hxy hy b hb1 hb2
  exact Rat.le_trans (ratMin_le_right _ _) (hm b y (Rat.le_trans hx hb1) hb2 hy)

/-- Monotone profiles are quasi-concave. -/
theorem monotone_implies_quasiconcave {R : Rat → Rat} {b_lo b_hi : Rat}
    (hm : MonotoneOn R b_lo b_hi) : QuasiConcaveOn R b_lo b_hi := by
  intro x y hx hxy hy b hb1 hb2
  exact Rat.le_trans (ratMin_le_left _ _) (hm x b hx hb1 (Rat.le_trans hb2 hy))

/-- Global Trend Theorem: no interior valley plus positive endpoint bounds gives a
    uniform positive lower bound on the WHOLE crossover window, with no local
    computation in the middle. -/
theorem global_trend_locks_crossover {R : Rat → Rat} {b_strong b_weak c_lo c_hi : Rat}
    (hnv : NoInteriorValley R b_strong b_weak)
    (hc_lo : 0 < c_lo) (hlo : c_lo ≤ R b_strong)
    (hc_hi : 0 < c_hi) (hhi : c_hi ≤ R b_weak) :
    ∀ b : Rat, b_strong ≤ b → b ≤ b_weak →
      0 < ratMin c_lo c_hi ∧ ratMin c_lo c_hi ≤ R b := by
  intro b hb1 hb2
  refine ⟨ratMin_pos hc_lo hc_hi, ?_⟩
  exact Rat.le_trans (le_ratMin (Rat.le_trans (ratMin_le_left _ _) hlo)
    (Rat.le_trans (ratMin_le_right _ _) hhi)) (hnv b hb1 hb2)

/-- The Part 3 counterexample family violates "no interior valley" on [1/2, 2] for m ≥ 2:
    its middle value 1/(m+1) is ≤ 1/3 < 1/2 = min of the endpoint values. -/
theorem crossoverFamily_violates_noInteriorValley (m : Nat) (hm : 2 ≤ m) :
    ¬ NoInteriorValley (crossoverFamily m) (1 / 2) 2 := by
  intro hnv
  have h := hnv 1 (by grind) (by grind)
  have e_lo : crossoverFamily m (1 / 2) = 1 / 2 := by
    unfold crossoverFamily; rw [ite_eq_left (by grind)]
  have e_hi : crossoverFamily m 2 = 1 / 2 := by
    unfold crossoverFamily
    rw [ite_eq_right (by grind), ite_eq_left (by grind)]
  rw [e_lo, e_hi, crossoverFamily_mid] at h
  have hmin : ratMin (1 / 2 : Rat) (1 / 2) = 1 / 2 := by unfold ratMin; rw [ite_eq_left (by grind)]
  rw [hmin] at h
  have hm' : (2 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hpos : 0 < (m : Rat) + 1 := by grind
  have h3 : 1 / ((m : Rat) + 1) ≤ 1 / 3 := by
    rw [rat_div_le_iff hpos]; grind
  have hle : (1 / 2 : Rat) ≤ 1 / 3 := Rat.le_trans h h3
  exact absurd hle (by grind)

/-! #### 4c. Non-Abelian monotonicity bridge ⇒ UniformGapWitness -/

/-- Global trend bridge. The profile controls the physical gap at each cutoff:
    - realizes / in_window: the controlling profile value at cutoff n ≥ N₀ is the
      profile evaluated at a coupling β(n) inside [β_strong, β_weak] (for a blocked
      profile, the coupling reached by blocking the UV part);
    - controls: that profile value is ≤ Δ_phys n;
    - no_interior_valley: the global non-Abelian monotonicity / GKS-replacement
      target for the profile across the window;
    - positive endpoint bounds. -/
structure NonAbelianMonotonicityBridge (L : LatticeSequence) where
  β : Nat → Rat
  profile : Rat → Rat
  β_strong : Rat
  β_weak : Rat
  c_lo : Rat
  c_hi : Rat
  N₀ : Nat
  in_window : ∀ n : Nat, N₀ ≤ n → β_strong ≤ β n ∧ β n ≤ β_weak
  controls : ∀ n : Nat, N₀ ≤ n → profile (β n) ≤ L.Δ_phys n
  no_interior_valley : NoInteriorValley profile β_strong β_weak
  hc_lo : 0 < c_lo
  endpoint_strong : c_lo ≤ profile β_strong
  hc_hi : 0 < c_hi
  endpoint_weak : c_hi ≤ profile β_weak

/-- The global trend discharges the crossover bound: every cutoff n ≥ N₀ has
    Δ_phys n ≥ min(c_lo, c_hi) > 0. -/
theorem global_trend_locks_uniform_gap {L : LatticeSequence}
    (B : NonAbelianMonotonicityBridge L) :
    ∀ n : Nat, B.N₀ ≤ n → ratMin B.c_lo B.c_hi ≤ L.Δ_phys n := by
  intro n hn
  have hw := B.in_window n hn
  have hg := global_trend_locks_crossover B.no_interior_valley B.hc_lo B.endpoint_strong
    B.hc_hi B.endpoint_weak (B.β n) hw.1 hw.2
  exact Rat.le_trans hg.2 (B.controls n hn)

/-- Global trend ⇒ genuine ContinuumLimit.UniformGapWitness with δ = min(c_lo, c_hi). -/
def global_trend_uniformGapWitness {L : LatticeSequence}
    (B : NonAbelianMonotonicityBridge L) : UniformGapWitness L :=
  ⟨ratMin B.c_lo B.c_hi, B.N₀, ratMin_pos B.hc_lo B.hc_hi, global_trend_locks_uniform_gap B⟩

/-- Global trend ⇒ Jaffe–Witten Footnote 2 gap collapse is ruled out. -/
theorem global_trend_rules_out_collapse {L : LatticeSequence}
    (B : NonAbelianMonotonicityBridge L) : ¬ TendsToZero L.Δ_phys :=
  uniformGapWitness_rules_out_collapse (global_trend_uniformGapWitness B)

/-- Equivalent antitone (GKS-style) form: a monotonically decreasing profile across
    the window has no interior valley, so the antitone bound is a sufficient
    replacement for the bridge's no-interior-valley field. -/
theorem antitone_profile_noInteriorValley {profile : Rat → Rat} {β_strong β_weak : Rat}
    (hanti : AntitoneOn profile β_strong β_weak) :
    NoInteriorValley profile β_strong β_weak :=
  antitone_implies_noInteriorValley hanti

end YMNative
