/-
  YMNative/PhotonVsSU2Obstruction.lean

  Exact structural contrast between the U(1) photon ("pebbles": additive, linear,
  continuous center S¹, explicitly realizing a near-vacuum sequence R(ψ_k) → 1) and
  SU(2) ("water droplets": non-Abelian cohesion, discrete center Z(SU(2)) = {+1, -1},
  broken continuous 1-form electric symmetry, vanishing linear gauge-invariant
  gluon modes).

  HONESTY NOTE (read first).
  • Every algebraic / geometric obstruction below is proved unconditionally on the
    existing exact rational model SU2Q ≅ S³ (unit quaternions over ℚ).
  • The "U(1) photon profile" is an EXPLICIT RATIONAL MODEL of the free-photon
    transfer spectrum of compact U(1) lattice gauge theory in d = 4: the free photon
    is massless with dispersion ω(p) = 2 |sin(p/2)|, and its single-step transfer
    eigenvalue is e^{-a ω(p)} ≈ 1 / (1 + ω(p)). We take the momentum sequence
    p_k = 1/(k+2) and set R(k) := 1 / (1 + p_k) = (k+2)/(k+3). This is a stipulated
    model of the photon spectrum (consistent with masslessness of the free photon),
    not a derivation of the U(1) transfer matrix from a Hilbert space. It is used only
    to show that the Δ = 0 side of the TimeInertia dichotomy
    (no_uniform_ceiling_iff_near_vacuum) is literally realized by free photons.
  • What is NOT proved: that 4D pure SU(2) has no near-vacuum sequence. The
    obstructions kill the LINEAR adjoint (gluon) and CONTINUOUS-center Goldstone
    mechanisms that produce photons, but nonlinear color-singlet composite massless
    excitations (massless glueball / emergent IR CFT) are a separate, still-open
    non-perturbative question, recorded as NonlinearSingletObstructionFrontier.

  Pure Lean 4 (v4.37.0-rc1), no Mathlib, zero sorry, zero custom axioms,
  zero native_decide.
-/

import YMNative.TimeInertiaExclusion

namespace YMNative
namespace PhotonVsSU2

/-! ### Part 0 — Small rational helpers -/

theorem pv_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h : 0 ≤ (-x) * (-x) := Rat.mul_nonneg (by grind) (by grind)
    grind

theorem pv_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hneg : 0 < -x := by grind
    have hmul : 0 < (-x) * (-x) := Rat.mul_pos hneg hneg
    grind

theorem pv_natCast_succ (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
  rw [Rat.natCast_add]; rfl

theorem pv_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  exact_mod_cast Nat.zero_le n

theorem pv_succ_pos (n : Nat) : (0 : Rat) < (n : Rat) + 1 := by
  have := pv_natCast_nonneg n; grind

/-- 0 < 1 / x for x > 0. -/
theorem pv_one_div_pos {x : Rat} (hx : 0 < x) : 0 < 1 / x := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr hx

theorem pv_div_self {y : Rat} (hy : y ≠ 0) : y / y = 1 := by
  rw [Rat.div_def]
  exact Rat.mul_inv_cancel y hy

/-- x / y ≤ 1 when 0 < y and x ≤ y. -/
theorem pv_div_le_one {x y : Rat} (hxy : x ≤ y) (hy : 0 < y) : x / y ≤ 1 := by
  have hne : y ≠ 0 := by grind
  have h1 : y / y = 1 := pv_div_self hne
  have h2 : x / y ≤ y / y := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right hxy (Rat.le_of_lt (Rat.inv_pos.mpr hy))
  grind

/-- Division antitone in the denominator for positive denominators and nonnegative numerator. -/
theorem pv_div_le_div_den {x y z : Rat} (hx : 0 ≤ x) (hy : 0 < y) (hyz : y ≤ z) :
    x / z ≤ x / y := by
  have hz : 0 < z := by grind
  have hyz_inv : z⁻¹ ≤ y⁻¹ := TimeInertia.ti_inv_le_inv hy hyz
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_left hyz_inv hx

/-! ### Part 1 — U(1) Photon ("Pebbles"): explicit near-vacuum sequence R(ψ_k) → 1 -/

/-- Momentum of the k-th long-wavelength photon mode: p_k = 1 / (k + 2). -/
def photonMomentum (k : Nat) : Rat := 1 / ((k : Rat) + 2)

theorem photonMomentum_pos (k : Nat) : 0 < photonMomentum k :=
  pv_one_div_pos (by have := pv_natCast_nonneg k; grind)

/-- Model transfer Rayleigh quotient of the free photon mode p_k:
    R(k) = 1 / (1 + p_k) = (k + 2) / (k + 3). -/
def photonRayleigh (k : Nat) : Rat := ((k : Rat) + 2) / ((k : Rat) + 3)

/-- The defining relation R(k) = 1 / (1 + p_k) with p_k = 1/(k+2). -/
theorem photonRayleigh_eq (k : Nat) :
    photonRayleigh k = 1 / (1 + photonMomentum k) := by
  unfold photonRayleigh photonMomentum
  have hk := pv_natCast_nonneg k
  have h2 : ((k : Rat) + 2) ≠ 0 := by grind
  have h3 : ((k : Rat) + 3) ≠ 0 := by grind
  have e1 : 1 + 1 / ((k : Rat) + 2) = ((k : Rat) + 3) * ((k : Rat) + 2)⁻¹ := by
    rw [Rat.div_def, Rat.one_mul]
    have hinv : ((k : Rat) + 2) * ((k : Rat) + 2)⁻¹ = 1 := Rat.mul_inv_cancel _ h2
    grind
  rw [e1]
  have hinv2 : ((k : Rat) + 2)⁻¹ ≠ 0 := by
    intro h
    have := Rat.mul_inv_cancel ((k : Rat) + 2) h2
    rw [h, Rat.mul_zero] at this
    exact absurd this (by decide)
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev, Rat.inv_inv]

theorem photonRayleigh_nonneg (k : Nat) : 0 ≤ photonRayleigh k := by
  unfold photonRayleigh
  rw [Rat.div_def]
  have hk := pv_natCast_nonneg k
  exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))

theorem photonRayleigh_le_one (k : Nat) : photonRayleigh k ≤ 1 := by
  unfold photonRayleigh
  have hk := pv_natCast_nonneg k
  exact pv_div_le_one (by grind) (by grind)

theorem photonRayleigh_pos (k : Nat) : 0 < photonRayleigh k := by
  unfold photonRayleigh
  rw [Rat.div_def]
  have hk := pv_natCast_nonneg k
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind))

/-- The explicit free-photon excited-sector Rayleigh profile. -/
def u1PhotonProfile : TimeInertia.RayleighProfile where
  R := photonRayleigh
  R_nonneg := photonRayleigh_nonneg
  R_le_one := photonRayleigh_le_one

/-- Closed form: 1 - R(k) = 1 / (k + 3). -/
theorem photonRayleigh_gap (k : Nat) :
    1 - photonRayleigh k = 1 / ((k : Rat) + 3) := by
  unfold photonRayleigh
  have hk := pv_natCast_nonneg k
  have h3 : ((k : Rat) + 3) ≠ 0 := by grind
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  have hinv : ((k : Rat) + 3) * ((k : Rat) + 3)⁻¹ = 1 := Rat.mul_inv_cancel _ h3
  grind

/-- Mode k is near-vacuum at level k: 1 - 1/(k+1) < R(k) ≤ 1. -/
theorem photonRayleigh_near_vacuum (k : Nat) :
    1 - invSucc k < photonRayleigh k ∧ photonRayleigh k ≤ 1 := by
  refine ⟨?_, photonRayleigh_le_one k⟩
  have hgap := photonRayleigh_gap k
  have hk := pv_natCast_nonneg k
  have hlt : 1 / ((k : Rat) + 3) < 1 / ((k : Rat) + 1) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    exact TimeInertia.ti_inv_lt_inv (by grind) (by grind)
  unfold invSucc
  grind

/-- **U(1) photon realizes the near-vacuum sequence**: for every k there is a U(1)
    excited photon mode m with 1 - 1/(k+1) < R(m) ≤ 1 (take m = k). -/
theorem u1_photon_realizes_near_vacuum (k : Nat) :
    ∃ m : Nat, 1 - invSucc k < u1PhotonProfile.R m ∧ u1PhotonProfile.R m ≤ 1 :=
  ⟨k, photonRayleigh_near_vacuum k⟩

/-- The photon profile has a near-vacuum sequence in the sense of TimeInertia. -/
theorem u1_photon_has_near_vacuum_sequence : u1PhotonProfile.HasNearVacuumSequence :=
  fun k => ⟨k, (photonRayleigh_near_vacuum k).1⟩

/-- **Free photons literally realize Δ = 0**: the U(1) photon profile has NO uniform
    spectral ceiling λ_max < 1. -/
theorem u1_photon_has_no_uniform_ceiling : ¬ u1PhotonProfile.HasUniformCeiling :=
  (TimeInertia.no_uniform_ceiling_iff_near_vacuum u1PhotonProfile).2
    u1_photon_has_near_vacuum_sequence

/-- The photon gap 1 - R(k) = 1/(k+3) becomes smaller than every positive ε:
    R(k) → 1 in the explicit rational sense. -/
theorem u1_photon_gap_arbitrarily_small {ε : Rat} (hε : 0 < ε) :
    ∃ k : Nat, 1 - photonRayleigh k < ε := by
  obtain ⟨k, hk⟩ := exists_invSucc_lt hε
  refine ⟨k, ?_⟩
  rw [photonRayleigh_gap]
  have hn := pv_natCast_nonneg k
  have hle : 1 / ((k : Rat) + 3) ≤ invSucc k := by
    unfold invSucc
    exact pv_div_le_div_den (by decide) (by grind) (by grind)
  grind

/-! #### Pebble additivity and the continuous center of U(1) -/

/-- The quaternion units i, j, k ∈ SU(2). -/
def su2I : SU2Q := ⟨⟨0, 1, 0, 0⟩, by simp [qNormSq]; grind⟩
def su2J : SU2Q := ⟨⟨0, 0, 1, 0⟩, by simp [qNormSq]; grind⟩
def su2K : SU2Q := ⟨⟨0, 0, 0, 1⟩, by simp [qNormSq]; grind⟩

/-- The rational circle U(1) ⊂ SU(2) is parametrized by the Cayley map cayleyI. -/
abbrev U1Q := { U : SU2Q // IsU1 U }

/-- Embedding of the rational circle as a subtype. -/
def embedU1 (t : Rat) : U1Q := ⟨cayleyI t, cayleyI_isU1 t⟩

/-- **Z(U(1)) = U(1)**: every element of the U(1) circle commutes with every other
    U(1) element; the whole continuous circle is central inside U(1). -/
theorem u1_all_central (u v : U1Q) : u.val ⋆ v.val = v.val ⋆ u.val :=
  u1_comm u.property v.property

/-- Exact Wilson action of a Cayley twist: S(cayleyI t) = 2 t² / (1 + t²). -/
theorem wilsonAction_cayleyI (t : Rat) :
    wilsonAction (cayleyI t) = 2 * (t * t) / (1 + t * t) := by
  unfold wilsonAction halfTr cayleyI cayley3D vec3NormSq
  simp only
  have hD : 1 + (t * t + 0 * 0 + 0 * 0) ≠ 0 := by
    have := pv_sq_nonneg t; grind
  have e : 1 - (1 - (t * t + 0 * 0 + 0 * 0)) / (1 + (t * t + 0 * 0 + 0 * 0)) =
      2 * (t * t) / (1 + t * t) := by
    have hD' : 1 + t * t ≠ 0 := by have := pv_sq_nonneg t; grind
    rw [Rat.div_def, Rat.div_def]
    have hinv : (1 + t * t) * (1 + t * t)⁻¹ = 1 := Rat.mul_inv_cancel _ hD'
    have hzero : t * t + 0 * 0 + 0 * 0 = t * t := by grind
    rw [hzero]
    grind
  exact e

/-- **Continuous center costs arbitrarily little**: the Wilson action of an
    infinitesimal U(1) twist is ≤ 2 t². -/
theorem wilsonAction_cayleyI_le (t : Rat) : wilsonAction (cayleyI t) ≤ 2 * (t * t) := by
  rw [wilsonAction_cayleyI]
  have hs := pv_sq_nonneg t
  have hD : (0 : Rat) < 1 + t * t := by grind
  rw [Rat.div_def]
  have hinv_le : (1 + t * t)⁻¹ ≤ 1 := by
    have h := TimeInertia.ti_inv_le_inv (a := 1) (b := 1 + t * t) (by decide) (by grind)
    have hone : (1 : Rat)⁻¹ = 1 := by grind
    rw [hone] at h
    exact h
  have h2 : 0 ≤ 2 * (t * t) := by grind
  have := Rat.mul_le_mul_of_nonneg_left hinv_le h2
  grind

/-- Quantitative small-twist statement: if t² ≤ ε/2 then the twist action is ≤ ε. -/
theorem u1_continuous_center_arbitrarily_small_action {t ε : Rat}
    (h : t * t ≤ ε / 2) : wilsonAction (cayleyI t) ≤ ε := by
  have h1 := wilsonAction_cayleyI_le t
  have h2 : 2 * (t * t) ≤ 2 * (ε / 2) := by grind
  have h3 : 2 * (ε / 2) = ε := by
    rw [Rat.div_def]
    have : (2 : Rat) * (ε * 2⁻¹) = ε * (2 * 2⁻¹) := by grind
    rw [this, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
  grind

/-- The twist cayleyI t equals 1 iff t = 0. -/
theorem cayleyI_eq_one_iff (t : Rat) : cayleyI t = su2One ↔ t = 0 := by
  constructor
  · intro h
    have hb : (cayleyI t).val.b = su2One.val.b := by rw [h]
    simp only [cayleyI, cayley3D, vec3NormSq, su2One, qOne] at hb
    have hD : 1 + (t * t + 0 * 0 + 0 * 0) ≠ 0 := by have := pv_sq_nonneg t; grind
    have : (2 * t) / (1 + (t * t + 0 * 0 + 0 * 0)) = 0 := hb
    rw [Rat.div_def] at this
    have hinv : (1 + (t * t + 0 * 0 + 0 * 0))⁻¹ ≠ 0 := by
      intro h0
      have := Rat.mul_inv_cancel _ hD
      rw [h0, Rat.mul_zero] at this
      exact absurd this (by decide)
    have h2t : 2 * t = 0 := by
      rcases Rat.mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hinv
    grind
  · intro h; rw [h]; exact cayleyI_zero

/-- **Pebble additivity of U(1)**: two U(1) modes superpose with trivial commutator
    and zero commutator-plaquette (cross-interaction) action. -/
theorem u1_pebble_zero_cohesion {A B : SU2Q} (hA : IsU1 A) (hB : IsU1 B) :
    groupComm A B = su2One ∧ wilsonAction (groupComm A B) = 0 := by
  have h := u1_commutator_trivial hA hB
  exact ⟨h, by rw [h, wilsonAction_one]⟩

/-- Pebble additivity for Cayley photon twists. -/
theorem u1_pebble_zero_cohesion_cayley (s t : Rat) :
    groupComm (cayleyI s) (cayleyI t) = su2One ∧
    wilsonAction (groupComm (cayleyI s) (cayleyI t)) = 0 :=
  u1_pebble_zero_cohesion (cayleyI_isU1 s) (cayleyI_isU1 t)


/-! ### Part 2 — Discrete center Z(SU(2)) = {+1, -1} and water-droplet cohesion -/

/-- Quaternion conjugation g · X · g⁻¹ of a (not necessarily unit) quaternion X by g ∈ SU(2). -/
def quatConjBy (g : SU2Q) (X : Quat) : Quat :=
  qMul (qMul g.val X) (qConj g.val)

/-- A component of an SU(2) element that is nonzero forces the complementary squared
    components to be strictly less than 1; here: if b = c = d = 0 then a² = 1. -/
theorem pv_unit_real_sq {g : SU2Q} (hb : g.val.b = 0) (hc : g.val.c = 0) (hd : g.val.d = 0) :
    g.val.a * g.val.a = 1 := by
  have h := g.property
  unfold qNormSq at h
  rw [hb, hc, hd] at h
  grind

/-- If a² = 1 then a = 1 or a = -1. -/
theorem pv_sq_eq_one {a : Rat} (h : a * a = 1) : a = 1 ∨ a = -1 := by
  by_cases h0 : 0 ≤ a
  · left
    by_cases h1 : a = 1
    · exact h1
    · exfalso
      by_cases hlt : a < 1
      · have : a * a < 1 * a := by
          have hpos : 0 < (1 - a) := by grind
          rcases (show a = 0 ∨ 0 < a by grind) with hz | hp
          · rw [hz] at h; grind
          · exact Rat.mul_lt_mul_of_pos_right hlt hp
        grind
      · have hgt : 1 < a := by grind
        have : 1 * a < a * a := Rat.mul_lt_mul_of_pos_right hgt (by grind)
        grind
  · right
    have hneg : a < 0 := by grind
    by_cases h1 : a = -1
    · exact h1
    · exfalso
      by_cases hlt : a < -1
      · have : a * a > (-1) * a := by
          have := Rat.mul_lt_mul_of_pos_right hlt (show (0:Rat) < -a by grind)
          grind
        grind
      · have hgt : -1 < a := by grind
        have := Rat.mul_lt_mul_of_pos_right hgt (show (0:Rat) < -a by grind)
        grind

/-- **Exact center of SU(2)**: g commutes with every element of SU(2) iff g = +1 or g = -1.
    (Z(SU(2)) = {+1, -1}, discrete, unlike Z(U(1)) = U(1).) -/
theorem su2_center_iff_pm_one (g : SU2Q) :
    (∀ h : SU2Q, g ⋆ h = h ⋆ g) ↔ g = su2One ∨ g = su2NegOne := by
  constructor
  · intro hcomm
    have hi := congrArg Subtype.val (hcomm su2I)
    have hj := congrArg Subtype.val (hcomm su2J)
    have hb : g.val.b = 0 := by
      simp only [su2Mul, su2J, qMul, Quat.mk.injEq] at hj
      grind
    have hc : g.val.c = 0 := by
      simp only [su2Mul, su2I, qMul, Quat.mk.injEq] at hi
      grind
    have hd : g.val.d = 0 := by
      simp only [su2Mul, su2I, qMul, Quat.mk.injEq] at hi
      grind
    have ha := pv_sq_eq_one (pv_unit_real_sq hb hc hd)
    rcases ha with ha | ha
    · left; apply Subtype.ext; cases hg : g.val; simp_all [su2One, qOne]
    · right; apply Subtype.ext; cases hg : g.val; simp_all [su2NegOne, qNegOne]
  · intro h k
    exact su2_center_comm h k

/-- Non-central elements have a nonzero imaginary component. -/
theorem su2_noncentral_imag_ne_zero {g : SU2Q} (h1 : g ≠ su2One) (hm1 : g ≠ su2NegOne) :
    g.val.b ≠ 0 ∨ g.val.c ≠ 0 ∨ g.val.d ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hb : g.val.b = 0 := by
    apply Classical.byContradiction; intro hb; exact h (Or.inl hb)
  have hc : g.val.c = 0 := by
    apply Classical.byContradiction; intro hc; exact h (Or.inr (Or.inl hc))
  have hd : g.val.d = 0 := by
    apply Classical.byContradiction; intro hd; exact h (Or.inr (Or.inr hd))
  rcases pv_sq_eq_one (pv_unit_real_sq hb hc hd) with ha | ha
  · exact h1 (Subtype.ext (by cases hg : g.val; simp_all [su2One, qOne]))
  · exact hm1 (Subtype.ext (by cases hg : g.val; simp_all [su2NegOne, qNegOne]))

/-- Exact commutator plaquette formula with i:
    1 - ½ Tr(g · i · g⁻¹ · i⁻¹) = 2 (c² + d²). -/
theorem su2_commutator_action_i (g : SU2Q) :
    wilsonAction (groupComm g su2I) = 2 * (g.val.c * g.val.c + g.val.d * g.val.d) := by
  have hn := g.property
  unfold qNormSq at hn
  unfold wilsonAction halfTr groupComm su2Mul su2Inv su2I qMul qConj
  simp only
  grind

/-- Exact commutator plaquette formula with j:
    1 - ½ Tr(g · j · g⁻¹ · j⁻¹) = 2 (b² + d²). -/
theorem su2_commutator_action_j (g : SU2Q) :
    wilsonAction (groupComm g su2J) = 2 * (g.val.b * g.val.b + g.val.d * g.val.d) := by
  have hn := g.property
  unfold qNormSq at hn
  unfold wilsonAction halfTr groupComm su2Mul su2Inv su2J qMul qConj
  simp only
  grind

/-- Exact commutator plaquette formula with k:
    1 - ½ Tr(g · k · g⁻¹ · k⁻¹) = 2 (b² + c²). -/
theorem su2_commutator_action_k (g : SU2Q) :
    wilsonAction (groupComm g su2K) = 2 * (g.val.b * g.val.b + g.val.c * g.val.c) := by
  have hn := g.property
  unfold qNormSq at hn
  unfold wilsonAction halfTr groupComm su2Mul su2Inv su2K qMul qConj
  simp only
  grind

/-- g · i ≠ i · g whenever c ≠ 0 or d ≠ 0. -/
theorem su2_not_commute_i {g : SU2Q} (h : g.val.c ≠ 0 ∨ g.val.d ≠ 0) :
    g ⋆ su2I ≠ su2I ⋆ g := by
  intro heq
  have := congrArg Subtype.val heq
  simp only [su2Mul, su2I, qMul, Quat.mk.injEq] at this
  grind

/-- g · j ≠ j · g whenever b ≠ 0 or d ≠ 0. -/
theorem su2_not_commute_j {g : SU2Q} (h : g.val.b ≠ 0 ∨ g.val.d ≠ 0) :
    g ⋆ su2J ≠ su2J ⋆ g := by
  intro heq
  have := congrArg Subtype.val heq
  simp only [su2Mul, su2J, qMul, Quat.mk.injEq] at this
  grind

/-- **Quantitative non-Abelian cohesion**: for EVERY g ∈ SU(2) outside the center
    {+1, -1}, there is h ∈ {i, j} such that g and h do not commute AND the commutator
    plaquette action 1 - ½ Tr([g, h]) is strictly positive, given by the exact formula
    2(c² + d²) (h = i) or 2(b² + d²) (h = j). -/
theorem su2_noncentral_strict_commutator_cost (g : SU2Q)
    (h1 : g ≠ su2One) (hm1 : g ≠ su2NegOne) :
    ∃ h : SU2Q, (h = su2I ∨ h = su2J) ∧ g ⋆ h ≠ h ⋆ g ∧
      0 < wilsonAction (groupComm g h) := by
  have him := su2_noncentral_imag_ne_zero h1 hm1
  by_cases hcd : g.val.c ≠ 0 ∨ g.val.d ≠ 0
  · refine ⟨su2I, Or.inl rfl, su2_not_commute_i hcd, ?_⟩
    rw [su2_commutator_action_i]
    rcases hcd with hc | hd
    · have := pv_sq_pos hc; have := pv_sq_nonneg g.val.d; grind
    · have := pv_sq_pos hd; have := pv_sq_nonneg g.val.c; grind
  · have hb : g.val.b ≠ 0 := by grind
    refine ⟨su2J, Or.inr rfl, su2_not_commute_j (Or.inl hb), ?_⟩
    rw [su2_commutator_action_j]
    have := pv_sq_pos hb; have := pv_sq_nonneg g.val.d; grind

/-! #### Water-droplet non-additivity on the su(2) Lie algebra (Vec3Q) -/

/-- Dot product on ℚ³. -/
def vec3Dot (u v : Vec3Q) : Rat := u.x * v.x + u.y * v.y + u.z * v.z

/-- Cross product on ℚ³, the su(2) Lie bracket [A, B] = A × B. -/
def vec3Cross (u v : Vec3Q) : Vec3Q :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Lagrange's identity: |A × B|² + (A · B)² = |A|² |B|². -/
theorem vec3_lagrange (A B : Vec3Q) :
    vec3NormSq (vec3Cross A B) + vec3Dot A B * vec3Dot A B =
      vec3NormSq A * vec3NormSq B := by
  cases A; cases B
  unfold vec3NormSq vec3Cross vec3Dot
  simp only
  grind

/-- |A × B|² ≤ |A|² |B|². -/
theorem vec3_cross_normSq_le (A B : Vec3Q) :
    vec3NormSq (vec3Cross A B) ≤ vec3NormSq A * vec3NormSq B := by
  have h := vec3_lagrange A B
  have := pv_sq_nonneg (vec3Dot A B)
  grind

/-- A × B ≠ 0 implies |A × B|² > 0. -/
theorem vec3NormSq_pos_of_ne_zero {u : Vec3Q} (hu : u ≠ vec3Zero) : 0 < vec3NormSq u := by
  unfold vec3NormSq
  have hx : 0 ≤ u.x * u.x := pv_sq_nonneg _
  have hy : 0 ≤ u.y * u.y := pv_sq_nonneg _
  have hz : 0 ≤ u.z * u.z := pv_sq_nonneg _
  by_cases h0 : u.x * u.x + u.y * u.y + u.z * u.z = 0
  · exfalso
    apply hu
    have hx0 : u.x = 0 := by
      by_cases h : u.x = 0
      · exact h
      · have := pv_sq_pos h; grind
    have hy0 : u.y = 0 := by
      by_cases h : u.y = 0
      · exact h
      · have := pv_sq_pos h; grind
    have hz0 : u.z = 0 := by
      by_cases h : u.z = 0
      · exact h
      · have := pv_sq_pos h; grind
    cases u; simp_all [vec3Zero]
  · have := vec3NormSq_nonneg u
    unfold vec3NormSq at this
    grind

/-- Squared field strength of two su(2) modes A, B: |A|² + |B|² + |A × B|²
    (linear part plus the non-Abelian commutator self-interaction). -/
def su2FieldStrengthSq (A B : Vec3Q) : Rat :=
  vec3NormSq A + vec3NormSq B + vec3NormSq (vec3Cross A B)

/-- **Water-droplet cohesion**: whenever A, B ∈ su(2) are not collinear (A × B ≠ 0),
    the non-Abelian interaction energy |A × B|² is strictly positive, so the total
    field-strength norm strictly exceeds the naive additive pebble sum |A|² + |B|². -/
theorem su2_water_droplet_cohesion_pos {A B : Vec3Q} (h : vec3Cross A B ≠ vec3Zero) :
    0 < vec3NormSq (vec3Cross A B) ∧
    vec3NormSq A + vec3NormSq B < su2FieldStrengthSq A B := by
  have hp := vec3NormSq_pos_of_ne_zero h
  unfold su2FieldStrengthSq
  exact ⟨hp, by grind⟩

/-- **Pebble superposition of u(1)**: the abelian bracket is zero, so two u(1) modes
    have zero cohesion and the field strength is exactly additive. -/
theorem u1_pebble_field_strength_additive (A B : Rat) :
    A * A + B * B + (0 : Rat) * 0 = A * A + B * B := by grind

/-- Collinear su(2) modes have zero cross product (they behave like pebbles only
    along one color axis). -/
theorem vec3Cross_scale_self (s : Rat) (A : Vec3Q) :
    vec3Cross A (vec3Scale s A) = vec3Zero := by
  cases A; unfold vec3Cross vec3Scale vec3Zero
  simp only [Vec3Q.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Concrete water-droplet witness: i-colored and j-colored unit modes have
    |i × j|² = |k|² = 1 > 0. -/
theorem su2_water_droplet_witness :
    vec3Cross ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩ ∧
    vec3NormSq (vec3Cross (⟨1, 0, 0⟩ : Vec3Q) ⟨0, 1, 0⟩) = 1 := by
  constructor
  · unfold vec3Cross; simp only [Vec3Q.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · unfold vec3NormSq vec3Cross; simp only; grind



/-! ### Part 3 — Destruction of the continuous 1-form symmetry and vanishing of
    linear gauge-invariant gluon modes -/

/-- cayleyI t = cayleyI (-t) forces t = 0. -/
theorem cayleyI_eq_neg_iff (t : Rat) : cayleyI t = cayleyI (-t) ↔ t = 0 := by
  constructor
  · intro h
    have hb : (cayleyI t).val.b = (cayleyI (-t)).val.b := by rw [h]
    simp only [cayleyI, cayley3D, vec3NormSq] at hb
    have hs := pv_sq_nonneg t
    have hD : 1 + (t * t + 0 * 0 + 0 * 0) ≠ 0 := by grind
    have hDn : 1 + (-t * -t + 0 * 0 + 0 * 0) = 1 + (t * t + 0 * 0 + 0 * 0) := by grind
    rw [hDn] at hb
    rw [Rat.div_def, Rat.div_def] at hb
    have hinv : (1 + (t * t + 0 * 0 + 0 * 0))⁻¹ ≠ 0 := by
      intro h0
      have := Rat.mul_inv_cancel _ hD
      rw [h0, Rat.mul_zero] at this
      exact absurd this (by decide)
    have h4 : 4 * t * (1 + (t * t + 0 * 0 + 0 * 0))⁻¹ = 0 := by grind
    rcases Rat.mul_eq_zero.mp h4 with h' | h'
    · grind
    · exact absurd h' hinv
  · intro h; rw [h]; simp only [Rat.neg_zero]

/-- j = cayleyJ 1 is exactly the quaternion unit j. -/
theorem cayleyJ_one_eq_su2J : cayleyJ 1 = su2J := by
  apply Subtype.ext
  simp [cayleyJ, cayley3D, vec3NormSq, su2J]
  grind

/-- **SU(2) breaks the continuous U(1) 1-form (electric center) symmetry**:
    for every non-trivial U(1) rotation u = cayleyI t with t ≠ 0, conjugation by the
    transverse element j reverses it, j · u · j⁻¹ = u⁻¹ ≠ u. The continuous photon
    symmetry of U(1) is reduced to the discrete center Z₂ = {+1, -1}. -/
theorem su2_breaks_u1_one_form_symmetry {t : Rat} (ht : t ≠ 0) :
    su2Conj su2J (cayleyI t) = su2Inv (cayleyI t) ∧
    su2Conj su2J (cayleyI t) ≠ cayleyI t := by
  have hrev : su2Conj su2J (cayleyI t) = cayleyI (-t) := by
    rw [← cayleyJ_one_eq_su2J]
    exact su2_j_conjugates_i_to_inv t
  constructor
  · rw [hrev, su2Inv_cayleyI]
  · rw [hrev]
    intro h
    exact ht ((cayleyI_eq_neg_iff t).1 h.symm)

/-- **U(1) preserves its continuous center**: conjugation inside U(1) is trivial, so
    every U(1) rotation is fixed (the 1-form symmetry survives in abelian U(1)). -/
theorem u1_preserves_one_form_symmetry {V T : SU2Q} (hV : IsU1 V) (hT : IsU1 T) :
    su2Conj V T = T :=
  u1_conj_trivial hV hT

/-- Exact inverses of the frame elements. -/
theorem su2Inv_su2I : su2Inv su2I = su2Neg su2I := by
  apply Subtype.ext; simp [su2Inv, su2Neg, su2I, qConj, qNeg]
theorem su2Inv_su2J : su2Inv su2J = su2Neg su2J := by
  apply Subtype.ext; simp [su2Inv, su2Neg, su2J, qConj, qNeg]
theorem su2Inv_su2K : su2Inv su2K = su2Neg su2K := by
  apply Subtype.ext; simp [su2Inv, su2Neg, su2K, qConj, qNeg]

/-- Quaternion addition (componentwise). -/
def qAdd (p q : Quat) : Quat := ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩

/-- The zero quaternion. -/
def qZero : Quat := ⟨0, 0, 0, 0⟩

/-- Sum of the four frame conjugates: X + iXi⁻¹ + jXj⁻¹ + kXk⁻¹. -/
def frameAverageSum (X : Quat) : Quat :=
  qAdd (qAdd X (quatConjBy su2I X)) (qAdd (quatConjBy su2J X) (quatConjBy su2K X))

/-- **Exact quaternion frame averaging kills all linear adjoint modes**:
    X + i·X·i⁻¹ + j·X·j⁻¹ + k·X·k⁻¹ = (4a, 0, 0, 0) for every quaternion X. -/
theorem su2_frame_average_eq (X : Quat) :
    frameAverageSum X = ⟨4 * X.a, 0, 0, 0⟩ := by
  cases X
  unfold frameAverageSum quatConjBy qAdd su2I su2J su2K qMul qConj
  simp only [Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Linear gluon modes vanish under gauge averaging**: every traceless (su(2)
    Lie-algebra / linear adjoint gluon) mode X with Re X = 0 has identically zero
    gauge-invariant projection over the frame {1, i, j, k}. -/
theorem su2_linear_adjoint_mode_vanishes_under_gauge_avg {X : Quat} (hX : X.a = 0) :
    frameAverageSum X = qZero := by
  rw [su2_frame_average_eq]
  unfold qZero
  simp only [Quat.mk.injEq]
  refine ⟨?_, trivial, trivial, trivial⟩
  rw [hX]; grind

/-- The three linear color directions i, j, k of su(2) are killed exactly. -/
theorem su2_linear_color_modes_vanish :
    frameAverageSum ⟨0, 1, 0, 0⟩ = qZero ∧
    frameAverageSum ⟨0, 0, 1, 0⟩ = qZero ∧
    frameAverageSum ⟨0, 0, 0, 1⟩ = qZero :=
  ⟨su2_linear_adjoint_mode_vanishes_under_gauge_avg rfl,
   su2_linear_adjoint_mode_vanishes_under_gauge_avg rfl,
   su2_linear_adjoint_mode_vanishes_under_gauge_avg rfl⟩

/-- Conjugation by a U(1) element acts trivially on
    its own linear photon mode, which lies along the i-axis). -/
theorem u1_conj_fixes_u1_mode {V : SU2Q} (hV : IsU1 V) (X : Quat)
    (hX : X.c = 0 ∧ X.d = 0) : quatConjBy V X = X := by
  obtain ⟨hVc, hVd⟩ := hV
  obtain ⟨hXc, hXd⟩ := hX
  have hn := V.property
  unfold qNormSq at hn
  cases X
  simp only at hXc hXd
  subst hXc; subst hXd
  unfold quatConjBy qMul qConj
  simp only [hVc, hVd, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **U(1) linear modes survive gauge averaging intact**: for every U(1) mode X
    (c = d = 0) and every V ∈ U(1), V·X·V⁻¹ = X, hence the U(1) frame average of X
    is 4X, and X is unchanged (the photon is gauge invariant as a linear field). -/
theorem u1_linear_mode_survives_gauge_avg {X : Quat} (hX : X.c = 0 ∧ X.d = 0)
    {V : SU2Q} (hV : IsU1 V) : quatConjBy V X = X :=
  u1_conj_fixes_u1_mode hV X hX

/-- Contrast witness: the linear photon mode X = i is fixed by every U(1) conjugation,
    while the same mode, viewed as an SU(2) adjoint mode, averages to zero. -/
theorem photon_vs_gluon_linear_mode_contrast :
    (∀ V : SU2Q, IsU1 V → quatConjBy V ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩) ∧
    frameAverageSum ⟨0, 1, 0, 0⟩ = qZero :=
  ⟨fun _ hV => u1_linear_mode_survives_gauge_avg ⟨rfl, rfl⟩ hV,
   su2_linear_adjoint_mode_vanishes_under_gauge_avg rfl⟩


/-! ### Part 4 — Honest master synthesis -/

/-- The U(1) side of the contrast, packaged. -/
theorem u1_photon_side_summary :
    -- free photons literally realize the massless near-vacuum sequence (Δ = 0 side)
    u1PhotonProfile.HasNearVacuumSequence ∧
    ¬ u1PhotonProfile.HasUniformCeiling ∧
    -- continuous center: Z(U(1)) = U(1)
    (∀ u v : U1Q, u.val ⋆ v.val = v.val ⋆ u.val) ∧
    -- infinitesimal center twists cost ≤ 2 t²
    (∀ t : Rat, wilsonAction (cayleyI t) ≤ 2 * (t * t)) ∧
    -- pebble additivity: zero commutator cohesion
    (∀ A B : SU2Q, IsU1 A → IsU1 B →
      groupComm A B = su2One ∧ wilsonAction (groupComm A B) = 0) ∧
    -- linear photon modes survive U(1) gauge conjugation intact
    (∀ X : Quat, X.c = 0 ∧ X.d = 0 → ∀ V : SU2Q, IsU1 V → quatConjBy V X = X) :=
  ⟨u1_photon_has_near_vacuum_sequence,
   u1_photon_has_no_uniform_ceiling,
   u1_all_central,
   wilsonAction_cayleyI_le,
   fun _ _ hA hB => u1_pebble_zero_cohesion hA hB,
   fun _ hX _ hV => u1_linear_mode_survives_gauge_avg hX hV⟩

/-- The SU(2) side of the contrast, packaged. -/
theorem su2_water_droplet_side_summary :
    -- discrete center Z(SU(2)) = {+1, -1}
    (∀ g : SU2Q, (∀ h : SU2Q, g ⋆ h = h ⋆ g) ↔ g = su2One ∨ g = su2NegOne) ∧
    -- strictly positive commutator cohesion for every non-central element
    (∀ g : SU2Q, g ≠ su2One → g ≠ su2NegOne →
      ∃ h : SU2Q, (h = su2I ∨ h = su2J) ∧ g ⋆ h ≠ h ⋆ g ∧
        0 < wilsonAction (groupComm g h)) ∧
    -- strictly positive su(2) cross-product cohesion for non-collinear modes
    (∀ A B : Vec3Q, vec3Cross A B ≠ vec3Zero →
      0 < vec3NormSq (vec3Cross A B) ∧
      vec3NormSq A + vec3NormSq B < su2FieldStrengthSq A B) ∧
    -- broken continuous 1-form symmetry
    (∀ t : Rat, t ≠ 0 → su2Conj su2J (cayleyI t) = su2Inv (cayleyI t) ∧
      su2Conj su2J (cayleyI t) ≠ cayleyI t) ∧
    -- linear adjoint gluon modes vanish under gauge averaging
    (∀ X : Quat, X.a = 0 → frameAverageSum X = qZero) :=
  ⟨su2_center_iff_pm_one,
   fun g h1 hm1 => su2_noncentral_strict_commutator_cost g h1 hm1,
   fun _ _ h => su2_water_droplet_cohesion_pos h,
   fun _ ht => su2_breaks_u1_one_form_symmetry ht,
   fun _ hX => su2_linear_adjoint_mode_vanishes_under_gauge_avg hX⟩

/-- **Master synthesis: photon (pebbles) vs SU(2) (water droplets).**
    Simultaneously records the U(1) side (near-vacuum sequence realized, no uniform
    ceiling, continuous center, cheap infinitesimal twists, zero pebble cohesion,
    surviving linear modes) and the SU(2) side (discrete center, strictly positive
    commutator cohesion off the center, strictly positive cross-product cohesion for
    non-collinear modes, broken continuous 1-form symmetry, vanishing linear adjoint
    gauge average).

    This does NOT prove the mass gap of 4D pure SU(2): see
    NonlinearSingletObstructionFrontier. -/
theorem u1_vs_su2_photon_obstruction_summary :
    (u1PhotonProfile.HasNearVacuumSequence ∧
     ¬ u1PhotonProfile.HasUniformCeiling ∧
     (∀ u v : U1Q, u.val ⋆ v.val = v.val ⋆ u.val) ∧
     (∀ t : Rat, wilsonAction (cayleyI t) ≤ 2 * (t * t)) ∧
     (∀ A B : SU2Q, IsU1 A → IsU1 B →
       groupComm A B = su2One ∧ wilsonAction (groupComm A B) = 0) ∧
     (∀ X : Quat, X.c = 0 ∧ X.d = 0 → ∀ V : SU2Q, IsU1 V → quatConjBy V X = X)) ∧
    ((∀ g : SU2Q, (∀ h : SU2Q, g ⋆ h = h ⋆ g) ↔ g = su2One ∨ g = su2NegOne) ∧
     (∀ g : SU2Q, g ≠ su2One → g ≠ su2NegOne →
       ∃ h : SU2Q, (h = su2I ∨ h = su2J) ∧ g ⋆ h ≠ h ⋆ g ∧
         0 < wilsonAction (groupComm g h)) ∧
     (∀ A B : Vec3Q, vec3Cross A B ≠ vec3Zero →
       0 < vec3NormSq (vec3Cross A B) ∧
       vec3NormSq A + vec3NormSq B < su2FieldStrengthSq A B) ∧
     (∀ t : Rat, t ≠ 0 → su2Conj su2J (cayleyI t) = su2Inv (cayleyI t) ∧
       su2Conj su2J (cayleyI t) ≠ cayleyI t) ∧
     (∀ X : Quat, X.a = 0 → frameAverageSum X = qZero)) :=
  ⟨u1_photon_side_summary, su2_water_droplet_side_summary⟩

/-- **Honest remaining frontier.**

    The theorems above exclude, in SU(2), exactly the mechanisms by which the U(1)
    photon produces a near-vacuum sequence R(ψ_k) → 1:
    • linear adjoint (gluon) modes are killed by gauge averaging
      (su2_linear_adjoint_mode_vanishes_under_gauge_avg);
    • the continuous center / 1-form Goldstone symmetry is broken to Z₂
      (su2_center_iff_pm_one, su2_breaks_u1_one_form_symmetry);
    • non-collinear modes carry strictly positive non-Abelian cohesion
      (su2_noncentral_strict_commutator_cost, su2_water_droplet_cohesion_pos).

    What these LINEAR / center arguments cannot exclude is a NONLINEAR color-singlet
    COMPOSITE massless excitation of 4D pure SU(2) (e.g. a massless scalar glueball,
    or an emergent infrared conformal / critical phase). Ruling that out is a genuine
    non-perturbative statement about the 4D SU(2) Wilson measure and is recorded here
    as an explicit HYPOTHESIS, not proved and not assumed as an axiom.

    su2ExcitedProfile is the excited-sector Rayleigh profile of the 4D SU(2)
    transfer matrix in the continuum-limit sequence; no_nonlinear_singlet_near_vacuum
    states that it has no near-vacuum sequence. -/
structure NonlinearSingletObstructionFrontier where
  su2ExcitedProfile : TimeInertia.RayleighProfile
  no_nonlinear_singlet_near_vacuum : ¬ su2ExcitedProfile.HasNearVacuumSequence

/-- The remaining frontier yields a uniform spectral ceiling λ_max < 1 for the SU(2)
    excited sector (the Δ > 0 side of the TimeInertia dichotomy). -/
theorem nonlinear_singlet_frontier_gives_uniform_ceiling
    (F : NonlinearSingletObstructionFrontier) : F.su2ExcitedProfile.HasUniformCeiling := by
  apply Classical.byContradiction
  intro h
  exact F.no_nonlinear_singlet_near_vacuum
    ((TimeInertia.no_uniform_ceiling_iff_near_vacuum F.su2ExcitedProfile).1 h)

/-- Conversely, a uniform ceiling excludes the near-vacuum sequence, so the frontier
    hypothesis is exactly equivalent to the existence of a uniform ceiling. -/
theorem nonlinear_singlet_frontier_iff_uniform_ceiling (P : TimeInertia.RayleighProfile) :
    ¬ P.HasNearVacuumSequence ↔ P.HasUniformCeiling := by
  have h := TimeInertia.no_uniform_ceiling_iff_near_vacuum P
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hc
    exact hn (h.1 hc)
  · intro hc hn
    exact (h.2 hn) hc

/-- Honest contrast at the level of profiles: the photon profile DOES have a
    near-vacuum sequence, so it can never satisfy the frontier hypothesis. -/
theorem u1_photon_profile_not_gapped :
    ¬ (∃ F : NonlinearSingletObstructionFrontier, F.su2ExcitedProfile = u1PhotonProfile) := by
  rintro ⟨F, hF⟩
  exact F.no_nonlinear_singlet_near_vacuum (hF ▸ u1_photon_has_near_vacuum_sequence)

end PhotonVsSU2
end YMNative
