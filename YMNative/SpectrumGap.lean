/-
  YMNative/SpectrumGap.lean
  Native formalization of Jaffe–Witten §4 (Positive Energy, Mass Gap, Finite Mass)
  and Footnote 2 (Weak-Existence / Compactness Limits Do Not Preserve Mass Gap).
-/

namespace YMNative

/-- Energy spectrum of a Hamiltonian operator H, modeled as a subset of Rat. -/
abbrev Spectrum := Rat → Prop

/-- Positive energy axiom (Jaffe–Witten §3 & §4):
    the vacuum is an eigenstate with H Ω = 0, and spec(H) ⊆ [0, ∞). -/
def PositiveEnergy (Spec : Spectrum) : Prop :=
  Spec 0 ∧ ∀ E : Rat, Spec E → 0 ≤ E

/-- Exact Jaffe–Witten §4 mass gap definition:
    H has no spectrum in the open interval (0, Δ) for some Δ > 0. -/
def HasMassGap (Spec : Spectrum) (Δ : Rat) : Prop :=
  0 < Δ ∧ ∀ E : Rat, Spec E → ¬(0 < E ∧ E < Δ)

/-- Exact equivalence between the Jaffe–Witten interval condition and
    spec(H) ⊆ {0} ∪ [Δ, ∞) under the positive energy axiom. -/
theorem hasMassGap_iff_subset {Spec : Spectrum} (hpos : PositiveEnergy Spec) (Δ : Rat) :
    HasMassGap Spec Δ ↔ 0 < Δ ∧ ∀ E : Rat, Spec E → E = 0 ∨ Δ ≤ E := by
  constructor
  · rintro ⟨hΔ, hgap⟩
    refine ⟨hΔ, ?_⟩
    intro E hE
    have h0 : 0 ≤ E := hpos.2 E hE
    have hnot := hgap E hE
    grind
  · rintro ⟨hΔ, hsub⟩
    refine ⟨hΔ, ?_⟩
    intro E hE
    have hcases := hsub E hE
    grind

/-- Monotonicity: if Δ is a mass gap and 0 < Δ' ≤ Δ, then Δ' is also a mass gap. -/
theorem hasMassGap_mono {Spec : Spectrum} {Δ Δ' : Rat}
    (hgap : HasMassGap Spec Δ) (hpos : 0 < Δ') (hle : Δ' ≤ Δ) :
    HasMassGap Spec Δ' := by
  refine ⟨hpos, ?_⟩
  intro E hE ⟨hEpos, hElt⟩
  exact hgap.2 E hE ⟨hEpos, by grind⟩

/-- Every positive eigenvalue in Spec bounds every admissible mass gap Δ from above. -/
theorem hasMassGap_le_pos_eigenvalue {Spec : Spectrum} {Δ E : Rat}
    (hgap : HasMassGap Spec Δ) (hE : Spec E) (hEpos : 0 < E) :
    Δ ≤ E := by
  have hnot := hgap.2 E hE
  grind

/-- Finite mass condition m = sup Δ < ∞ (Jaffe–Witten §4):
    there exists at least one strictly positive energy in the spectrum. -/
def MassGapFinite (Spec : Spectrum) : Prop :=
  ∃ E : Rat, Spec E ∧ 0 < E

/-- Under positive energy, MassGapFinite is equivalent to the set of admissible
    mass gaps being bounded above (i.e., m = sup Δ < ∞). -/
theorem massGapFinite_iff_bounded_gaps {Spec : Spectrum} (hpos : PositiveEnergy Spec) :
    MassGapFinite Spec ↔ ∃ M : Rat, ∀ Δ : Rat, HasMassGap Spec Δ → Δ ≤ M := by
  constructor
  · rintro ⟨E, hE, hEpos⟩
    exact ⟨E, fun Δ hgap => hasMassGap_le_pos_eigenvalue hgap hE hEpos⟩
  · rintro ⟨M, hbound⟩
    apply Classical.byContradiction
    intro hnone
    have hnoPos : ∀ E : Rat, Spec E → E = 0 := by
      intro E hE
      have h0 : 0 ≤ E := hpos.2 E hE
      by_cases hgt : 0 < E
      · exact False.elim (hnone ⟨E, hE, hgt⟩)
      · grind
    let Δbig : Rat := if 0 < M then M + 1 else 1
    have hΔbig_pos : 0 < Δbig := by
      dsimp [Δbig]
      split <;> grind
    have hΔbig_gt : M < Δbig := by
      dsimp [Δbig]
      split <;> grind
    have hgap : HasMassGap Spec Δbig := by
      refine ⟨hΔbig_pos, ?_⟩
      intro E hE ⟨hEpos, _⟩
      have hEq := hnoPos E hE
      grind
    have hle := hbound Δbig hgap
    grind

/-- Trivial 1-dimensional Hilbert space spectrum: only the vacuum state H Ω = 0. -/
def trivialVacuumSpectrum : Spectrum := fun E => E = 0

theorem trivialVacuumSpectrum_positiveEnergy : PositiveEnergy trivialVacuumSpectrum := by
  refine ⟨rfl, ?_⟩
  intro E hE
  subst hE
  grind

/-- The trivial 1D vacuum theory admits arbitrarily large mass gaps Δ > 0. -/
theorem trivialVacuumSpectrum_unbounded_gap :
    ∀ Δ : Rat, 0 < Δ → HasMassGap trivialVacuumSpectrum Δ := by
  intro Δ hΔ
  refine ⟨hΔ, ?_⟩
  intro E hE ⟨hEpos, _⟩
  rw [trivialVacuumSpectrum] at hE
  grind

/-- Therefore the trivial 1D vacuum theory fails Jaffe–Witten's requirement m < ∞. -/
theorem trivialVacuumSpectrum_not_massGapFinite :
    ¬ MassGapFinite trivialVacuumSpectrum := by
  rintro ⟨E, hE, hEpos⟩
  rw [trivialVacuumSpectrum] at hE
  grind

/-!
  ### Jaffe–Witten Footnote 2 (p. 12): Weak Existence Does Not Preserve Mass Gap

  We construct an explicit sequence of finite, positive-energy, finite-mass
  approximating spectra `approxSpec n`, each having a strictly positive mass gap
  `Δ_n = 1 / (n + 1)`, whose pointwise / Kuratowski limit spectrum `WeakLimitSpec approxSpec`
  contains arbitrarily small positive energies and therefore has NO mass gap.
-/

/-- Helper: positive reciprocal `1 / (k + 1)` in `Rat`. -/
def invSucc (k : Nat) : Rat := 1 / ((k : Rat) + 1)

theorem invSucc_pos (k : Nat) : 0 < invSucc k := by
  unfold invSucc
  rw [Rat.div_def, Rat.one_mul, Rat.inv_pos]
  have hk : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
  grind

theorem invSucc_antitone {k n : Nat} (h : k ≤ n) : invSucc n ≤ invSucc k := by
  unfold invSucc
  have hk : (0 : Rat) < ((k : Rat) + 1) := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    grind
  have hn : (0 : Rat) < ((n : Rat) + 1) := by
    have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
    grind
  have hle : ((k : Rat) + 1) ≤ ((n : Rat) + 1) := by
    have : (k : Rat) ≤ (n : Rat) := by exact_mod_cast h
    grind
  have hne_n : ((n : Rat) + 1) ≠ 0 := by grind
  have hne_k : ((k : Rat) + 1) ≠ 0 := by grind
  have hL : (1 / ((n : Rat) + 1)) * (((n : Rat) + 1) * ((k : Rat) + 1)) = ((k : Rat) + 1) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hne_n, Rat.one_mul]
  have hR : (1 / ((k : Rat) + 1)) * (((n : Rat) + 1) * ((k : Rat) + 1)) = ((n : Rat) + 1) := by
    rw [Rat.mul_comm ((n : Rat) + 1), ← Rat.mul_assoc, Rat.div_mul_cancel hne_k, Rat.one_mul]
  have hprod_pos : (0 : Rat) < ((n : Rat) + 1) * ((k : Rat) + 1) := Rat.mul_pos hn hk
  apply Classical.byContradiction
  intro hgt
  have hstrict : (1 / ((k : Rat) + 1)) < (1 / ((n : Rat) + 1)) := by grind
  have hmul_gt := Rat.mul_lt_mul_of_pos_right hstrict hprod_pos
  rw [hR, hL] at hmul_gt
  grind

/-- Helper: every rational number equals `num / den`. -/
theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have hden_ne : (q.den : Rat) ≠ 0 := by
    have h0 : q.den ≠ 0 := q.den_nz
    intro h
    have : (q.den : Int) = 0 := by exact_mod_cast h
    omega
  rw [← Rat.mkRat_eq_div]
  exact (Rat.mkRat_self q).symm

/-- Archimedean property for `invSucc`: for any ε > 0 in Rat, there exists k such that
    `0 < invSucc k < ε`. -/
theorem exists_invSucc_lt {ε : Rat} (hε : 0 < ε) : ∃ k : Nat, invSucc k < ε := by
  refine ⟨ε.den, ?_⟩
  unfold invSucc
  have hden_pos_nat : 0 < ε.den := Nat.pos_of_ne_zero ε.den_nz
  have hden_pos : (0 : Rat) < (ε.den : Rat) := by exact_mod_cast hden_pos_nat
  have hden1_pos : (0 : Rat) < ((ε.den : Rat) + 1) := by grind
  have hε_eq : ε = (ε.num : Rat) / (ε.den : Rat) := rat_eq_num_div_den ε
  have hne_d : (ε.den : Rat) ≠ 0 := by grind
  have hne_d1 : ((ε.den : Rat) + 1) ≠ 0 := by grind
  have hmul_eq : ε * (ε.den : Rat) = (ε.num : Rat) := by
    calc ε * (ε.den : Rat) = ((ε.num : Rat) / (ε.den : Rat)) * (ε.den : Rat) := by
          exact congrArg (· * (ε.den : Rat)) hε_eq
      _ = (ε.num : Rat) := Rat.div_mul_cancel hne_d
  have hnum_pos_rat : (0 : Rat) < (ε.num : Rat) := by
    have hmul : 0 < ε * (ε.den : Rat) := Rat.mul_pos hε hden_pos
    rwa [hmul_eq] at hmul
  have hnum_pos : (0 : Int) < ε.num := by exact_mod_cast hnum_pos_rat
  have hnum_ge1 : (1 : Int) ≤ ε.num := by omega
  have hnum_ge1_rat : (1 : Rat) ≤ (ε.num : Rat) := by exact_mod_cast hnum_ge1
  have h1 : (ε.den : Rat) < ((ε.den : Rat) + 1) * (ε.num : Rat) := by
    have hprod : ((ε.den : Rat) + 1) * 1 ≤ ((ε.den : Rat) + 1) * (ε.num : Rat) :=
      Rat.mul_le_mul_of_nonneg_left hnum_ge1_rat (by grind)
    grind
  have hprod_pos : (0 : Rat) < ((ε.den : Rat) + 1) * (ε.den : Rat) := Rat.mul_pos hden1_pos hden_pos
  apply Classical.byContradiction
  intro hge
  have hle : ε ≤ 1 / ((ε.den : Rat) + 1) := by grind
  have hmul : ε * (((ε.den : Rat) + 1) * (ε.den : Rat)) ≤
              (1 / ((ε.den : Rat) + 1)) * (((ε.den : Rat) + 1) * (ε.den : Rat)) :=
    Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hprod_pos)
  have hL : ε * (((ε.den : Rat) + 1) * (ε.den : Rat)) = ((ε.den : Rat) + 1) * (ε.num : Rat) := by
    calc ε * (((ε.den : Rat) + 1) * (ε.den : Rat))
        = (ε * (ε.den : Rat)) * ((ε.den : Rat) + 1) := by grind
      _ = (ε.num : Rat) * ((ε.den : Rat) + 1) := by rw [hmul_eq]
      _ = ((ε.den : Rat) + 1) * (ε.num : Rat) := Rat.mul_comm _ _
  have hR : (1 / ((ε.den : Rat) + 1)) * (((ε.den : Rat) + 1) * (ε.den : Rat)) = (ε.den : Rat) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hne_d1, Rat.one_mul]
  rw [hL, hR] at hmul
  grind

/-- The n-th approximating spectrum: vacuum 0 together with finite-volume modes
    `1 / (k + 1)` for `k ≤ n`. -/
def approxSpec (n : Nat) : Spectrum :=
  fun E => E = 0 ∨ ∃ k : Nat, k ≤ n ∧ E = invSucc k

/-- Pointwise / Kuratowski accumulation limit of a sequence of spectra:
    E lies in the limit spectrum iff for every tolerance ε > 0, eventually every
    approximating spectrum contains an eigenvalue within ε of E. -/
def WeakLimitSpec (S : Nat → Spectrum) : Spectrum :=
  fun E => ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ E' : Rat, S n E' ∧ Rat.abs (E' - E) < ε

/-- Every approximating spectrum satisfies PositiveEnergy. -/
theorem approxSpec_positiveEnergy (n : Nat) : PositiveEnergy (approxSpec n) := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro E (rfl | ⟨k, _, rfl⟩)
  · grind
  · exact Rat.le_of_lt (invSucc_pos k)

/-- Every approximating spectrum has a strictly positive mass gap Δ_n = 1 / (n + 1). -/
theorem approxSpec_hasMassGap (n : Nat) : HasMassGap (approxSpec n) (invSucc n) := by
  refine ⟨invSucc_pos n, ?_⟩
  rintro E (rfl | ⟨k, hkn, rfl⟩) ⟨hEpos, hElt⟩
  · grind
  · have hle := invSucc_antitone hkn
    grind

/-- Every approximating spectrum has finite mass m_n < ∞ (since 1 = invSucc 0 ∈ approxSpec n). -/
theorem approxSpec_massGapFinite (n : Nat) : MassGapFinite (approxSpec n) :=
  ⟨invSucc 0, Or.inr ⟨0, Nat.zero_le n, rfl⟩, invSucc_pos 0⟩

/-- Every mode `invSucc k` belongs to `WeakLimitSpec approxSpec`. -/
theorem invSucc_mem_weakLimitSpec (k : Nat) : WeakLimitSpec approxSpec (invSucc k) := by
  intro ε hε
  refine ⟨k, fun n hkn => ⟨invSucc k, Or.inr ⟨k, hkn, rfl⟩, ?_⟩⟩
  have hsub : invSucc k - invSucc k = 0 := by grind
  rw [hsub]
  simpa [Rat.abs] using hε

/-- The vacuum 0 belongs to `WeakLimitSpec approxSpec`. -/
theorem zero_mem_weakLimitSpec : WeakLimitSpec approxSpec 0 := by
  intro ε hε
  refine ⟨0, fun n _ => ⟨0, Or.inl rfl, ?_⟩⟩
  have hsub : (0 : Rat) - 0 = 0 := by grind
  rw [hsub]
  simpa [Rat.abs] using hε

/-- The weak limit spectrum still satisfies PositiveEnergy and MassGapFinite. -/
theorem weakLimitSpec_positiveEnergy : PositiveEnergy (WeakLimitSpec approxSpec) := by
  refine ⟨zero_mem_weakLimitSpec, ?_⟩
  intro E hE
  apply Classical.byContradiction
  intro hlt
  have hneg : 0 < -E := by grind
  rcases hE (-E) hneg with ⟨N, hN⟩
  rcases hN N (Nat.le_refl N) with ⟨E', hE'mem, hdist⟩
  have hE'nonneg : 0 ≤ E' := (approxSpec_positiveEnergy N).2 E' hE'mem
  have hdiff_nonneg : 0 ≤ E' - E := by grind
  have habs : Rat.abs (E' - E) = E' - E := by
    unfold Rat.abs
    split <;> grind
  rw [habs] at hdist
  grind

theorem weakLimitSpec_massGapFinite : MassGapFinite (WeakLimitSpec approxSpec) :=
  ⟨invSucc 0, invSucc_mem_weakLimitSpec 0, invSucc_pos 0⟩

/-- Weak-limit accumulation of arbitrarily small positive energies:
    for every ε > 0, `WeakLimitSpec approxSpec` contains an energy in (0, ε). -/
theorem weakLimitSpec_has_arbitrarily_small_energies :
    ∀ ε : Rat, 0 < ε → ∃ E : Rat, WeakLimitSpec approxSpec E ∧ 0 < E ∧ E < ε := by
  intro ε hε
  rcases exists_invSucc_lt hε with ⟨k, hk⟩
  exact ⟨invSucc k, invSucc_mem_weakLimitSpec k, invSucc_pos k, hk⟩

/-- Main Footnote 2 theorem (Jaffe–Witten p. 12):
    a sequence of genuinely gapped positive-energy spectra can have a weak limit
    spectrum with NO positive mass gap. -/
theorem weak_existence_does_not_preserve_mass_gap :
    (∀ n : Nat, PositiveEnergy (approxSpec n) ∧ HasMassGap (approxSpec n) (invSucc n) ∧ MassGapFinite (approxSpec n)) ∧
    ¬ ∃ Δ : Rat, HasMassGap (WeakLimitSpec approxSpec) Δ := by
  refine ⟨fun n => ⟨approxSpec_positiveEnergy n, approxSpec_hasMassGap n, approxSpec_massGapFinite n⟩, ?_⟩
  rintro ⟨Δ, hΔ⟩
  rcases weakLimitSpec_has_arbitrarily_small_energies Δ hΔ.1 with ⟨E, hEmem, hEpos, hElt⟩
  exact hΔ.2 E hEmem ⟨hEpos, hElt⟩

end YMNative
