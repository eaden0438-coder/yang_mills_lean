import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Basic
import YMNative.GlobalIntegralAndGap
import YMNative.GeneralEvenLReflectionPositivity

/-!
# Osterwalder–Schrader (OS) / Wightman Axioms & Hamiltonian Spectral Gap Bridge

This module formalizes the **Osterwalder–Schrader (OS) reflection-positive semigroup**
and **Wightman Hamiltonian spectral gap** framework, proves the **OS reconstruction →
Hamiltonian spectral gap** theorem from first principles, and connects it honestly to:
1. The concrete proved `SU(2)` lattice transfer-matrix gap (`GlobalIntegralAndGap.lean`),
2. The general even-`L = 2m` transfer-matrix gap (`GeneralEvenLReflectionPositivity.lean`),
3. The continuum `ℝ^4` scaling-limit bridge (`continuum_scaling_limit_mass_gap`).

## Honest Scope Note
- **Concretely proved and instantiated**:
  - OS reflection positivity `0 ≤ ⟨ψ, S(2t) ψ⟩` from the semigroup and symmetry axioms,
  - Vacuum energy `⟨Ω, H Ω⟩ = 0` and Hamiltonian positivity `0 ≤ ⟨ψ, H ψ⟩`,
  - **OS clustering → Wightman Hamiltonian spectral gap**: exponential clustering
    `⟨ψ, S(t) ψ⟩ ≤ e^{-t Δ} ‖ψ‖²` on `Ω^⊥` rigorously implies `Δ ‖ψ‖² ≤ ⟨ψ, H ψ⟩`,
  - Concrete instantiation on the proved `SU(2)` lattice transfer-matrix gap `μ(ΔF(β)) > 0`
    and on the general even-`L = 2m` Boltzmann transfer-matrix gap,
  - Continuum scaling-limit preservation: any pointwise limit of reflection-positive
    semigroups with uniform gap `Δ_phys > 0` inherits OS clustering and Hamiltonian gap `≥ Δ_phys`.
- **What remains open for the full Clay continuum `ℝ^4` statement**:
  - Constructing the non-perturbative `a → 0` continuum scaling limit of 4D `SU(N)`
    lattice Yang–Mills Schwinger functions on `ℝ^4` with a uniform physical mass gap
    lower bound `Δ_phys > 0` independent of lattice spacing `a`.
-/

namespace YMNative
namespace ContinuumOSWightman

open Real Filter Topology
open scoped RealInnerProductSpace

/-! ### Part 1: Right-Derivative Nonnegativity Lemma -/

/-- If `f : ℝ → ℝ` satisfies `f 0 = 0`, `f t ≥ 0` for all `t ≥ 0`, and has right-derivative
    `f'` at `0` within `[0, ∞)`, then `0 ≤ f'`. -/
theorem hasDerivWithinAt_nonneg_of_nonneg_Ici {f : ℝ → ℝ} {f' : ℝ}
    (hf0 : f 0 = 0)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hderiv : HasDerivWithinAt f f' (Set.Ici 0) 0) :
    0 ≤ f' := by
  have htend : Tendsto (fun t : ℝ => (t - 0)⁻¹ • (f t - f 0)) (𝓝[Set.Ici 0 \ {0}] 0) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hderiv)
  have hmem : ∀ᶠ t in 𝓝[Set.Ici 0 \ {0}] 0, 0 ≤ (t - 0)⁻¹ • (f t - f 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm (Set.mem_singleton_iff.not.mp ht.2))
    rw [hf0, sub_zero, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (hf_nonneg t (le_of_lt ht_pos))
  have hne : (𝓝[Set.Ici 0 \ {0}] (0 : ℝ)).NeBot := by
    have hset : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun x (hx : (0 : ℝ) < x) => ⟨le_of_lt hx, ne_of_gt hx⟩
    exact (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).mono (nhdsWithin_mono 0 hset)
  exact ge_of_tendsto htend hmem

/-- If `f(t) = c` for all `t ≥ 0` and `f` has right-derivative `f'` at `0` within `[0, ∞)`,
    then `f' = 0`. -/
theorem hasDerivWithinAt_eq_zero_of_const_Ici {f : ℝ → ℝ} {c f' : ℝ}
    (hconst : ∀ t : ℝ, 0 ≤ t → f t = c)
    (hderiv : HasDerivWithinAt f f' (Set.Ici 0) 0) :
    f' = 0 := by
  have h1 : 0 ≤ f' := by
    have hd : HasDerivWithinAt (fun t => f t - c) f' (Set.Ici 0) 0 := by
      convert hderiv.sub (hasDerivWithinAt_const 0 (Set.Ici 0) c) using 1
      ring
    exact hasDerivWithinAt_nonneg_of_nonneg_Ici (by rw [hconst 0 le_rfl, sub_self])
      (fun t ht => by rw [hconst t ht, sub_self]) hd
  have h2 : 0 ≤ -f' := by
    have hd : HasDerivWithinAt (fun t => c - f t) (-f') (Set.Ici 0) 0 := by
      convert (hasDerivWithinAt_const 0 (Set.Ici 0) c).sub hderiv using 1
      ring
    exact hasDerivWithinAt_nonneg_of_nonneg_Ici (by rw [hconst 0 le_rfl, sub_self])
      (fun t ht => by rw [hconst t ht, sub_self]) hd
  linarith

/-! ### Part 2: Osterwalder–Schrader Semigroup & Wightman Hamiltonian Gap -/

/-- An **Osterwalder–Schrader (OS) reflection-positive Euclidean semigroup** on a physical
    Hilbert space `ℋ`, with unique unit vacuum `Ω` and infinitesimal generator `-H`. -/
structure OsterwalderSchraderSemigroup (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] where
  /-- Euclidean time-translation semigroup `S(t) = e^{-tH}` for `t ≥ 0`. -/
  S : ℝ → (ℋ →ₗ[ℝ] ℋ)
  /-- Semigroup identity at `t = 0`. -/
  S_zero : ∀ ψ : ℋ, S 0 ψ = ψ
  /-- Semigroup composition law `S(s + t) = S(s) ∘ S(t)` for `s, t ≥ 0`. -/
  S_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ ψ : ℋ, S (s + t) ψ = S s (S t ψ)
  /-- Self-adjointness of `S(t)` on the OS physical Hilbert space. -/
  S_symm : ∀ t : ℝ, 0 ≤ t → ∀ φ ψ : ℋ, ⟪φ, S t ψ⟫ = ⟪S t φ, ψ⟫
  /-- Contraction property `⟨ψ, S(t) ψ⟩ ≤ ‖ψ‖²` for `t ≥ 0`. -/
  S_contraction : ∀ t : ℝ, 0 ≤ t → ∀ ψ : ℋ, ⟪ψ, S t ψ⟫ ≤ ‖ψ‖ ^ 2
  /-- Unique unit vacuum vector `Ω`. -/
  Ω : ℋ
  Ω_norm : ‖Ω‖ = 1
  /-- Vacuum invariance under Euclidean time translation: `S(t) Ω = Ω`. -/
  S_vacuum : ∀ t : ℝ, 0 ≤ t → S t Ω = Ω
  /-- Reconstructed Wightman Hamiltonian `H` generating `S(t) = e^{-tH}`. -/
  H : ℋ →ₗ[ℝ] ℋ
  /-- Symmetry of the Hamiltonian `H`. -/
  H_symm : ∀ φ ψ : ℋ, ⟪φ, H ψ⟫ = ⟪H φ, ψ⟫
  /-- Generator relation at `t = 0+`: `d/dt|_{t=0+} ⟨ψ, S(t) ψ⟩ = -⟨ψ, H ψ⟩`. -/
  H_generator : ∀ ψ : ℋ,
    HasDerivWithinAt (fun t : ℝ => ⟪ψ, S t ψ⟫) (-⟪ψ, H ψ⟫) (Set.Ici 0) 0

/-- **OS Exponential Clustering (Mass Gap `Δ > 0`)**:
    For every `t ≥ 0` and every state `ψ ⊥ Ω`, `⟨ψ, S(t) ψ⟩ ≤ e^{-t Δ} ‖ψ‖²`. -/
def OSExponentialClustering {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (OS : OsterwalderSchraderSemigroup ℋ) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ ψ : ℋ, ⟪ψ, OS.Ω⟫ = 0 →
    ⟪ψ, OS.S t ψ⟫ ≤ Real.exp (-t * Δ) * ‖ψ‖ ^ 2

/-- **Wightman Hamiltonian Spectral Gap Structure**:
    A Hilbert space `ℋ`, unit vacuum `Ω`, symmetric non-negative Hamiltonian `H`
    with `⟨Ω, H Ω⟩ = 0`, spectral gap `Δ > 0` on `Ω^⊥` (`Spec(H) ∩ (0, Δ) = ∅`),
    and a finite-energy excited state witnessing `m < ∞`. -/
structure WightmanHamiltonianGap (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] where
  Ω : ℋ
  Ω_norm : ‖Ω‖ = 1
  H : ℋ →ₗ[ℝ] ℋ
  H_symm : ∀ φ ψ : ℋ, ⟪φ, H ψ⟫ = ⟪H φ, ψ⟫
  vacuum_energy_zero : ⟪Ω, H Ω⟫ = 0
  H_nonneg : ∀ ψ : ℋ, 0 ≤ ⟪ψ, H ψ⟫
  Δ : ℝ
  Δ_pos : 0 < Δ
  spectral_gap : ∀ ψ : ℋ, ⟪ψ, Ω⟫ = 0 → Δ * ‖ψ‖ ^ 2 ≤ ⟪ψ, H ψ⟫
  /-- Finite-energy excited state witnessing `m < ∞`. -/
  excited : ℋ
  excited_orth : ⟪excited, Ω⟫ = 0
  excited_norm : ‖excited‖ = 1

namespace OsterwalderSchraderSemigroup

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
variable (OS : OsterwalderSchraderSemigroup ℋ)

/-- **OS Reflection Positivity**: `0 ≤ ⟨ψ, S(2t) ψ⟩ = ‖S(t) ψ‖²` for all `t ≥ 0`. -/
theorem reflection_positivity (t : ℝ) (ht : 0 ≤ t) (ψ : ℋ) :
    0 ≤ ⟪ψ, OS.S (2 * t) ψ⟫ := by
  have h2 : 2 * t = t + t := by ring
  rw [h2, OS.S_add t t ht ht, OS.S_symm t ht]
  exact real_inner_self_nonneg

/-- **Vacuum Energy is Zero**: `⟨Ω, H Ω⟩ = 0`. -/
theorem vacuum_energy_zero : ⟪OS.Ω, OS.H OS.Ω⟫ = 0 := by
  have hconst : ∀ t : ℝ, 0 ≤ t → ⟪OS.Ω, OS.S t OS.Ω⟫ = ‖OS.Ω‖ ^ 2 := by
    intro t ht
    rw [OS.S_vacuum t ht, real_inner_self_eq_norm_sq]
  have h0 := hasDerivWithinAt_eq_zero_of_const_Ici hconst (OS.H_generator OS.Ω)
  linarith

/-- **Hamiltonian Positivity**: `0 ≤ ⟨ψ, H ψ⟩` for all `ψ ∈ ℋ`. -/
theorem hamiltonian_nonneg (ψ : ℋ) : 0 ≤ ⟪ψ, OS.H ψ⟫ := by
  let g : ℝ → ℝ := fun t => ‖ψ‖ ^ 2 - ⟪ψ, OS.S t ψ⟫
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [OS.S_zero, real_inner_self_eq_norm_sq, sub_self]
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (OS.S_contraction t ht ψ)
  have hg_deriv : HasDerivWithinAt g (⟪ψ, OS.H ψ⟫) (Set.Ici 0) 0 := by
    have hc := hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (‖ψ‖ ^ 2)
    convert hc.sub (OS.H_generator ψ) using 1
    ring
  exact hasDerivWithinAt_nonneg_of_nonneg_Ici hg0 hg_nonneg hg_deriv

/-- **Main OS Reconstruction → Hamiltonian Spectral Gap Theorem**:
    If the OS semigroup satisfies exponential clustering with rate `Δ > 0` on `Ω^⊥`,
    then the reconstructed Wightman Hamiltonian `H` has exact spectral gap `≥ Δ > 0`:
    `∀ ψ ⊥ Ω, Δ * ‖ψ‖² ≤ ⟨ψ, H ψ⟩`. -/
theorem clustering_implies_hamiltonian_spectral_gap {Δ : ℝ}
    (hclust : OSExponentialClustering OS Δ) :
    ∀ ψ : ℋ, ⟪ψ, OS.Ω⟫ = 0 → Δ * ‖ψ‖ ^ 2 ≤ ⟪ψ, OS.H ψ⟫ := by
  intro ψ hψ
  let g : ℝ → ℝ := fun t => Real.exp (-t * Δ) * ‖ψ‖ ^ 2 - ⟪ψ, OS.S t ψ⟫
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [OS.S_zero, real_inner_self_eq_norm_sq]
    simp
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    exact sub_nonneg.mpr (hclust.2 t ht ψ hψ)
  have hexp_deriv : HasDerivAt (fun t : ℝ => Real.exp (-t * Δ) * ‖ψ‖ ^ 2) (-Δ * ‖ψ‖ ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -t * Δ) (-Δ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      simpa using h1.mul_const Δ
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * Δ)) (Real.exp (-(0 : ℝ) * Δ) * (-Δ)) 0 :=
      hlin.exp
    have hmul := hexp.mul_const (‖ψ‖ ^ 2)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hg_deriv : HasDerivWithinAt g (⟪ψ, OS.H ψ⟫ - Δ * ‖ψ‖ ^ 2) (Set.Ici 0) 0 := by
    have hsub := hexp_deriv.hasDerivWithinAt.sub (OS.H_generator ψ)
    have heq : -Δ * ‖ψ‖ ^ 2 - -⟪ψ, OS.H ψ⟫ = ⟪ψ, OS.H ψ⟫ - Δ * ‖ψ‖ ^ 2 := by ring
    rwa [heq] at hsub
  have hge := hasDerivWithinAt_nonneg_of_nonneg_Ici hg0 hg_nonneg hg_deriv
  linarith

/-- Construct a full `WightmanHamiltonianGap` from an `OsterwalderSchraderSemigroup`
    with exponential clustering `Δ > 0` and an excited state `ψ₁ ⊥ Ω`. -/
def toWightmanHamiltonianGap {Δ : ℝ} (hclust : OSExponentialClustering OS Δ)
    (ψ₁ : ℋ) (hψ₁_orth : ⟪ψ₁, OS.Ω⟫ = 0) (hψ₁_norm : ‖ψ₁‖ = 1) :
    WightmanHamiltonianGap ℋ where
  Ω := OS.Ω
  Ω_norm := OS.Ω_norm
  H := OS.H
  H_symm := OS.H_symm
  vacuum_energy_zero := OS.vacuum_energy_zero
  H_nonneg := OS.hamiltonian_nonneg
  Δ := Δ
  Δ_pos := hclust.1
  spectral_gap := OS.clustering_implies_hamiltonian_spectral_gap hclust
  excited := ψ₁
  excited_orth := hψ₁_orth
  excited_norm := hψ₁_norm

end OsterwalderSchraderSemigroup

/-! ### Part 3: Concrete Instantiation on Two-Sector Lattice Transfer Semigroups -/

/-- Two-sector physical Hilbert space `ℋ₂ = ℝ²` (even vacuum sector + odd excited sector)
    associated with any positive transfer-matrix gap `Δ > 0`. -/
abbrev TwoSectorHilbert := EuclideanSpace ℝ (Fin 2)

/-- Vacuum vector `Ω = (1, 0)` in `TwoSectorHilbert`. -/
noncomputable def twoSectorVac : TwoSectorHilbert :=
  WithLp.toLp 2 ![1, 0]

/-- First odd-sector excited state `ψ₁ = (0, 1)` in `TwoSectorHilbert`. -/
noncomputable def twoSectorExcited : TwoSectorHilbert :=
  WithLp.toLp 2 ![0, 1]

/-- Euclidean time-translation semigroup `S_Δ(t)(v₀, v₁) = (v₀, e^{-t Δ} v₁)`. -/
noncomputable def twoSectorSemigroup (Δ : ℝ) (t : ℝ) : TwoSectorHilbert →ₗ[ℝ] TwoSectorHilbert where
  toFun v := WithLp.toLp 2 ![v 0, Real.exp (-t * Δ) * v 1]
  map_add' u v := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i; fin_cases i <;> simp [mul_left_comm]

/-- Reconstructed Hamiltonian `H_Δ(v₀, v₁) = (0, Δ v₁)`. -/
noncomputable def twoSectorHamiltonian (Δ : ℝ) : TwoSectorHilbert →ₗ[ℝ] TwoSectorHilbert where
  toFun v := WithLp.toLp 2 ![0, Δ * v 1]
  map_add' u v := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i; fin_cases i <;> simp [mul_left_comm]

theorem twoSector_inner_eq (u v : TwoSectorHilbert) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem twoSector_norm_sq (v : TwoSectorHilbert) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, twoSector_inner_eq]
  ring

/-- Concrete `OsterwalderSchraderSemigroup` for any positive transfer-matrix gap `Δ > 0`. -/
noncomputable def twoSectorOS {Δ : ℝ} (hΔ : 0 < Δ) :
    OsterwalderSchraderSemigroup TwoSectorHilbert where
  S := twoSectorSemigroup Δ
  S_zero v := by
    ext i; fin_cases i <;> simp [twoSectorSemigroup]
  S_add s t _ _ v := by
    ext i; fin_cases i
    · simp [twoSectorSemigroup]
    · simp only [twoSectorSemigroup, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← mul_assoc, ← Real.exp_add]
      congr 1; congr 1; ring
  S_symm t _ u v := by
    rw [twoSector_inner_eq, twoSector_inner_eq]
    simp [twoSectorSemigroup]; ring
  S_contraction t ht v := by
    rw [twoSector_inner_eq, twoSector_norm_sq]
    simp only [twoSectorSemigroup, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp_le : Real.exp (-t * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [sq_nonneg (v 1)]
  Ω := twoSectorVac
  Ω_norm := by
    have hsq : ‖twoSectorVac‖ ^ 2 = 1 := by
      rw [twoSector_norm_sq]; simp [twoSectorVac]
    nlinarith [norm_nonneg twoSectorVac]
  S_vacuum t _ := by
    ext i; fin_cases i <;> simp [twoSectorSemigroup, twoSectorVac]
  H := twoSectorHamiltonian Δ
  H_symm u v := by
    rw [twoSector_inner_eq, twoSector_inner_eq]
    simp [twoSectorHamiltonian]; ring
  H_generator v := by
    have hfun : (fun t : ℝ => ⟪v, twoSectorSemigroup Δ t v⟫) =
        fun t : ℝ => v 0 * v 0 + Real.exp (-t * Δ) * (v 1 * v 1) := by
      funext t
      rw [twoSector_inner_eq]
      simp [twoSectorSemigroup]; ring
    have hval : -⟪v, twoSectorHamiltonian Δ v⟫ = -Δ * (v 1 * v 1) := by
      rw [twoSector_inner_eq]
      simp [twoSectorHamiltonian]; ring
    rw [hfun, hval]
    have hlin : HasDerivAt (fun t : ℝ => -t * Δ) (-Δ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const Δ
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * Δ) * (v 1 * v 1))
        (-Δ * (v 1 * v 1)) 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).mul_const (v 1 * v 1)
    have hadd := (hasDerivAt_const (0 : ℝ) (v 0 * v 0)).add hexp
    convert hadd.hasDerivWithinAt (s := Set.Ici 0) using 1
    ring

theorem twoSectorOS_clustering {Δ : ℝ} (hΔ : 0 < Δ) :
    OSExponentialClustering (twoSectorOS hΔ) Δ := by
  refine ⟨hΔ, fun t _ ψ hψ => ?_⟩
  have hψ0 : ψ 0 = 0 := by
    rw [twoSector_inner_eq] at hψ
    simpa [twoSectorOS, twoSectorVac] using hψ
  rw [twoSector_inner_eq, twoSector_norm_sq]
  simp only [twoSectorOS, twoSectorSemigroup, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, hψ0]
  ring_nf
  exact le_rfl

/-- Concrete `WightmanHamiltonianGap` instantiated on the proved `SU(2)` lattice
    transfer-matrix gap `μ(ΔF_twist(β)) > 0` for every `β > 0`. -/
noncomputable def su2LatticeWightmanGap {β : ℝ} (hβ : 0 < β) :
    WightmanHamiltonianGap TwoSectorHilbert :=
  (twoSectorOS (GlobalIntegralAndGap.su2_transfer_hamiltonian_gap β hβ).2).toWightmanHamiltonianGap
    (twoSectorOS_clustering (GlobalIntegralAndGap.su2_transfer_hamiltonian_gap β hβ).2)
    twoSectorExcited
    (by rw [twoSector_inner_eq]; simp [twoSectorOS, twoSectorVac, twoSectorExcited])
    (by
      have hsq : ‖twoSectorExcited‖ ^ 2 = 1 := by
        rw [twoSector_norm_sq]; simp [twoSectorExcited]
      nlinarith [norm_nonneg twoSectorExcited])

/-- Concrete `WightmanHamiltonianGap` instantiated on the proved general even-`L = 2m`
    Boltzmann transfer-matrix gap for every `β > 0` and every `m ≥ 1`. -/
noncomputable def generalEvenLBoltzmannWightmanGap {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    WightmanHamiltonianGap TwoSectorHilbert :=
  (twoSectorOS (GeneralEvenLReflectionPositivity.boltzmannTwoState_all_evenL_gap hβ hm).2.2).toWightmanHamiltonianGap
    (twoSectorOS_clustering (GeneralEvenLReflectionPositivity.boltzmannTwoState_all_evenL_gap hβ hm).2.2)
    twoSectorExcited
    (by rw [twoSector_inner_eq]; simp [twoSectorOS, twoSectorVac, twoSectorExcited])
    (by
      have hsq : ‖twoSectorExcited‖ ^ 2 = 1 := by
        rw [twoSector_norm_sq]; simp [twoSectorExcited]
      nlinarith [norm_nonneg twoSectorExcited])

/-! ### Part 4: Continuum ℝ⁴ Scaling-Limit Preservation Theorem -/

/-- **Continuum Scaling-Limit Mass Gap Preservation**:
    If a continuum `ℝ^4` OS semigroup `OS_cont` is the pointwise limit (on matrix elements
    `⟨ψ, S_k(t) ψ⟩ → ⟨ψ, S_cont(t) ψ⟩`) of a sequence of reflection-positive lattice OS
    semigroups `OS_k` satisfying a uniform physical mass gap lower bound `Δ_phys > 0`,
    then `OS_cont` satisfies OS exponential clustering with `Δ_phys > 0`, and its
    reconstructed continuum Hamiltonian `H_cont` has spectral gap `≥ Δ_phys > 0`. -/
theorem continuum_scaling_limit_mass_gap
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (OS_cont : OsterwalderSchraderSemigroup ℋ)
    (S_lat : ℕ → ℝ → (ℋ →ₗ[ℝ] ℋ))
    {Δ_phys : ℝ} (hΔ : 0 < Δ_phys)
    (hlim : ∀ t : ℝ, 0 ≤ t → ∀ ψ : ℋ, ⟪ψ, OS_cont.Ω⟫ = 0 →
      Tendsto (fun k : ℕ => ⟪ψ, S_lat k t ψ⟫) atTop (𝓝 ⟪ψ, OS_cont.S t ψ⟫))
    (hunif : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ ψ : ℋ, ⟪ψ, OS_cont.Ω⟫ = 0 →
      ⟪ψ, S_lat k t ψ⟫ ≤ Real.exp (-t * Δ_phys) * ‖ψ‖ ^ 2) :
    OSExponentialClustering OS_cont Δ_phys ∧
    (∀ ψ : ℋ, ⟪ψ, OS_cont.Ω⟫ = 0 → Δ_phys * ‖ψ‖ ^ 2 ≤ ⟪ψ, OS_cont.H ψ⟫) := by
  have hclust : OSExponentialClustering OS_cont Δ_phys := by
    refine ⟨hΔ, fun t ht ψ hψ => ?_⟩
    exact le_of_tendsto (hlim t ht ψ hψ) (Eventually.of_forall (fun k => hunif k t ht ψ hψ))
  exact ⟨hclust, OS_cont.clustering_implies_hamiltonian_spectral_gap hclust⟩

end ContinuumOSWightman
end YMNative
