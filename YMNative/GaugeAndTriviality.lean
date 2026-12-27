/-
  YMNative/GaugeAndTriviality.lean
  Native formalization of Jaffe–Witten §1, §4, §6.2:
  - Genuine Lie algebras over Rat: abelian u(1) vs. non-abelian simple su(2)
  - Algebraic proof that su(2) is simple and yields non-linear Yang–Mills curvature
  - Gaussian / Free-field Wick factorization, vanishing connected 4-point cumulant S4^c = 0,
    and an explicit free massive theory satisfying RP + mass gap + clustering yet failing non-triviality.
-/

import YMNative.SpectrumGap
import YMNative.ReflectionPositivity

namespace YMNative

/-- A genuine Lie algebra over Rat. -/
class RatLieAlgebra (L : Type u) extends RatVecSpace L where
  bracket : L → L → L
  bracket_add_left : ∀ x y z : L,
    bracket (RatVecSpace.add x y) z = RatVecSpace.add (bracket x z) (bracket y z)
  bracket_smul_left : ∀ (a : Rat) (x y : L),
    bracket (RatVecSpace.smul a x) y = RatVecSpace.smul a (bracket x y)
  bracket_self : ∀ x : L, bracket x x = RatVecSpace.zero
  bracket_antisymm : ∀ x y : L, bracket x y = RatVecSpace.neg (bracket y x)
  jacobi : ∀ x y z : L,
    RatVecSpace.add (RatVecSpace.add (bracket x (bracket y z)) (bracket y (bracket z x)))
                    (bracket z (bracket x y)) = RatVecSpace.zero

namespace RatLieAlgebra

variable {L : Type u} [RatLieAlgebra L]

/-- A Lie ideal of L: a linear subspace closed under the Lie bracket with all of L. -/
structure LieIdeal (L : Type u) [RatLieAlgebra L] extends Subspace L where
  bracket_mem : ∀ (x : L) {y : L}, mem y → mem (RatLieAlgebra.bracket x y)

/-- A Lie algebra is abelian iff its bracket vanishes identically. -/
def IsAbelian (L : Type u) [RatLieAlgebra L] : Prop :=
  ∀ x y : L, RatLieAlgebra.bracket x y = RatVecSpace.zero

/-- A Lie algebra is simple iff it is non-abelian and has no proper non-zero ideals. -/
def IsSimpleLieAlgebra (L : Type u) [RatLieAlgebra L] : Prop :=
  ¬ IsAbelian L ∧ ∀ I : LieIdeal L, (∀ x : L, I.mem x → x = RatVecSpace.zero) ∨ (∀ x : L, I.mem x)

/-- Classical Yang–Mills curvature 2-form component:
    `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
def ymCurvature (dA_μν dA_νμ A_μ A_ν : L) : L :=
  RatVecSpace.add (RatVecSpace.sub dA_μν dA_νμ) (RatLieAlgebra.bracket A_μ A_ν)

end RatLieAlgebra

/-!
  ### Abelian Lie Algebra `u(1)` (Electromagnetism / Maxwell)
-/

/-- The 1-dimensional abelian Lie algebra `u(1)` over Rat. -/
structure U1 where
  val : Rat
deriving DecidableEq

instance : RatVecSpace U1 where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  smul a x := ⟨a * x.val⟩
  add_assoc x y z := by cases x; cases y; cases z; congr 1; grind
  zero_add x := by cases x; congr 1; grind
  add_zero x := by cases x; congr 1; grind
  add_comm x y := by cases x; cases y; congr 1; grind
  add_neg_cancel x := by cases x; congr 1; grind
  one_smul x := by cases x; congr 1; grind
  mul_smul a b x := by cases x; congr 1; grind
  smul_add a x y := by cases x; cases y; congr 1; grind
  add_smul a b x := by cases x; congr 1; grind

instance : RatLieAlgebra U1 where
  bracket _ _ := ⟨0⟩
  bracket_add_left _ _ _ := by dsimp [RatVecSpace.add]; congr 1; grind
  bracket_smul_left _ _ _ := by dsimp [RatVecSpace.smul]; congr 1; grind
  bracket_self _ := rfl
  bracket_antisymm _ _ := rfl
  jacobi _ _ _ := by dsimp [RatVecSpace.add, RatVecSpace.zero]; congr 1; grind

theorem u1_isAbelian : RatLieAlgebra.IsAbelian U1 := fun _ _ => rfl

theorem u1_not_simple : ¬ RatLieAlgebra.IsSimpleLieAlgebra U1 :=
  fun h => h.1 u1_isAbelian

/-- In abelian `u(1)`, the Yang–Mills curvature is strictly linear (zero commutator self-interaction). -/
theorem u1_curvature_linear (dA_μν dA_νμ A_μ A_ν : U1) :
    RatLieAlgebra.ymCurvature dA_μν dA_νμ A_μ A_ν = RatVecSpace.sub dA_μν dA_νμ := by
  unfold RatLieAlgebra.ymCurvature
  exact RatVecSpace.add_zero _

/-!
  ### Non-Abelian Compact Simple Lie Algebra `su(2)` (Cross-Product Bracket over Rat)
-/

/-- The 3-dimensional Lie algebra `su(2) ≅ (Rat³, ×)`. -/
structure SU2 where
  x : Rat
  y : Rat
  z : Rat
deriving DecidableEq

instance : RatVecSpace SU2 where
  zero := ⟨0, 0, 0⟩
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
  neg u := ⟨-u.x, -u.y, -u.z⟩
  smul a u := ⟨a * u.x, a * u.y, a * u.z⟩
  add_assoc u v w := by cases u; cases v; cases w; congr 1 <;> grind
  zero_add u := by cases u; congr 1 <;> grind
  add_zero u := by cases u; congr 1 <;> grind
  add_comm u v := by cases u; cases v; congr 1 <;> grind
  add_neg_cancel u := by cases u; congr 1 <;> grind
  one_smul u := by cases u; congr 1 <;> grind
  mul_smul a b u := by cases u; congr 1 <;> grind
  smul_add a u v := by cases u; cases v; congr 1 <;> grind
  add_smul a b u := by cases u; congr 1 <;> grind

/-- Genuine Lie bracket on `su(2)`: the 3D cross product `[u, v] = u × v`. -/
def su2Bracket (u v : SU2) : SU2 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

instance : RatLieAlgebra SU2 where
  bracket := su2Bracket
  bracket_add_left u v w := by
    cases u; cases v; cases w
    dsimp [su2Bracket, RatVecSpace.add]
    congr 1 <;> grind
  bracket_smul_left a u v := by
    cases u; cases v
    dsimp [su2Bracket, RatVecSpace.smul]
    congr 1 <;> grind
  bracket_self u := by
    cases u
    dsimp [su2Bracket, RatVecSpace.zero]
    congr 1 <;> grind
  bracket_antisymm u v := by
    cases u; cases v
    dsimp [su2Bracket, RatVecSpace.neg]
    congr 1 <;> grind
  jacobi u v w := by
    cases u; cases v; cases w
    dsimp [su2Bracket, RatVecSpace.add, RatVecSpace.zero]
    congr 1 <;> grind

def su2_e1 : SU2 := ⟨1, 0, 0⟩
def su2_e2 : SU2 := ⟨0, 1, 0⟩
def su2_e3 : SU2 := ⟨0, 0, 1⟩

theorem su2_bracket_e1_e2 : RatLieAlgebra.bracket su2_e1 su2_e2 = su2_e3 := by
  dsimp [RatLieAlgebra.bracket, su2Bracket, su2_e1, su2_e2, su2_e3]
  congr 1 <;> grind

theorem su2_bracket_e2_e3 : RatLieAlgebra.bracket su2_e2 su2_e3 = su2_e1 := by
  dsimp [RatLieAlgebra.bracket, su2Bracket, su2_e1, su2_e2, su2_e3]
  congr 1 <;> grind

theorem su2_bracket_e3_e1 : RatLieAlgebra.bracket su2_e3 su2_e1 = su2_e2 := by
  dsimp [RatLieAlgebra.bracket, su2Bracket, su2_e1, su2_e2, su2_e3]
  congr 1 <;> grind

/-- `su(2)` is non-abelian. -/
theorem su2_not_abelian : ¬ RatLieAlgebra.IsAbelian SU2 := by
  intro hab
  have h := hab su2_e1 su2_e2
  rw [su2_bracket_e1_e2] at h
  have hne : su2_e3 ≠ (RatVecSpace.zero : SU2) := by decide
  exact hne h

/-- In `su(2)`, there exist gauge potentials whose commutator term `[A_μ, A_ν]` is non-zero,
    making the Yang–Mills curvature genuinely non-linear. -/
theorem su2_curvature_nonlinear :
    ∃ A_μ A_ν : SU2, ∀ dA_μν dA_νμ : SU2,
      RatLieAlgebra.ymCurvature dA_μν dA_νμ A_μ A_ν ≠ RatVecSpace.sub dA_μν dA_νμ := by
  refine ⟨su2_e1, su2_e2, ?_⟩
  intro dA_μν dA_νμ heq
  unfold RatLieAlgebra.ymCurvature at heq
  rw [su2_bracket_e1_e2] at heq
  have hz : (RatVecSpace.sub dA_μν dA_νμ).z + 1 = (RatVecSpace.sub dA_μν dA_νμ).z := by
    have h := congrArg SU2.z heq
    simpa [RatVecSpace.add, su2_e3] using h
  grind

/-- Helper: if `su2_e1, su2_e2, su2_e3 ∈ I`, then `I` is all of `SU2`. -/
private theorem su2_ideal_all_of_basis (I : RatLieAlgebra.LieIdeal SU2)
    (h1 : I.mem su2_e1) (h2 : I.mem su2_e2) (h3 : I.mem su2_e3) :
    ∀ w : SU2, I.mem w := by
  intro w
  have hw : w = RatVecSpace.add
                  (RatVecSpace.add (RatVecSpace.smul w.x su2_e1) (RatVecSpace.smul w.y su2_e2))
                  (RatVecSpace.smul w.z su2_e3) := by
    cases w
    dsimp [RatVecSpace.add, RatVecSpace.smul, su2_e1, su2_e2, su2_e3]
    congr 1 <;> grind
  rw [hw]
  exact I.add_mem (I.add_mem (I.smul_mem w.x h1) (I.smul_mem w.y h2)) (I.smul_mem w.z h3)

/-- **Algebraic Simplicity of `su(2)`**:
    `su(2)` is non-abelian and every non-zero Lie ideal of `su(2)` equals all of `su(2)`. -/
theorem su2_isSimple : RatLieAlgebra.IsSimpleLieAlgebra SU2 := by
  refine ⟨su2_not_abelian, ?_⟩
  intro I
  by_cases hallZero : ∀ v : SU2, I.mem v → v = RatVecSpace.zero
  · exact Or.inl hallZero
  · right
    have hex : ∃ v : SU2, I.mem v ∧ v ≠ RatVecSpace.zero := by
      apply Classical.byContradiction
      intro hno
      apply hallZero
      intro v hv
      apply Classical.byContradiction
      intro hne
      exact hno ⟨v, hv, hne⟩
    rcases hex with ⟨v, hv, hvne⟩
    -- At least one coordinate of v = (a, b, c) is non-zero
    by_cases hx : v.x ≠ 0
    · -- [e1, [e2, v]] = (0, v.x, 0) ∈ I -> e2 ∈ I -> e3, e1 ∈ I
      have hw1 : I.mem (RatLieAlgebra.bracket su2_e2 v) := I.bracket_mem su2_e2 hv
      have hw2 : I.mem (RatLieAlgebra.bracket su2_e1 (RatLieAlgebra.bracket su2_e2 v)) :=
        I.bracket_mem su2_e1 hw1
      have hscaled : I.mem (RatVecSpace.smul (v.x)⁻¹ (RatLieAlgebra.bracket su2_e1 (RatLieAlgebra.bracket su2_e2 v))) :=
        I.smul_mem (v.x)⁻¹ hw2
      have he2_eq : RatVecSpace.smul (v.x)⁻¹ (RatLieAlgebra.bracket su2_e1 (RatLieAlgebra.bracket su2_e2 v)) = su2_e2 := by
        cases v with | mk a b c =>
        dsimp [RatLieAlgebra.bracket, su2Bracket, RatVecSpace.smul, su2_e1, su2_e2] at *
        have hinv : a⁻¹ * a = 1 := by
          rw [Rat.mul_comm, ← Rat.div_def]
          have : a / a = 1 := by
            have := Rat.div_mul_cancel (a := (1 : Rat)) hx
            grind
          exact this
        congr 1 <;> grind
      rw [he2_eq] at hscaled
      have he3 : I.mem su2_e3 := by
        rw [← su2_bracket_e1_e2]
        exact I.bracket_mem su2_e1 hscaled
      have he1 : I.mem su2_e1 := by
        rw [← su2_bracket_e2_e3]
        exact I.bracket_mem su2_e2 he3
      exact su2_ideal_all_of_basis I he1 hscaled he3
    · by_cases hy : v.y ≠ 0
      · -- [e2, [e3, v]] = (0, 0, v.y) ∈ I -> e3 ∈ I -> e1, e2 ∈ I
        have hw1 : I.mem (RatLieAlgebra.bracket su2_e3 v) := I.bracket_mem su2_e3 hv
        have hw2 : I.mem (RatLieAlgebra.bracket su2_e2 (RatLieAlgebra.bracket su2_e3 v)) :=
          I.bracket_mem su2_e2 hw1
        have hscaled : I.mem (RatVecSpace.smul (v.y)⁻¹ (RatLieAlgebra.bracket su2_e2 (RatLieAlgebra.bracket su2_e3 v))) :=
          I.smul_mem (v.y)⁻¹ hw2
        have he3_eq : RatVecSpace.smul (v.y)⁻¹ (RatLieAlgebra.bracket su2_e2 (RatLieAlgebra.bracket su2_e3 v)) = su2_e3 := by
          cases v with | mk a b c =>
          dsimp [RatLieAlgebra.bracket, su2Bracket, RatVecSpace.smul, su2_e2, su2_e3] at *
          have hinv : b⁻¹ * b = 1 := by
            have := Rat.div_mul_cancel (a := (1 : Rat)) hy
            rw [Rat.div_def, Rat.one_mul] at this
            exact this
          congr 1 <;> grind
        rw [he3_eq] at hscaled
        have he1 : I.mem su2_e1 := by
          rw [← su2_bracket_e2_e3]
          exact I.bracket_mem su2_e2 hscaled
        have he2 : I.mem su2_e2 := by
          rw [← su2_bracket_e3_e1]
          exact I.bracket_mem su2_e3 he1
        exact su2_ideal_all_of_basis I he1 he2 hscaled
      · -- v.z ≠ 0: [e3, [e1, v]] = (v.z, 0, 0) ∈ I -> e1 ∈ I -> e2, e3 ∈ I
        have hz : v.z ≠ 0 := by
          intro hz0
          apply hvne
          cases v with | mk a b c =>
          dsimp at hx hy hz0
          have ha : a = 0 := Classical.byContradiction hx
          have hb : b = 0 := Classical.byContradiction hy
          subst ha; subst hb; subst hz0
          rfl
        have hw1 : I.mem (RatLieAlgebra.bracket su2_e1 v) := I.bracket_mem su2_e1 hv
        have hw2 : I.mem (RatLieAlgebra.bracket su2_e3 (RatLieAlgebra.bracket su2_e1 v)) :=
          I.bracket_mem su2_e3 hw1
        have hscaled : I.mem (RatVecSpace.smul (v.z)⁻¹ (RatLieAlgebra.bracket su2_e3 (RatLieAlgebra.bracket su2_e1 v))) :=
          I.smul_mem (v.z)⁻¹ hw2
        have he1_eq : RatVecSpace.smul (v.z)⁻¹ (RatLieAlgebra.bracket su2_e3 (RatLieAlgebra.bracket su2_e1 v)) = su2_e1 := by
          cases v with | mk a b c =>
          dsimp [RatLieAlgebra.bracket, su2Bracket, RatVecSpace.smul, su2_e1, su2_e3] at *
          have hinv : c⁻¹ * c = 1 := by
            have := Rat.div_mul_cancel (a := (1 : Rat)) hz
            rw [Rat.div_def, Rat.one_mul] at this
            exact this
          congr 1 <;> grind
        rw [he1_eq] at hscaled
        have he2 : I.mem su2_e2 := by
          rw [← su2_bracket_e3_e1]
          exact I.bracket_mem su2_e3 hscaled
        have he3 : I.mem su2_e3 := by
          rw [← su2_bracket_e1_e2]
          exact I.bracket_mem su2_e1 he2
        exact su2_ideal_all_of_basis I hscaled he2 he3

/-!
  ### Gaussian / Free-Field Wick Factorization & Jaffe–Witten Non-Triviality Filter
-/

/-- Euclidean 2-point and 4-point Schwinger functions on a test-function space `F`. -/
structure SchwingerTheory (F : Type u) where
  S2 : F → F → Rat
  S4 : F → F → F → F → Rat

/-- The connected (truncated / Ursell) 4-point cumulant:
    `S4^c(f1,f2,f3,f4) = S4(f1,f2,f3,f4) - [S2(f1,f2)S2(f3,f4) + S2(f1,f3)S2(f2,f4) + S2(f1,f4)S2(f2,f3)]`. -/
def S4c {F : Type u} (T : SchwingerTheory F) (f1 f2 f3 f4 : F) : Rat :=
  T.S4 f1 f2 f3 f4 -
    (T.S2 f1 f2 * T.S2 f3 f4 + T.S2 f1 f3 * T.S2 f2 f4 + T.S2 f1 f4 * T.S2 f2 f3)

/-- Gaussian (free field) Wick factorization axiom. -/
def IsGaussian {F : Type u} (T : SchwingerTheory F) : Prop :=
  ∀ f1 f2 f3 f4 : F,
    T.S4 f1 f2 f3 f4 =
      T.S2 f1 f2 * T.S2 f3 f4 + T.S2 f1 f3 * T.S2 f2 f4 + T.S2 f1 f4 * T.S2 f2 f3

/-- Non-triviality (interacting theory) condition: non-vanishing connected 4-point correlation. -/
def IsNonTrivial {F : Type u} (T : SchwingerTheory F) : Prop :=
  ∃ f1 f2 f3 f4 : F, S4c T f1 f2 f3 f4 ≠ 0

/-- Every Gaussian theory has identically zero connected 4-point cumulant `S4^c = 0`. -/
theorem gaussian_S4c_eq_zero {F : Type u} {T : SchwingerTheory F} (hG : IsGaussian T) :
    ∀ f1 f2 f3 f4 : F, S4c T f1 f2 f3 f4 = 0 := by
  intro f1 f2 f3 f4
  unfold S4c
  rw [hG f1 f2 f3 f4]
  grind

/-- Consequently, no Gaussian (free) theory is non-trivial in the interacting sense. -/
theorem gaussian_not_nontrivial {F : Type u} {T : SchwingerTheory F} (hG : IsGaussian T) :
    ¬ IsNonTrivial T := by
  rintro ⟨f1, f2, f3, f4, hne⟩
  exact hne (gaussian_S4c_eq_zero hG f1 f2 f3 f4)

/-!
  ### Concrete Free Massive Gaussian Model:
  Simultaneously satisfies Reflection Positivity, Positive Energy, Mass Gap `m > 0`,
  Finite Mass `m < ∞`, and Exponential Clustering — YET is Gaussian (`S4^c ≡ 0`)!
-/

/-- 2D test-function space `Rat × Rat` (positive-time and negative-time modes). -/
abbrev TwoTimeSpace := Rat × Rat

instance : RatVecSpace TwoTimeSpace where
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u := (-u.1, -u.2)
  smul a u := (a * u.1, a * u.2)
  add_assoc u v w := by cases u; cases v; cases w; congr 1 <;> grind
  zero_add u := by cases u; congr 1 <;> grind
  add_zero u := by cases u; congr 1 <;> grind
  add_comm u v := by cases u; cases v; congr 1 <;> grind
  add_neg_cancel u := by cases u; congr 1 <;> grind
  one_smul u := by cases u; congr 1 <;> grind
  mul_smul a b u := by cases u; congr 1 <;> grind
  smul_add a u v := by cases u; cases v; congr 1 <;> grind
  add_smul a b u := by cases u; congr 1 <;> grind

/-- Concrete reflection-positive OS system on `TwoTimeSpace`:
    `Θ(a, b) = (b, a)`, `S((a1,b1),(a2,b2)) = a1*b2 + b1*a2`, `V_+ = {(a, 0)}`. -/
def freeMassiveOSSystem : OSSystem TwoTimeSpace where
  theta :=
    { toFun := fun u => (u.2, u.1)
      map_add := fun u v => by cases u; cases v; rfl
      map_smul := fun a u => by cases u; rfl }
  theta_invol := fun u => by cases u; rfl
  S :=
    { eval := fun u v => u.1 * v.2 + u.2 * v.1
      symm := fun u v => by cases u; cases v; dsimp; grind
      add_left := fun u v w => by cases u; cases v; cases w; dsimp [RatVecSpace.add]; grind
      smul_left := fun a u v => by cases u; cases v; dsimp [RatVecSpace.smul]; grind }
  theta_symm := fun u v => by cases u; cases v; dsimp; grind
  Vpos :=
    { mem := fun u => u.2 = 0
      zero_mem := rfl
      add_mem := fun {u v} hu hv => by cases u; cases v; dsimp [RatVecSpace.add] at *; grind
      smul_mem := fun a {u} hu => by cases u; dsimp [RatVecSpace.smul] at *; grind }
  refl_pos := fun u hu => by
    cases u with | mk a b =>
    dsimp at *
    subst hu
    have hsq : 0 ≤ a * a := by
      cases Rat.le_total (a := 0) (b := a) with
      | inl h => exact Rat.mul_nonneg h h
      | inr h =>
        have h' : 0 ≤ -a := by grind
        have hp := Rat.mul_nonneg h' h'
        grind
    grind

/-- Contraction rate `r(m) = 1 / (1 + m)` for a free field of mass `m > 0`. -/
def freeDecayRate (m : Rat) : Rat := 1 / (1 + m)

theorem freeDecayRate_bounds {m : Rat} (hm : 0 < m) :
    0 ≤ freeDecayRate m ∧ freeDecayRate m < 1 := by
  unfold freeDecayRate
  have h1m : 0 < 1 + m := by grind
  have hpos : 0 < 1 / (1 + m) := by
    rw [Rat.div_def, Rat.one_mul, Rat.inv_pos]
    exact h1m
  refine ⟨Rat.le_of_lt hpos, ?_⟩
  have hne : 1 + m ≠ 0 := by grind
  apply Classical.byContradiction
  intro hge
  have hle : 1 ≤ 1 / (1 + m) := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt h1m)
  rw [Rat.one_mul, Rat.div_mul_cancel hne] at hmul
  grind

/-- Transfer operator `T_m(a, b) = (r(m) * a, r(m) * b)` on `freeMassiveOSSystem`. -/
def freeMassiveTransfer (m : Rat) : freeMassiveOSSystem.OSTransferOp where
  T :=
    { toFun := fun u => (freeDecayRate m * u.1, freeDecayRate m * u.2)
      map_add := fun u v => by
        cases u; cases v
        dsimp [RatVecSpace.add]
        apply Prod.ext <;> dsimp <;> grind
      map_smul := fun a u => by
        cases u
        dsimp [RatVecSpace.smul]
        apply Prod.ext <;> dsimp <;> grind }
  preserves_Vpos := fun {u} hu => by
    cases u with | mk a b =>
    dsimp [freeMassiveOSSystem] at *
    rw [hu]
    grind
  theta_symmetric := fun {u v} _ _ => by
    cases u with | mk a1 b1 =>
    cases v with | mk a2 b2 =>
    dsimp [freeMassiveOSSystem]
    grind

/-- Hamiltonian spectrum of the free massive 1-particle sector: `{0, m}`. -/
def freeMassiveSpec (m : Rat) : Spectrum := fun E => E = 0 ∨ E = m

/-- Wick-factorized Schwinger theory built from `freeMassiveOSSystem.S`. -/
def freeMassiveSchwinger : SchwingerTheory TwoTimeSpace where
  S2 := freeMassiveOSSystem.S.eval
  S4 f1 f2 f3 f4 :=
    freeMassiveOSSystem.S.eval f1 f2 * freeMassiveOSSystem.S.eval f3 f4 +
    freeMassiveOSSystem.S.eval f1 f3 * freeMassiveOSSystem.S.eval f2 f4 +
    freeMassiveOSSystem.S.eval f1 f4 * freeMassiveOSSystem.S.eval f2 f3

/-- **Why Jaffe–Witten's Non-Triviality Rule Cannot Be Bypassed**:
    for every mass `m > 0`, the free massive Gaussian model satisfies:
    (1) Positive energy, mass gap `m`, and finite mass `m < ∞`,
    (2) Reflection positivity with strict contraction `‖T_m v‖² ≤ r(m)² ‖v‖²` (`0 ≤ r(m) < 1`),
    (3) YET it is Gaussian and fails non-triviality (`S4^c ≡ 0`). -/
theorem massGap_and_RP_do_not_imply_nontrivial (m : Rat) (hm : 0 < m) :
    PositiveEnergy (freeMassiveSpec m) ∧
    HasMassGap (freeMassiveSpec m) m ∧
    MassGapFinite (freeMassiveSpec m) ∧
    (0 ≤ freeDecayRate m ∧ freeDecayRate m < 1) ∧
    (∀ x : freeMassiveOSSystem.OSHilbert,
      freeMassiveOSSystem.osHilbertInner (freeMassiveOSSystem.osTransfer (freeMassiveTransfer m) x)
                                         (freeMassiveOSSystem.osTransfer (freeMassiveTransfer m) x) ≤
      (freeDecayRate m * freeDecayRate m) * freeMassiveOSSystem.osHilbertInner x x) ∧
    IsGaussian freeMassiveSchwinger ∧
    ¬ IsNonTrivial freeMassiveSchwinger := by
  have hPos : PositiveEnergy (freeMassiveSpec m) := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro E (rfl | rfl) <;> grind
  have hGap : HasMassGap (freeMassiveSpec m) m := by
    refine ⟨hm, ?_⟩
    rintro E (rfl | rfl) ⟨h1, h2⟩ <;> grind
  have hFin : MassGapFinite (freeMassiveSpec m) := ⟨m, Or.inr rfl, hm⟩
  have hBounds := freeDecayRate_bounds hm
  have hContr : ∀ x : freeMassiveOSSystem.OSHilbert,
      freeMassiveOSSystem.osHilbertInner (freeMassiveOSSystem.osTransfer (freeMassiveTransfer m) x)
                                         (freeMassiveOSSystem.osTransfer (freeMassiveTransfer m) x) ≤
      (freeDecayRate m * freeDecayRate m) * freeMassiveOSSystem.osHilbertInner x x := by
    intro x
    refine Quotient.inductionOn x ?_
    intro f
    rcases f with ⟨⟨a, b⟩, hb⟩
    change freeMassiveOSSystem.osInner ((freeMassiveTransfer m).T.toFun (a, b))
                                       ((freeMassiveTransfer m).T.toFun (a, b)) ≤
           (freeDecayRate m * freeDecayRate m) * freeMassiveOSSystem.osInner (a, b) (a, b)
    dsimp [OSSystem.osInner, freeMassiveOSSystem, freeMassiveTransfer] at *
    subst hb
    grind
  have hGauss : IsGaussian freeMassiveSchwinger := fun _ _ _ _ => rfl
  exact ⟨hPos, hGap, hFin, hBounds, hContr, hGauss, gaussian_not_nontrivial hGauss⟩

end YMNative
