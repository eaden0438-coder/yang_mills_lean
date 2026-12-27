/-
  YMNative/ReflectionPositivity.lean
  Native formalization of Osterwalder–Schrader Reconstruction (Jaffe–Witten §3 & §6.5)
  and Discrete Spectral Gap -> Exponential Clustering (Jaffe–Witten §5, eq. (2)).
-/

namespace YMNative

/-- A genuine vector space over Rat. -/
class RatVecSpace (V : Type u) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : Rat → V → V
  add_assoc : ∀ x y z : V, add (add x y) z = add x (add y z)
  zero_add : ∀ x : V, add zero x = x
  add_zero : ∀ x : V, add x zero = x
  add_comm : ∀ x y : V, add x y = add y x
  add_neg_cancel : ∀ x : V, add x (neg x) = zero
  one_smul : ∀ x : V, smul 1 x = x
  mul_smul : ∀ a b : Rat, ∀ x : V, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a : Rat, ∀ x y : V, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b : Rat, ∀ x : V, smul (a + b) x = add (smul a x) (smul b x)

namespace RatVecSpace

variable {V : Type u} [RatVecSpace V]

def sub (x y : V) : V := add x (neg y)

theorem neg_add_cancel (x : V) : add (neg x) x = zero := by
  rw [add_comm, add_neg_cancel]

theorem zero_smul (x : V) : smul 0 x = zero := by
  have h1 : add (smul 0 x) (smul 0 x) = smul 0 x := by
    rw [← add_smul]
    have h0 : (0 : Rat) + 0 = 0 := by grind
    rw [h0]
  have h2 : add (add (smul 0 x) (smul 0 x)) (neg (smul 0 x)) = add (smul 0 x) (neg (smul 0 x)) :=
    congrArg (fun z => add z (neg (smul 0 x))) h1
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem smul_zero (a : Rat) : smul a (zero : V) = zero := by
  have h1 : add (smul a (zero : V)) (smul a zero) = smul a zero := by
    rw [← smul_add, add_zero]
  have h2 : add (add (smul a (zero : V)) (smul a zero)) (neg (smul a zero)) =
            add (smul a (zero : V)) (neg (smul a zero)) :=
    congrArg (fun z => add z (neg (smul a (zero : V)))) h1
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem neg_eq_neg_one_smul (x : V) : neg x = smul (-1) x := by
  have hsum : add x (smul (-1) x) = zero := by
    calc add x (smul (-1) x) = add (smul 1 x) (smul (-1) x) := by rw [one_smul]
      _ = smul (1 + (-1)) x := (add_smul 1 (-1) x).symm
      _ = smul 0 x := by
        have h0 : (1 : Rat) + (-1) = 0 := by grind
        rw [h0]
      _ = zero := zero_smul x
  calc neg x = add (neg x) zero := (add_zero _).symm
    _ = add (neg x) (add x (smul (-1) x)) := by rw [hsum]
    _ = add (add (neg x) x) (smul (-1) x) := (add_assoc _ _ _).symm
    _ = add zero (smul (-1) x) := by rw [neg_add_cancel]
    _ = smul (-1) x := zero_add _

theorem sub_self (x : V) : sub x x = zero := add_neg_cancel x

theorem sub_eq_neg_sub (x y : V) : sub x y = neg (sub y x) := by
  unfold sub
  have h : add (add y (neg x)) (add x (neg y)) = zero := by
    calc add (add y (neg x)) (add x (neg y))
        = add y (add (neg x) (add x (neg y))) := add_assoc _ _ _
      _ = add y (add (add (neg x) x) (neg y)) := by rw [add_assoc (neg x) x (neg y)]
      _ = add y (add zero (neg y)) := by rw [neg_add_cancel]
      _ = add y (neg y) := by rw [zero_add]
      _ = zero := add_neg_cancel y
  calc add x (neg y) = add zero (add x (neg y)) := (zero_add _).symm
    _ = add (add (neg (add y (neg x))) (add y (neg x))) (add x (neg y)) := by rw [neg_add_cancel]
    _ = add (neg (add y (neg x))) (add (add y (neg x)) (add x (neg y))) := add_assoc _ _ _
    _ = add (neg (add y (neg x))) zero := by rw [h]
    _ = neg (add y (neg x)) := add_zero _

theorem sub_add_sub (x y z : V) : add (sub x y) (sub y z) = sub x z := by
  unfold sub
  calc add (add x (neg y)) (add y (neg z))
      = add x (add (neg y) (add y (neg z))) := add_assoc _ _ _
    _ = add x (add (add (neg y) y) (neg z)) := by rw [add_assoc (neg y) y (neg z)]
    _ = add x (add zero (neg z)) := by rw [neg_add_cancel]
    _ = add x (neg z) := by rw [zero_add]

theorem add_sub_add (x1 x2 y1 y2 : V) :
    sub (add x1 x2) (add y1 y2) = add (sub x1 y1) (sub x2 y2) := by
  unfold sub
  have hneg : neg (add y1 y2) = add (neg y1) (neg y2) := by
    rw [neg_eq_neg_one_smul, smul_add, ← neg_eq_neg_one_smul, ← neg_eq_neg_one_smul]
  rw [hneg]
  calc add (add x1 x2) (add (neg y1) (neg y2))
      = add x1 (add x2 (add (neg y1) (neg y2))) := add_assoc _ _ _
    _ = add x1 (add (add x2 (neg y1)) (neg y2)) := by rw [add_assoc x2 (neg y1) (neg y2)]
    _ = add x1 (add (add (neg y1) x2) (neg y2)) := by rw [add_comm x2 (neg y1)]
    _ = add x1 (add (neg y1) (add x2 (neg y2))) := by rw [← add_assoc (neg y1) x2 (neg y2)]
    _ = add (add x1 (neg y1)) (add x2 (neg y2)) := (add_assoc _ _ _).symm

theorem smul_sub (a : Rat) (x y : V) :
    sub (smul a x) (smul a y) = smul a (sub x y) := by
  unfold sub
  rw [neg_eq_neg_one_smul (smul a y), neg_eq_neg_one_smul y, smul_add, ← mul_smul, ← mul_smul]
  have hcomm : (-1 : Rat) * a = a * (-1) := Rat.mul_comm _ _
  rw [hcomm]

end RatVecSpace

/-- A linear subspace of a rational vector space. -/
structure Subspace (V : Type u) [RatVecSpace V] where
  mem : V → Prop
  zero_mem : mem RatVecSpace.zero
  add_mem : ∀ {x y : V}, mem x → mem y → mem (RatVecSpace.add x y)
  smul_mem : ∀ (a : Rat) {x : V}, mem x → mem (RatVecSpace.smul a x)

namespace Subspace

variable {V : Type u} [RatVecSpace V]

theorem neg_mem (W : Subspace V) {x : V} (hx : W.mem x) : W.mem (RatVecSpace.neg x) := by
  rw [RatVecSpace.neg_eq_neg_one_smul]
  exact W.smul_mem (-1) hx

theorem sub_mem (W : Subspace V) {x y : V} (hx : W.mem x) (hy : W.mem y) :
    W.mem (RatVecSpace.sub x y) :=
  W.add_mem hx (W.neg_mem hy)

end Subspace

/-- A linear map between rational vector spaces. -/
structure LinMap (V : Type u) (W : Type v) [RatVecSpace V] [RatVecSpace W] where
  toFun : V → W
  map_add : ∀ x y : V, toFun (RatVecSpace.add x y) = RatVecSpace.add (toFun x) (toFun y)
  map_smul : ∀ (a : Rat) (x : V), toFun (RatVecSpace.smul a x) = RatVecSpace.smul a (toFun x)

namespace LinMap

variable {V : Type u} {W : Type v} [RatVecSpace V] [RatVecSpace W]

theorem map_zero (L : LinMap V W) : L.toFun RatVecSpace.zero = RatVecSpace.zero := by
  have h := L.map_smul 0 RatVecSpace.zero
  rw [RatVecSpace.zero_smul, RatVecSpace.zero_smul] at h
  exact h

theorem map_neg (L : LinMap V W) (x : V) : L.toFun (RatVecSpace.neg x) = RatVecSpace.neg (L.toFun x) := by
  rw [RatVecSpace.neg_eq_neg_one_smul, L.map_smul, ← RatVecSpace.neg_eq_neg_one_smul]

theorem map_sub (L : LinMap V W) (x y : V) :
    L.toFun (RatVecSpace.sub x y) = RatVecSpace.sub (L.toFun x) (L.toFun y) := by
  unfold RatVecSpace.sub
  rw [L.map_add, L.map_neg]

end LinMap

/-- A symmetric bilinear form on a rational vector space. -/
structure SymBilinear (V : Type u) [RatVecSpace V] where
  eval : V → V → Rat
  symm : ∀ x y : V, eval x y = eval y x
  add_left : ∀ x y z : V, eval (RatVecSpace.add x y) z = eval x z + eval y z
  smul_left : ∀ (a : Rat) (x y : V), eval (RatVecSpace.smul a x) y = a * eval x y

namespace SymBilinear

variable {V : Type u} [RatVecSpace V] (S : SymBilinear V)

theorem add_right (x y z : V) : S.eval x (RatVecSpace.add y z) = S.eval x y + S.eval x z := by
  rw [S.symm, S.add_left, S.symm y x, S.symm z x]

theorem smul_right (a : Rat) (x y : V) : S.eval x (RatVecSpace.smul a y) = a * S.eval x y := by
  rw [S.symm, S.smul_left, S.symm y x]

theorem zero_left (y : V) : S.eval RatVecSpace.zero y = 0 := by
  have h := S.smul_left 0 RatVecSpace.zero y
  rw [RatVecSpace.zero_smul] at h
  grind

theorem zero_right (x : V) : S.eval x RatVecSpace.zero = 0 := by
  rw [S.symm, S.zero_left]

theorem neg_left (x y : V) : S.eval (RatVecSpace.neg x) y = -S.eval x y := by
  rw [RatVecSpace.neg_eq_neg_one_smul, S.smul_left]
  grind

theorem neg_right (x y : V) : S.eval x (RatVecSpace.neg y) = -S.eval x y := by
  rw [S.symm, S.neg_left, S.symm]

theorem sub_left (x y z : V) : S.eval (RatVecSpace.sub x y) z = S.eval x z - S.eval y z := by
  unfold RatVecSpace.sub
  rw [S.add_left, S.neg_left]
  grind

theorem sub_right (x y z : V) : S.eval x (RatVecSpace.sub y z) = S.eval x y - S.eval x z := by
  unfold RatVecSpace.sub
  rw [S.add_right, S.neg_right]
  grind

end SymBilinear

/-!
  ### Osterwalder–Schrader Reflection-Positive System (Jaffe–Witten §3 & §6.5)
-/

/-- An Osterwalder–Schrader reflection-positive Euclidean field system:
    - a linear time-reflection involution `theta` (`theta² = id`),
    - a `theta`-invariant symmetric bilinear Schwinger 2-point form `S`,
    - a positive-time test-function subspace `Vpos`,
    - reflection positivity `0 ≤ S(theta f, f)` on `Vpos`. -/
structure OSSystem (V : Type u) [RatVecSpace V] where
  theta : LinMap V V
  theta_invol : ∀ v : V, theta.toFun (theta.toFun v) = v
  S : SymBilinear V
  theta_symm : ∀ u v : V, S.eval (theta.toFun u) (theta.toFun v) = S.eval u v
  Vpos : Subspace V
  refl_pos : ∀ f : V, Vpos.mem f → 0 ≤ S.eval (theta.toFun f) f

namespace OSSystem

variable {V : Type u} [RatVecSpace V] (sys : OSSystem V)

/-- The Osterwalder–Schrader sesquilinear (here real/rational bilinear) form
    `⟨f, g⟩_OS := S(Θ f, g)`. -/
def osInner (f g : V) : Rat := sys.S.eval (sys.theta.toFun f) g

theorem osInner_symm (f g : V) : sys.osInner f g = sys.osInner g f := by
  unfold osInner
  calc sys.S.eval (sys.theta.toFun f) g
      = sys.S.eval (sys.theta.toFun (sys.theta.toFun f)) (sys.theta.toFun g) :=
        (sys.theta_symm _ _).symm
    _ = sys.S.eval f (sys.theta.toFun g) := by rw [sys.theta_invol]
    _ = sys.S.eval (sys.theta.toFun g) f := sys.S.symm _ _

theorem osInner_add_left (f1 f2 g : V) :
    sys.osInner (RatVecSpace.add f1 f2) g = sys.osInner f1 g + sys.osInner f2 g := by
  unfold osInner
  rw [sys.theta.map_add, sys.S.add_left]

theorem osInner_add_right (f g1 g2 : V) :
    sys.osInner f (RatVecSpace.add g1 g2) = sys.osInner f g1 + sys.osInner f g2 := by
  unfold osInner
  rw [sys.S.add_right]

theorem osInner_smul_left (a : Rat) (f g : V) :
    sys.osInner (RatVecSpace.smul a f) g = a * sys.osInner f g := by
  unfold osInner
  rw [sys.theta.map_smul, sys.S.smul_left]

theorem osInner_smul_right (a : Rat) (f g : V) :
    sys.osInner f (RatVecSpace.smul a g) = a * sys.osInner f g := by
  unfold osInner
  rw [sys.S.smul_right]

theorem osInner_zero_left (g : V) : sys.osInner RatVecSpace.zero g = 0 := by
  unfold osInner
  rw [sys.theta.map_zero, sys.S.zero_left]

theorem osInner_zero_right (f : V) : sys.osInner f RatVecSpace.zero = 0 := by
  unfold osInner
  rw [sys.S.zero_right]

theorem osInner_neg_left (f g : V) : sys.osInner (RatVecSpace.neg f) g = -sys.osInner f g := by
  unfold osInner
  rw [sys.theta.map_neg, sys.S.neg_left]

theorem osInner_sub_left (f1 f2 g : V) :
    sys.osInner (RatVecSpace.sub f1 f2) g = sys.osInner f1 g - sys.osInner f2 g := by
  unfold osInner
  rw [sys.theta.map_sub, sys.S.sub_left]

theorem osInner_sub_right (f g1 g2 : V) :
    sys.osInner f (RatVecSpace.sub g1 g2) = sys.osInner f g1 - sys.osInner f g2 := by
  unfold osInner
  rw [sys.S.sub_right]

theorem osInner_nonneg {f : V} (hf : sys.Vpos.mem f) : 0 ≤ sys.osInner f f :=
  sys.refl_pos f hf

/-- Expansion of `⟨a•f + b•g, a•f + b•g⟩_OS`. -/
theorem osInner_lincomb_self (a b : Rat) (f g : V) :
    sys.osInner (RatVecSpace.add (RatVecSpace.smul a f) (RatVecSpace.smul b g))
                (RatVecSpace.add (RatVecSpace.smul a f) (RatVecSpace.smul b g)) =
    a * a * sys.osInner f f + 2 * a * b * sys.osInner f g + b * b * sys.osInner g g := by
  rw [sys.osInner_add_left, sys.osInner_add_right, sys.osInner_add_right]
  rw [sys.osInner_smul_left, sys.osInner_smul_right]
  rw [sys.osInner_smul_left, sys.osInner_smul_right]
  rw [sys.osInner_smul_left, sys.osInner_smul_right]
  rw [sys.osInner_smul_left, sys.osInner_smul_right]
  rw [sys.osInner_symm g f]
  grind

/-- **Osterwalder–Schrader Cauchy–Schwarz Inequality**:
    follows solely from reflection positivity on `Vpos`, with no square roots required. -/
theorem os_cauchy_schwarz {f g : V} (hf : sys.Vpos.mem f) (hg : sys.Vpos.mem g) :
    sys.osInner f g * sys.osInner f g ≤ sys.osInner f f * sys.osInner g g := by
  have hgg : 0 ≤ sys.osInner g g := sys.osInner_nonneg hg
  by_cases hzero : sys.osInner g g = 0
  · -- If ⟨g, g⟩ = 0, then ⟨f, g⟩ must also be 0
    have hfg : sys.osInner f g = 0 := by
      apply Classical.byContradiction
      intro hne
      let t : Rat := -(sys.osInner f f + 1) / (2 * sys.osInner f g)
      have hmem : sys.Vpos.mem (RatVecSpace.add (RatVecSpace.smul 1 f) (RatVecSpace.smul t g)) :=
        sys.Vpos.add_mem (sys.Vpos.smul_mem 1 hf) (sys.Vpos.smul_mem t hg)
      have hnn := sys.osInner_nonneg hmem
      rw [sys.osInner_lincomb_self, hzero] at hnn
      have h2ne : 2 * sys.osInner f g ≠ 0 := by grind
      have ht : t * (2 * sys.osInner f g) = -(sys.osInner f f + 1) :=
        Rat.div_mul_cancel h2ne
      have h2t : 2 * 1 * t * sys.osInner f g = -(sys.osInner f f + 1) := by
        calc 2 * 1 * t * sys.osInner f g = t * (2 * sys.osInner f g) := by grind
          _ = -(sys.osInner f f + 1) := ht
      grind
    rw [hfg, hzero]
    grind
  · -- If ⟨g, g⟩ > 0, evaluate ⟨⟨g,g⟩•f + (-⟨f,g⟩)•g, ·⟩ ≥ 0
    have hgg_pos : 0 < sys.osInner g g := by grind
    let a : Rat := sys.osInner g g
    let b : Rat := -sys.osInner f g
    have hmem : sys.Vpos.mem (RatVecSpace.add (RatVecSpace.smul a f) (RatVecSpace.smul b g)) :=
      sys.Vpos.add_mem (sys.Vpos.smul_mem a hf) (sys.Vpos.smul_mem b hg)
    have hnn := sys.osInner_nonneg hmem
    rw [sys.osInner_lincomb_self] at hnn
    have hfact : a * (sys.osInner f f * sys.osInner g g - sys.osInner f g * sys.osInner f g) =
                 a * a * sys.osInner f f + 2 * a * b * sys.osInner f g + b * b * sys.osInner g g := by
      dsimp [a, b]
      grind
    rw [← hfact] at hnn
    apply Classical.byContradiction
    intro hlt
    have hneg : sys.osInner f f * sys.osInner g g - sys.osInner f g * sys.osInner f g < 0 := by grind
    have hprod_neg : a * (sys.osInner f f * sys.osInner g g - sys.osInner f g * sys.osInner f g) < 0 := by
      have hp := Rat.mul_pos hgg_pos (show 0 < -(sys.osInner f f * sys.osInner g g - sys.osInner f g * sys.osInner f g) by grind)
      grind
    grind

/-!
  ### OS Null Space and Quotient Pre-Hilbert Space `H_OS = V_+ / N`
-/

/-- Elements of the positive-time subspace `V_+`. -/
abbrev VposElem := { f : V // sys.Vpos.mem f }

/-- The OS null space `N := { f ∈ V_+ | ⟨f, f⟩_OS = 0 }`. -/
def OSNull (f : sys.VposElem) : Prop := sys.osInner f.1 f.1 = 0

/-- `N` coincides with the radical of `⟨·, ·⟩_OS` on `V_+`. -/
theorem osNull_iff_radical (f : sys.VposElem) :
    sys.OSNull f ↔ ∀ g : sys.VposElem, sys.osInner f.1 g.1 = 0 := by
  constructor
  · intro hf g
    have hcs := sys.os_cauchy_schwarz f.2 g.2
    rw [hf] at hcs
    have hsq : sys.osInner f.1 g.1 * sys.osInner f.1 g.1 ≤ 0 := by grind
    have hnn : 0 ≤ sys.osInner f.1 g.1 * sys.osInner f.1 g.1 := by
      cases Rat.le_total (a := 0) (b := sys.osInner f.1 g.1) with
      | inl h => exact Rat.mul_nonneg h h
      | inr h =>
        have h' : 0 ≤ -sys.osInner f.1 g.1 := by grind
        have hp := Rat.mul_nonneg h' h'
        grind
    have hsq0 : sys.osInner f.1 g.1 * sys.osInner f.1 g.1 = 0 := by grind
    apply Classical.byContradiction
    intro hne
    cases Rat.le_total (a := 0) (b := sys.osInner f.1 g.1) with
    | inl h =>
      have hp : 0 < sys.osInner f.1 g.1 := by grind
      have hpos := Rat.mul_pos hp hp
      grind
    | inr h =>
      have hp : 0 < -sys.osInner f.1 g.1 := by grind
      have hpos := Rat.mul_pos hp hp
      grind
  · intro hrad
    exact hrad f

/-- `N` is a genuine linear subspace of `V_+`. -/
theorem osNull_zero : sys.OSNull ⟨RatVecSpace.zero, sys.Vpos.zero_mem⟩ :=
  sys.osInner_zero_left RatVecSpace.zero

theorem osNull_add {f g : sys.VposElem} (hf : sys.OSNull f) (hg : sys.OSNull g) :
    sys.OSNull ⟨RatVecSpace.add f.1 g.1, sys.Vpos.add_mem f.2 g.2⟩ := by
  unfold OSNull
  rw [sys.osInner_add_left, sys.osInner_add_right, sys.osInner_add_right]
  have hfg : sys.osInner f.1 g.1 = 0 := (sys.osNull_iff_radical f).mp hf g
  have hgf : sys.osInner g.1 f.1 = 0 := by rw [sys.osInner_symm]; exact hfg
  rw [hf, hg, hfg, hgf]
  grind

theorem osNull_smul (a : Rat) {f : sys.VposElem} (hf : sys.OSNull f) :
    sys.OSNull ⟨RatVecSpace.smul a f.1, sys.Vpos.smul_mem a f.2⟩ := by
  unfold OSNull
  rw [sys.osInner_smul_left, sys.osInner_smul_right, hf]
  grind

theorem osNull_neg {f : sys.VposElem} (hf : sys.OSNull f) :
    sys.OSNull ⟨RatVecSpace.neg f.1, sys.Vpos.neg_mem f.2⟩ := by
  unfold OSNull
  rw [sys.osInner_neg_left, sys.osInner_symm, sys.osInner_neg_left, hf]
  grind

/-- Equivalence relation modulo the OS null space: `f ~ g ↔ f - g ∈ N`. -/
def osEquiv (f g : sys.VposElem) : Prop :=
  sys.OSNull ⟨RatVecSpace.sub f.1 g.1, sys.Vpos.sub_mem f.2 g.2⟩

theorem osEquiv_refl (f : sys.VposElem) : sys.osEquiv f f := by
  dsimp only [osEquiv, OSNull]
  rw [RatVecSpace.sub_self, sys.osInner_zero_left]

theorem osEquiv_symm {f g : sys.VposElem} (h : sys.osEquiv f g) : sys.osEquiv g f := by
  dsimp only [osEquiv, OSNull] at *
  have hsub : RatVecSpace.sub g.1 f.1 = RatVecSpace.neg (RatVecSpace.sub f.1 g.1) :=
    RatVecSpace.sub_eq_neg_sub g.1 f.1
  rw [hsub]
  exact sys.osNull_neg (f := ⟨RatVecSpace.sub f.1 g.1, sys.Vpos.sub_mem f.2 g.2⟩) h

theorem osEquiv_trans {f g k : sys.VposElem} (h1 : sys.osEquiv f g) (h2 : sys.osEquiv g k) :
    sys.osEquiv f k := by
  dsimp only [osEquiv, OSNull] at *
  have hsub : RatVecSpace.sub f.1 k.1 = RatVecSpace.add (RatVecSpace.sub f.1 g.1) (RatVecSpace.sub g.1 k.1) :=
    (RatVecSpace.sub_add_sub f.1 g.1 k.1).symm
  rw [hsub]
  exact sys.osNull_add
    (f := ⟨RatVecSpace.sub f.1 g.1, sys.Vpos.sub_mem f.2 g.2⟩)
    (g := ⟨RatVecSpace.sub g.1 k.1, sys.Vpos.sub_mem g.2 k.2⟩) h1 h2

def osSetoid : Setoid sys.VposElem where
  r := sys.osEquiv
  iseqv := ⟨sys.osEquiv_refl, sys.osEquiv_symm, sys.osEquiv_trans⟩

/-- The reconstructed Osterwalder–Schrader pre-Hilbert space `H_OS := V_+ / N`. -/
def OSHilbert : Type u := Quotient sys.osSetoid

/-- Canonical projection `V_+ → H_OS`. -/
def toOSHilbert (f : sys.VposElem) : sys.OSHilbert := Quotient.mk sys.osSetoid f

def osZero : sys.OSHilbert := sys.toOSHilbert ⟨RatVecSpace.zero, sys.Vpos.zero_mem⟩

def osAdd : sys.OSHilbert → sys.OSHilbert → sys.OSHilbert :=
  Quotient.lift₂
    (fun f g => sys.toOSHilbert ⟨RatVecSpace.add f.1 g.1, sys.Vpos.add_mem f.2 g.2⟩)
    (fun f1 g1 f2 g2 hf hg => by
      apply Quotient.sound
      change sys.osEquiv _ _
      dsimp only [osEquiv, OSNull] at *
      have hsub : RatVecSpace.sub (RatVecSpace.add f1.1 g1.1) (RatVecSpace.add f2.1 g2.1) =
                  RatVecSpace.add (RatVecSpace.sub f1.1 f2.1) (RatVecSpace.sub g1.1 g2.1) :=
        RatVecSpace.add_sub_add f1.1 g1.1 f2.1 g2.1
      rw [hsub]
      exact sys.osNull_add
        (f := ⟨RatVecSpace.sub f1.1 f2.1, sys.Vpos.sub_mem f1.2 f2.2⟩)
        (g := ⟨RatVecSpace.sub g1.1 g2.1, sys.Vpos.sub_mem g1.2 g2.2⟩) hf hg)

def osNeg : sys.OSHilbert → sys.OSHilbert :=
  Quotient.lift
    (fun f => sys.toOSHilbert ⟨RatVecSpace.neg f.1, sys.Vpos.neg_mem f.2⟩)
    (fun f1 f2 hf => by
      apply Quotient.sound
      change sys.osEquiv _ _
      dsimp only [osEquiv, OSNull] at *
      have hsub : RatVecSpace.sub (RatVecSpace.neg f1.1) (RatVecSpace.neg f2.1) =
                  RatVecSpace.neg (RatVecSpace.sub f1.1 f2.1) := by
        rw [RatVecSpace.neg_eq_neg_one_smul f1.1, RatVecSpace.neg_eq_neg_one_smul f2.1,
            RatVecSpace.smul_sub, ← RatVecSpace.neg_eq_neg_one_smul]
      rw [hsub]
      exact sys.osNull_neg (f := ⟨RatVecSpace.sub f1.1 f2.1, sys.Vpos.sub_mem f1.2 f2.2⟩) hf)

def osSmul (a : Rat) : sys.OSHilbert → sys.OSHilbert :=
  Quotient.lift
    (fun f => sys.toOSHilbert ⟨RatVecSpace.smul a f.1, sys.Vpos.smul_mem a f.2⟩)
    (fun f1 f2 hf => by
      apply Quotient.sound
      change sys.osEquiv _ _
      dsimp only [osEquiv, OSNull] at *
      rw [RatVecSpace.smul_sub]
      exact sys.osNull_smul a (f := ⟨RatVecSpace.sub f1.1 f2.1, sys.Vpos.sub_mem f1.2 f2.2⟩) hf)

/-- The reconstructed inner product on `H_OS = V_+ / N`. -/
def osHilbertInner : sys.OSHilbert → sys.OSHilbert → Rat :=
  Quotient.lift₂
    (fun f g => sys.osInner f.1 g.1)
    (fun f1 g1 f2 g2 hf hg => by
      have h1 : sys.osInner (RatVecSpace.sub f1.1 f2.1) g1.1 = 0 :=
        (sys.osNull_iff_radical ⟨RatVecSpace.sub f1.1 f2.1, sys.Vpos.sub_mem f1.2 f2.2⟩).mp hf g1
      have h2 : sys.osInner (RatVecSpace.sub g1.1 g2.1) f2.1 = 0 :=
        (sys.osNull_iff_radical ⟨RatVecSpace.sub g1.1 g2.1, sys.Vpos.sub_mem g1.2 g2.2⟩).mp hg f2
      rw [sys.osInner_sub_left] at h1
      rw [sys.osInner_sub_left, sys.osInner_symm g1.1 f2.1, sys.osInner_symm g2.1 f2.1] at h2
      grind)

theorem osHilbertInner_symm (x y : sys.OSHilbert) :
    sys.osHilbertInner x y = sys.osHilbertInner y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro f g
  exact sys.osInner_symm f.1 g.1

theorem osHilbertInner_nonneg (x : sys.OSHilbert) :
    0 ≤ sys.osHilbertInner x x := by
  refine Quotient.inductionOn x ?_
  intro f
  exact sys.osInner_nonneg f.2

theorem osHilbertInner_cauchy_schwarz (x y : sys.OSHilbert) :
    sys.osHilbertInner x y * sys.osHilbertInner x y ≤
    sys.osHilbertInner x x * sys.osHilbertInner y y := by
  refine Quotient.inductionOn₂ x y ?_
  intro f g
  exact sys.os_cauchy_schwarz f.2 g.2

/-- **Strict Positive-Definiteness of the Reconstructed OS Inner Product**:
    `⟨x, x⟩_{H_OS} = 0 ↔ x = 0`. -/
theorem osHilbertInner_eq_zero_iff (x : sys.OSHilbert) :
    sys.osHilbertInner x x = 0 ↔ x = sys.osZero := by
  refine Quotient.inductionOn x ?_
  intro f
  constructor
  · intro h0
    apply Quotient.sound
    change sys.osEquiv f ⟨RatVecSpace.zero, sys.Vpos.zero_mem⟩
    dsimp only [osEquiv, OSNull]
    have hsub : RatVecSpace.sub f.1 RatVecSpace.zero = f.1 := by
      unfold RatVecSpace.sub
      have hnz : RatVecSpace.neg (RatVecSpace.zero : V) = RatVecSpace.zero := by
        rw [RatVecSpace.neg_eq_neg_one_smul, RatVecSpace.smul_zero]
      rw [hnz, RatVecSpace.add_zero]
    rw [hsub]
    exact h0
  · intro hq
    have heq : sys.osEquiv f ⟨RatVecSpace.zero, sys.Vpos.zero_mem⟩ := Quotient.exact hq
    dsimp only [osEquiv, OSNull] at heq
    have hsub : RatVecSpace.sub f.1 RatVecSpace.zero = f.1 := by
      unfold RatVecSpace.sub
      have hnz : RatVecSpace.neg (RatVecSpace.zero : V) = RatVecSpace.zero := by
        rw [RatVecSpace.neg_eq_neg_one_smul, RatVecSpace.smul_zero]
      rw [hnz, RatVecSpace.add_zero]
    rw [hsub] at heq
    exact heq

/-!
  ### Euclidean Time-Translation Operator and Exponential Clustering (Jaffe–Witten §5, eq. (2))
-/

/-- A Euclidean time-translation (transfer) operator on `OSSystem V`:
    preserves `Vpos` and is `Θ`-symmetric (`S(Θ(T f), g) = S(Θ f, T g)`). -/
structure OSTransferOp where
  T : LinMap V V
  preserves_Vpos : ∀ {f : V}, sys.Vpos.mem f → sys.Vpos.mem (T.toFun f)
  theta_symmetric : ∀ {f g : V}, sys.Vpos.mem f → sys.Vpos.mem g →
    sys.S.eval (sys.theta.toFun (T.toFun f)) g = sys.S.eval (sys.theta.toFun f) (T.toFun g)

/-- `Θ`-symmetry alone guarantees that `T` preserves the OS null space `N`. -/
theorem transfer_preserves_null (op : sys.OSTransferOp) {f : sys.VposElem} (hf : sys.OSNull f) :
    sys.OSNull ⟨op.T.toFun f.1, op.preserves_Vpos f.2⟩ := by
  unfold OSNull
  have hsym : sys.osInner (op.T.toFun f.1) (op.T.toFun f.1) =
              sys.osInner f.1 (op.T.toFun (op.T.toFun f.1)) :=
    op.theta_symmetric f.2 (op.preserves_Vpos f.2)
  rw [hsym]
  exact (sys.osNull_iff_radical f).mp hf ⟨op.T.toFun (op.T.toFun f.1), op.preserves_Vpos (op.preserves_Vpos f.2)⟩

/-- Induced transfer operator on the reconstructed pre-Hilbert space `H_OS`. -/
def osTransfer (op : sys.OSTransferOp) : sys.OSHilbert → sys.OSHilbert :=
  Quotient.lift
    (fun f => sys.toOSHilbert ⟨op.T.toFun f.1, op.preserves_Vpos f.2⟩)
    (fun f1 f2 hf => by
      apply Quotient.sound
      change sys.osEquiv _ _
      dsimp only [osEquiv, OSNull] at *
      rw [← op.T.map_sub]
      exact sys.transfer_preserves_null op (f := ⟨RatVecSpace.sub f1.1 f2.1, sys.Vpos.sub_mem f1.2 f2.2⟩) hf)

/-- The induced transfer operator on `H_OS` is symmetric. -/
theorem osTransfer_symm (op : sys.OSTransferOp) (x y : sys.OSHilbert) :
    sys.osHilbertInner (sys.osTransfer op x) y = sys.osHilbertInner x (sys.osTransfer op y) := by
  refine Quotient.inductionOn₂ x y ?_
  intro f g
  exact op.theta_symmetric f.2 g.2

/-- Iterated transfer operator `T^n`. -/
def iterTransfer (op : sys.OSTransferOp) : Nat → sys.OSHilbert → sys.OSHilbert
  | 0, x => x
  | n + 1, x => sys.osTransfer op (iterTransfer op n x)

/-- Rational exponentiation `r^n`. -/
def ratPow (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * ratPow r n

theorem ratPow_nonneg {r : Rat} (hr : 0 ≤ r) : ∀ n : Nat, 0 ≤ ratPow r n
  | 0 => by unfold ratPow; decide
  | n + 1 => Rat.mul_nonneg hr (ratPow_nonneg hr n)

/-- Discrete spectral gap contraction on a `T`-invariant orthogonal-to-vacuum subspace `W`:
    `‖T v‖² ≤ r² ‖v‖²` implies `‖T^n v‖² ≤ r^{2n} ‖v‖²` for all `n`. -/
theorem iterTransfer_norm_decay (op : sys.OSTransferOp)
    (W : sys.OSHilbert → Prop) (r : Rat) (hr : 0 ≤ r)
    (hinv : ∀ v, W v → W (sys.osTransfer op v))
    (hgap : ∀ v, W v → sys.osHilbertInner (sys.osTransfer op v) (sys.osTransfer op v) ≤
                       (r * r) * sys.osHilbertInner v v) :
    ∀ (n : Nat) (v : sys.OSHilbert), W v →
      W (sys.iterTransfer op n v) ∧
      sys.osHilbertInner (sys.iterTransfer op n v) (sys.iterTransfer op n v) ≤
      (ratPow r n * ratPow r n) * sys.osHilbertInner v v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    refine ⟨hv, ?_⟩
    simp [iterTransfer, ratPow]
  | succ n ih =>
    intro v hv
    rcases ih v hv with ⟨hWn, hbound⟩
    refine ⟨hinv _ hWn, ?_⟩
    have hstep := hgap (sys.iterTransfer op n v) hWn
    have hrr : 0 ≤ r * r := Rat.mul_nonneg hr hr
    have hmul := Rat.mul_le_mul_of_nonneg_left hbound hrr
    have heq : (r * r) * ((ratPow r n * ratPow r n) * sys.osHilbertInner v v) =
               (ratPow r (n + 1) * ratPow r (n + 1)) * sys.osHilbertInner v v := by
      simp [ratPow]
      grind
    rw [heq] at hmul
    exact Rat.le_trans hstep hmul

/-- **Exponential Clustering Theorem (Jaffe–Witten §5, eq. (2)) — Squared Form**:
    under a spectral gap contraction factor `0 ≤ r < 1` on `W = Ω^⊥`,
    two-point correlations decay exponentially:
    `⟨u, T^n v⟩² ≤ r^{2n} ⟨u, u⟩ ⟨v, v⟩`. -/
theorem exponential_clustering_sq (op : sys.OSTransferOp)
    (W : sys.OSHilbert → Prop) (r : Rat) (hr : 0 ≤ r)
    (hinv : ∀ v, W v → W (sys.osTransfer op v))
    (hgap : ∀ v, W v → sys.osHilbertInner (sys.osTransfer op v) (sys.osTransfer op v) ≤
                       (r * r) * sys.osHilbertInner v v)
    (u v : sys.OSHilbert) (hv : W v) (n : Nat) :
    sys.osHilbertInner u (sys.iterTransfer op n v) * sys.osHilbertInner u (sys.iterTransfer op n v) ≤
    (ratPow r n * ratPow r n) * (sys.osHilbertInner u u * sys.osHilbertInner v v) := by
  have hcs := sys.osHilbertInner_cauchy_schwarz u (sys.iterTransfer op n v)
  have hdec := (sys.iterTransfer_norm_decay op W r hr hinv hgap n v hv).2
  have huu : 0 ≤ sys.osHilbertInner u u := sys.osHilbertInner_nonneg u
  have hmul := Rat.mul_le_mul_of_nonneg_left hdec huu
  have hrearr : sys.osHilbertInner u u * ((ratPow r n * ratPow r n) * sys.osHilbertInner v v) =
                (ratPow r n * ratPow r n) * (sys.osHilbertInner u u * sys.osHilbertInner v v) := by
    grind
  rw [hrearr] at hmul
  exact Rat.le_trans hcs hmul

/-- **Exponential Clustering Theorem — Normalized Absolute-Value Form**:
    for unit-bounded states (`‖u‖² ≤ 1`, `‖v‖² ≤ 1`) with `v ∈ Ω^⊥`,
    `|⟨u, T^n v⟩| ≤ r^n`. -/
theorem exponential_clustering_normalized (op : sys.OSTransferOp)
    (W : sys.OSHilbert → Prop) (r : Rat) (hr : 0 ≤ r)
    (hinv : ∀ v, W v → W (sys.osTransfer op v))
    (hgap : ∀ v, W v → sys.osHilbertInner (sys.osTransfer op v) (sys.osTransfer op v) ≤
                       (r * r) * sys.osHilbertInner v v)
    (u v : sys.OSHilbert) (hv : W v)
    (hu1 : sys.osHilbertInner u u ≤ 1) (hv1 : sys.osHilbertInner v v ≤ 1) (n : Nat) :
    Rat.abs (sys.osHilbertInner u (sys.iterTransfer op n v)) ≤ ratPow r n := by
  have hsq := sys.exponential_clustering_sq op W r hr hinv hgap u v hv n
  have huu : 0 ≤ sys.osHilbertInner u u := sys.osHilbertInner_nonneg u
  have hvv : 0 ≤ sys.osHilbertInner v v := sys.osHilbertInner_nonneg v
  have huv1 : sys.osHilbertInner u u * sys.osHilbertInner v v ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hv1 huu
    grind
  have hrn : 0 ≤ ratPow r n := ratPow_nonneg hr n
  have hrn2 : 0 ≤ ratPow r n * ratPow r n := Rat.mul_nonneg hrn hrn
  have hbound : sys.osHilbertInner u (sys.iterTransfer op n v) *
                sys.osHilbertInner u (sys.iterTransfer op n v) ≤
                ratPow r n * ratPow r n := by
    have h2 := Rat.mul_le_mul_of_nonneg_left huv1 hrn2
    grind
  -- Over Rat: x^2 ≤ B^2 with B ≥ 0 implies |x| ≤ B
  let x := sys.osHilbertInner u (sys.iterTransfer op n v)
  let B := ratPow r n
  have hdiff : 0 ≤ (B - Rat.abs x) * (B + Rat.abs x) := by
    have habs_sq : Rat.abs x * Rat.abs x = x * x := by
      unfold Rat.abs
      split <;> grind
    have hfact : (B - Rat.abs x) * (B + Rat.abs x) = B * B - Rat.abs x * Rat.abs x := by grind
    rw [hfact, habs_sq]
    grind
  have habs_nn : 0 ≤ Rat.abs x := by
    unfold Rat.abs
    split <;> grind
  apply Classical.byContradiction
  intro hgt
  have hlt : B < Rat.abs x := by grind
  have hpos1 : 0 < Rat.abs x - B := by grind
  have hpos2 : 0 < B + Rat.abs x := by grind
  have hprod := Rat.mul_pos hpos1 hpos2
  have hneg : (B - Rat.abs x) * (B + Rat.abs x) = -((Rat.abs x - B) * (B + Rat.abs x)) := by grind
  grind

end OSSystem

end YMNative
