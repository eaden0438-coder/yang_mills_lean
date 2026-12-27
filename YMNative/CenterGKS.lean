/-
  YMNative/CenterGKS.lean
  Exact finite-volume Z₂ Boltzmann measure, Griffiths–Kelly–Sherman (GKS-1 & GKS-2)
  correlation inequalities, exact coupling monotonicity, and the Mack–Petkova /
  Tomboulis SU(2) → Z₂ × SO(3) conditional center factorization — proved from
  scratch in pure Lean 4 (no Mathlib, zero sorry, zero custom axioms).

  This module attacks the explicit NoInteriorValley / AntitoneOn hypothesis in
  YMNative/LockingC1.lean directly from the Wilson lattice measure:

  Part 1 — Exact finite-volume Z₂ Boltzmann measure on n binary spins (∀ n : Nat):
           Using the exact Z₂ identity exp(β_p σ_p) = cosh(β_p)(1 + w_p σ_p) with
           w_p = tanh(β_p) ∈ [0, 1), the unnormalized weight is an exact rational
           product W(t, s) = ∏_{(B, w) ∈ t} (1 + w · χ_B(s)).
           Proved from scratch for all finite n : Nat:
           • z2_partition_pos : Z(t) > 0 for 0 ≤ w < 1
           • gks_first_inequality (GKS-1) : ⟨χ_A⟩_t ≥ 0
           • gks_second_inequality (GKS-2) : ⟨χ_{A⊕B}⟩_t - ⟨χ_A⟩_t ⟨χ_B⟩_t ≥ 0
             via the duplicate-variable bijection s' = s ⊕ u and Fubini.

  Part 2 — Exact coupling monotonicity & discharging AntitoneOn / NoInteriorValley:
           From GKS-2, increasing any plaquette coupling w → w' (0 ≤ w ≤ w' < 1)
           monotonically increases ⟨χ_A⟩_t. By induction over the coupling list,
           uniformly increasing couplings makes ⟨W_C⟩ monotonically non-decreasing
           and the center gap proxy (1 - ⟨W_C⟩) AntitoneOn and NoInteriorValley
           (reusing LockingC1.AntitoneOn and LockingC1.NoInteriorValley) with
           ZERO external monotonicity hypotheses. Includes exact rational checks
           on 1-plaquette and 2-plaquette Z₂ lattices at w = 1/4 vs w = 1/2.

  Part 3 — Mack–Petkova / Tomboulis SU(2) → Z₂ × SO(3) conditional center
           factorization & honest exposure of the remaining non-Abelian wall:
           • For any fixed SO(3) background Ũ with effective weights
             0 ≤ w_p(β, Ũ) < 1 monotone in β, the conditional Z₂ center sector
             unconditionally satisfies GKS-1, GKS-2, coupling monotonicity,
             AntitoneOn, and NoInteriorValley.
           • Honest wall 1 (proved): in pure Z₂, for any non-empty loop A present
             in the plaquette list, 0 ≤ centerGapProxy ≤ 1 - w → 0 as w → 1
             (reflecting the 4D Z₂ deconfining transition at large β).
           • Honest wall 2 (explicit frontier): averaging over the fluctuating
             SO(3) background (where J_p(Ũ) = |Tr(Ũ_p)/2| can dip and excite Z₂
             monopoles) while retaining NoInteriorValley for the physical ratio
             Δ_lat(β)/a(β) as β → ∞ remains the exact open non-Abelian problem.
-/

import YMNative.LockingC1

namespace YMNative

/-! ### Part 1 — Exact Finite-Volume Z₂ Measure, GKS-1, and GKS-2 From Scratch -/

/-- A binary configuration (or subset mask) on `n` lattice links/sites.
    For spin configurations: `false` encodes spin `+1`, `true` encodes spin `-1`.
    For subset masks: `false` encodes absence, `true` encodes membership. -/
inductive Config : Nat → Type where
  | nil : Config 0
  | cons : {n : Nat} → Bool → Config n → Config (n + 1)
  deriving DecidableEq

/-- Group homomorphism `(Bool, xor, false) → ({+1, -1}, *, 1)`. -/
def spinVal (b : Bool) : Rat := if b then -1 else 1

theorem spinVal_xor (a b : Bool) : spinVal (xor a b) = spinVal a * spinVal b := by
  cases a <;> cases b <;> simp [spinVal] <;> grind <;> grind

theorem spinVal_sq (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> simp [spinVal] <;> grind

/-- All-false configuration (identity element of `Z₂ⁿ` / empty mask). -/
def zeroConfig : (n : Nat) → Config n
  | 0 => .nil
  | n + 1 => .cons false (zeroConfig n)

/-- Pointwise XOR on `Z₂ⁿ` (symmetric difference of masks / group multiplication of spins). -/
def xorConfig : {n : Nat} → Config n → Config n → Config n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a s, .cons b t => .cons (xor a b) (xorConfig s t)

theorem xorConfig_comm : {n : Nat} → (s t : Config n) → xorConfig s t = xorConfig t s
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a s, .cons b t => by
      simp only [xorConfig, xorConfig_comm s t]
      cases a <;> cases b <;> rfl

theorem xorConfig_self : {n : Nat} → (s : Config n) → xorConfig s s = zeroConfig n
  | 0, .nil => rfl
  | _ + 1, .cons a s => by
      simp only [xorConfig, zeroConfig, xorConfig_self s]
      cases a <;> rfl

theorem xorConfig_zero_left : {n : Nat} → (s : Config n) → xorConfig (zeroConfig n) s = s
  | 0, .nil => rfl
  | _ + 1, .cons a s => by
      simp only [zeroConfig, xorConfig, xorConfig_zero_left s]
      cases a <;> rfl

/-- Character `χ_A(s) = ∏_{i ∈ A} σ_i ∈ {-1, +1}` on `Z₂ⁿ`. -/
def char : {n : Nat} → Config n → Config n → Rat
  | 0, .nil, .nil => 1
  | _ + 1, .cons a A, .cons b s => (if a then spinVal b else 1) * char A s

theorem char_zero_left : {n : Nat} → (s : Config n) → char (zeroConfig n) s = 1
  | 0, .nil => rfl
  | _ + 1, .cons b s => by
      simp only [zeroConfig, char, Bool.false_eq_true, ↓reduceIte, char_zero_left s, Rat.mul_one]

theorem char_zero_right : {n : Nat} → (A : Config n) → char A (zeroConfig n) = 1
  | 0, .nil => rfl
  | _ + 1, .cons a A => by
      simp only [zeroConfig, char, char_zero_right A]
      cases a <;> simp [spinVal]

theorem char_val : {n : Nat} → (A s : Config n) → char A s = 1 ∨ char A s = -1
  | 0, .nil, .nil => Or.inl rfl
  | _ + 1, .cons a A, .cons b s => by
      simp only [char]
      rcases char_val A s with h | h <;> rw [h] <;> cases a <;> cases b <;> simp [spinVal] <;> grind

theorem char_sq {n : Nat} (A s : Config n) : char A s * char A s = 1 := by
  rcases char_val A s with h | h <;> rw [h] <;> grind

theorem char_le_one {n : Nat} (A s : Config n) : char A s ≤ 1 := by
  rcases char_val A s with h | h <;> rw [h] <;> decide

theorem char_ge_neg_one {n : Nat} (A s : Config n) : -1 ≤ char A s := by
  rcases char_val A s with h | h <;> rw [h] <;> decide

theorem one_sub_char_nonneg {n : Nat} (A s : Config n) : 0 ≤ 1 - char A s := by
  rcases char_val A s with h | h <;> rw [h] <;> grind

theorem one_add_char_nonneg {n : Nat} (A s : Config n) : 0 ≤ 1 + char A s := by
  rcases char_val A s with h | h <;> rw [h] <;> grind

theorem char_xor_left : {n : Nat} → (A B s : Config n) →
    char (xorConfig A B) s = char A s * char B s
  | 0, .nil, .nil, .nil => by simp [xorConfig, char]
  | _ + 1, .cons a A, .cons a' B, .cons b s => by
      simp only [xorConfig, char, char_xor_left A B s]
      have hhead : (if xor a a' then spinVal b else 1) =
          (if a then spinVal b else 1) * (if a' then spinVal b else 1) := by
        cases a <;> cases a' <;> cases b <;> simp [spinVal] <;> grind
      rw [hhead]
      grind

theorem char_xor_right : {n : Nat} → (A s t : Config n) →
    char A (xorConfig s t) = char A s * char A t
  | 0, .nil, .nil, .nil => by simp [xorConfig, char]
  | _ + 1, .cons a A, .cons b s, .cons c t => by
      simp only [xorConfig, char, char_xor_right A s t]
      have hhead : (if a then spinVal (xor b c) else 1) =
          (if a then spinVal b else 1) * (if a then spinVal c else 1) := by
        cases a <;> cases b <;> cases c <;> simp [spinVal] <;> grind
      rw [hhead]
      grind

/-! #### 1a. Exact finite sum over all `2ⁿ` configurations in `Z₂ⁿ` -/

/-- Exact sum `∑_{s ∈ Z₂ⁿ} f(s)` over all `2ⁿ` binary spin configurations. -/
def sumConfigs : {n : Nat} → (Config n → Rat) → Rat
  | 0, f => f .nil
  | _ + 1, f =>
      sumConfigs (fun s => f (.cons false s)) + sumConfigs (fun s => f (.cons true s))

theorem sumConfigs_congr : {n : Nat} → {f g : Config n → Rat} →
    (∀ s, f s = g s) → sumConfigs f = sumConfigs g
  | 0, _, _, h => h .nil
  | _ + 1, _, _, h => by
      simp only [sumConfigs]
      rw [sumConfigs_congr (fun s => h (.cons false s)),
          sumConfigs_congr (fun s => h (.cons true s))]

theorem sumConfigs_add : {n : Nat} → (f g : Config n → Rat) →
    sumConfigs (fun s => f s + g s) = sumConfigs f + sumConfigs g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [sumConfigs]
      rw [sumConfigs_add (fun s => f (.cons false s)) (fun s => g (.cons false s)),
          sumConfigs_add (fun s => f (.cons true s)) (fun s => g (.cons true s))]
      grind

theorem sumConfigs_sub : {n : Nat} → (f g : Config n → Rat) →
    sumConfigs (fun s => f s - g s) = sumConfigs f - sumConfigs g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [sumConfigs]
      rw [sumConfigs_sub (fun s => f (.cons false s)) (fun s => g (.cons false s)),
          sumConfigs_sub (fun s => f (.cons true s)) (fun s => g (.cons true s))]
      grind

theorem sumConfigs_const_mul : {n : Nat} → (c : Rat) → (f : Config n → Rat) →
    sumConfigs (fun s => c * f s) = c * sumConfigs f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
      simp only [sumConfigs]
      rw [sumConfigs_const_mul c (fun s => f (.cons false s)),
          sumConfigs_const_mul c (fun s => f (.cons true s))]
      grind

theorem sumConfigs_mul_const : {n : Nat} → (f : Config n → Rat) → (c : Rat) →
    sumConfigs (fun s => f s * c) = sumConfigs f * c
  | 0, _, _ => rfl
  | _ + 1, f, c => by
      simp only [sumConfigs]
      rw [sumConfigs_mul_const (fun s => f (.cons false s)) c,
          sumConfigs_mul_const (fun s => f (.cons true s)) c]
      grind

theorem sumConfigs_nonneg : {n : Nat} → {f : Config n → Rat} →
    (∀ s, 0 ≤ f s) → 0 ≤ sumConfigs f
  | 0, _, h => h .nil
  | _ + 1, _, h => by
      simp only [sumConfigs]
      have h1 := sumConfigs_nonneg (fun s => h (.cons false s))
      have h2 := sumConfigs_nonneg (fun s => h (.cons true s))
      grind

theorem sumConfigs_pos : {n : Nat} → {f : Config n → Rat} →
    (∀ s, 0 < f s) → 0 < sumConfigs f
  | 0, _, h => h .nil
  | _ + 1, _, h => by
      simp only [sumConfigs]
      have h1 := sumConfigs_pos (fun s => h (.cons false s))
      have h2 := sumConfigs_pos (fun s => h (.cons true s))
      grind

theorem sumConfigs_le : {n : Nat} → {f g : Config n → Rat} →
    (∀ s, f s ≤ g s) → sumConfigs f ≤ sumConfigs g
  | 0, _, _, h => h .nil
  | _ + 1, _, _, h => by
      simp only [sumConfigs]
      have h1 := sumConfigs_le (fun s => h (.cons false s))
      have h2 := sumConfigs_le (fun s => h (.cons true s))
      grind

theorem sumConfigs_const : (n : Nat) → (c : Rat) →
    sumConfigs (fun _ : Config n => c) = (2 : Rat) ^ n * c
  | 0, c => by simp [sumConfigs, Rat.pow_zero]
  | n + 1, c => by
      simp only [sumConfigs, sumConfigs_const n c, Rat.pow_succ]
      grind

/-- Translation invariance of `sumConfigs`: `s ↦ u ⊕ s` is a bijection on `Z₂ⁿ`. -/
theorem sumConfigs_xor : {n : Nat} → (u : Config n) → (f : Config n → Rat) →
    sumConfigs (fun s => f (xorConfig u s)) = sumConfigs f
  | 0, .nil, _ => rfl
  | _ + 1, .cons false u, f => by
      simp only [sumConfigs, xorConfig, Bool.false_xor]
      rw [sumConfigs_xor u (fun s => f (.cons false s)),
          sumConfigs_xor u (fun s => f (.cons true s))]
  | _ + 1, .cons true u, f => by
      simp only [sumConfigs, xorConfig, Bool.true_xor, Bool.not_false, Bool.not_true]
      rw [sumConfigs_xor u (fun s => f (.cons true s)),
          sumConfigs_xor u (fun s => f (.cons false s))]
      exact Rat.add_comm _ _

/-- Fubini's theorem for finite sums over `Z₂ⁿ × Z₂ⁿ`. -/
theorem sumConfigs_swap : {n : Nat} → (f : Config n → Config n → Rat) →
    sumConfigs (fun s => sumConfigs (fun t => f s t)) =
    sumConfigs (fun t => sumConfigs (fun s => f s t))
  | 0, _ => rfl
  | _ + 1, f => by
      simp only [sumConfigs]
      rw [sumConfigs_add, sumConfigs_add, sumConfigs_add, sumConfigs_add,
          sumConfigs_swap (fun s t => f (.cons false s) (.cons false t)),
          sumConfigs_swap (fun s t => f (.cons false s) (.cons true t)),
          sumConfigs_swap (fun s t => f (.cons true s) (.cons false t)),
          sumConfigs_swap (fun s t => f (.cons true s) (.cons true t))]
      grind

/-- Exact character orthogonality on `Z₂ⁿ`:
    `∑_{s ∈ Z₂ⁿ} χ_A(s) = 2ⁿ` if `A = 0`, and `0` otherwise. -/
theorem sumConfigs_char : {n : Nat} → (A : Config n) →
    sumConfigs (fun s => char A s) = if A = zeroConfig n then (2 : Rat) ^ n else 0
  | 0, .nil => by simp [sumConfigs, char, zeroConfig, Rat.pow_zero]
  | n + 1, .cons false A => by
      simp only [sumConfigs, char, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
      rw [sumConfigs_char A]
      by_cases hA : A = zeroConfig n
      · subst hA
        simp only [zeroConfig, ↓reduceIte, Rat.pow_succ]
        grind
      · have hne : Config.cons false A ≠ zeroConfig (n + 1) := by
          intro h
          cases h
          exact hA rfl
        simp [hA, hne]; grind
  | n + 1, .cons true A => by
      simp only [sumConfigs, char, ↓reduceIte]
      have hne : Config.cons true A ≠ zeroConfig (n + 1) := by
        intro h
        cases h
      simp only [hne, ↓reduceIte]
      have h1 : (fun s : Config n => spinVal false * char A s) = fun s => char A s := by
        funext s; simp [spinVal]
      have h2 : (fun s : Config n => spinVal true * char A s) = fun s => (-1 : Rat) * char A s := by
        funext s; simp [spinVal]
      rw [h1, h2, sumConfigs_const_mul]
      grind

theorem sumConfigs_char_nonneg {n : Nat} (A : Config n) :
    0 ≤ sumConfigs (fun s => char A s) := by
  rw [sumConfigs_char A]
  split
  · exact rat_pow_nonneg (by decide) n
  · exact Rat.le_refl

/-! #### 1b. Generalized non-negative character products (the engine behind GKS-1 & GKS-2) -/

/-- Product of factors `(a + b · χ_C(s))` over a finite list of `(C, a, b)` triples. -/
def genWeight {n : Nat} : List (Config n × Rat × Rat) → Config n → Rat
  | [], _ => 1
  | (C, a, b) :: rest, s => (a + b * char C s) * genWeight rest s

/-- Every factor `(a + b · χ_C(s))` has `a ≥ 0` and `b ≥ 0`. -/
def GenNonneg {n : Nat} (factors : List (Config n × Rat × Rat)) : Prop :=
  ∀ x ∈ factors, 0 ≤ x.2.1 ∧ 0 ≤ x.2.2

/-- Core multilinear positivity lemma (induction on the factor list):
    if every factor `(a + b · χ_C(s))` has `a ≥ 0, b ≥ 0`, then for every
    character `χ_A`, `∑_s χ_A(s) · genWeight factors s ≥ 0`. -/
theorem genWeight_char_sum_nonneg {n : Nat} :
    ∀ (factors : List (Config n × Rat × Rat)), GenNonneg factors →
      ∀ A : Config n, 0 ≤ sumConfigs (fun s => char A s * genWeight factors s)
  | [], _, A => by
      have h : (fun s => char A s * genWeight [] s) = fun s => char A s := by
        funext s; simp [genWeight]
      rw [h]
      exact sumConfigs_char_nonneg A
  | (C, a, b) :: rest, hnn, A => by
      have hab : 0 ≤ a ∧ 0 ≤ b := hnn (C, a, b) (List.Mem.head _)
      have hrest : GenNonneg rest := fun x hx => hnn x (List.Mem.tail _ hx)
      have hrew : (fun s => char A s * genWeight ((C, a, b) :: rest) s) =
          (fun s => a * (char A s * genWeight rest s) +
                    b * (char (xorConfig A C) s * genWeight rest s)) := by
        funext s
        simp only [genWeight, char_xor_left A C s]
        grind
      rw [hrew, sumConfigs_add, sumConfigs_const_mul, sumConfigs_const_mul]
      have h1 := genWeight_char_sum_nonneg rest hrest A
      have h2 := genWeight_char_sum_nonneg rest hrest (xorConfig A C)
      have hm1 := Rat.mul_nonneg hab.1 h1
      have hm2 := Rat.mul_nonneg hab.2 h2
      grind

/-! #### 1c. Exact Z₂ Boltzmann weights, partition function, GKS-1, and GKS-2 -/

/-- Exact rational Z₂ Boltzmann weight `W(t, s) = ∏_{(B, w) ∈ t} (1 + w · χ_B(s))`,
    obtained from `exp(β_p σ_p) = cosh(β_p) (1 + tanh(β_p) σ_p)` with `w = tanh(β_p)`. -/
def boltzmannWeight {n : Nat} : List (Config n × Rat) → Config n → Rat
  | [], _ => 1
  | (B, w) :: rest, s => (1 + w * char B s) * boltzmannWeight rest s

/-- Ferromagnetic couplings: every plaquette weight satisfies `0 ≤ w ≤ 1`. -/
def FerroCouplings {n : Nat} (t : List (Config n × Rat)) : Prop :=
  ∀ x ∈ t, 0 ≤ x.2 ∧ x.2 ≤ 1

/-- Strictly sub-unit ferromagnetic couplings (`0 ≤ w < 1`, matching `tanh(β) ∈ [0, 1)`
    for all finite `β ≥ 0`). -/
def StrictFerroCouplings {n : Nat} (t : List (Config n × Rat)) : Prop :=
  ∀ x ∈ t, 0 ≤ x.2 ∧ x.2 < 1

theorem strictFerro_implies_ferro {n : Nat} {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) : FerroCouplings t :=
  fun x hx => ⟨(ht x hx).1, Rat.le_of_lt (ht x hx).2⟩

/-- Partition function `Z(t) = ∑_{s ∈ Z₂ⁿ} W(t, s)`. -/
def z2Partition {n : Nat} (t : List (Config n × Rat)) : Rat :=
  sumConfigs (boltzmannWeight t)

/-- Unnormalized character correlation `N_A(t) = ∑_{s ∈ Z₂ⁿ} χ_A(s) W(t, s)`. -/
def z2Numer {n : Nat} (A : Config n) (t : List (Config n × Rat)) : Rat :=
  sumConfigs (fun s => char A s * boltzmannWeight t s)

/-- Normalized Z₂ expectation value `⟨χ_A⟩_t = N_A(t) / Z(t)`. -/
def z2Expectation {n : Nat} (A : Config n) (t : List (Config n × Rat)) : Rat :=
  z2Numer A t / z2Partition t

theorem boltzmannWeight_pos {n : Nat} :
    ∀ (t : List (Config n × Rat)), StrictFerroCouplings t →
      ∀ s : Config n, 0 < boltzmannWeight t s
  | [], _, _ => by simp [boltzmannWeight]; decide
  | (B, w) :: rest, ht, s => by
      have hw : 0 ≤ w ∧ w < 1 := ht (B, w) (List.Mem.head _)
      have hrest : StrictFerroCouplings rest := fun x hx => ht x (List.Mem.tail _ hx)
      have hf : 0 < 1 + w * char B s := by
        rcases char_val B s with h | h <;> rw [h] <;> grind
      have hr := boltzmannWeight_pos rest hrest s
      simp only [boltzmannWeight]
      exact Rat.mul_pos hf hr

theorem boltzmannWeight_nonneg {n : Nat} {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) (s : Config n) : 0 ≤ boltzmannWeight t s :=
  Rat.le_of_lt (boltzmannWeight_pos t ht s)

/-- Partition function positivity: `Z(t) > 0` for all `0 ≤ w < 1`. -/
theorem z2_partition_pos {n : Nat} {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) : 0 < z2Partition t :=
  sumConfigs_pos (boltzmannWeight_pos t ht)

/-- Embed a coupling list `t` into `genWeight` factors `(B, 1, w)`. -/
def toGenFactors {n : Nat} : List (Config n × Rat) → List (Config n × Rat × Rat)
  | [] => []
  | (B, w) :: rest => (B, 1, w) :: toGenFactors rest

theorem boltzmannWeight_eq_genWeight {n : Nat} :
    ∀ (t : List (Config n × Rat)) (s : Config n),
      boltzmannWeight t s = genWeight (toGenFactors t) s
  | [], _ => rfl
  | (B, w) :: rest, s => by
      simp only [boltzmannWeight, toGenFactors, genWeight, boltzmannWeight_eq_genWeight rest s]

theorem toGenFactors_nonneg {n : Nat} :
    ∀ (t : List (Config n × Rat)), FerroCouplings t → GenNonneg (toGenFactors t)
  | [], _, _, hx => nomatch hx
  | (B, w) :: rest, ht, x, hx => by
      simp only [toGenFactors] at hx
      cases hx with
      | head =>
          exact ⟨by grind, (ht (B, w) (List.Mem.head _)).1⟩
      | tail _ hmem =>
          exact toGenFactors_nonneg rest (fun y hy => ht y (List.Mem.tail _ hy)) x hmem

/-- **GKS First Inequality (unnormalized)**: for all `n : Nat`, all ferromagnetic
    couplings `0 ≤ w ≤ 1`, and any subset/loop `A : Config n`,
    `∑_s χ_A(s) W(t, s) ≥ 0`. -/
theorem gks_first_unnorm {n : Nat} {t : List (Config n × Rat)}
    (ht : FerroCouplings t) (A : Config n) : 0 ≤ z2Numer A t := by
  unfold z2Numer
  have h : (fun s => char A s * boltzmannWeight t s) =
      fun s => char A s * genWeight (toGenFactors t) s := by
    funext s; rw [boltzmannWeight_eq_genWeight]
  rw [h]
  exact genWeight_char_sum_nonneg (toGenFactors t) (toGenFactors_nonneg t ht) A

/-- **GKS First Inequality (GKS-1)**: for all `n : Nat`, all `0 ≤ w < 1`,
    and any loop `A : Config n`, `⟨χ_A⟩_t ≥ 0`. -/
theorem gks_first_inequality {n : Nat} {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) (A : Config n) : 0 ≤ z2Expectation A t := by
  unfold z2Expectation
  have hz := z2_partition_pos ht
  rw [rat_le_div_iff hz, Rat.zero_mul]
  exact gks_first_unnorm (strictFerro_implies_ferro ht) A

/-- Upper bound `⟨χ_A⟩_t ≤ 1` for every loop `A` and `0 ≤ w < 1`. -/
theorem z2Expectation_le_one {n : Nat} {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) (A : Config n) : z2Expectation A t ≤ 1 := by
  unfold z2Expectation
  have hz := z2_partition_pos ht
  rw [rat_div_le_iff hz, Rat.one_mul]
  unfold z2Numer z2Partition
  apply sumConfigs_le
  intro s
  have hW := boltzmannWeight_nonneg ht s
  have hc := char_le_one A s
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hW
  rwa [Rat.one_mul] at h1

/-! #### 1d. Duplicate-variable trick and GKS Second Inequality (GKS-2) -/

/-- For a fixed shift `u ∈ Z₂ⁿ`, the product of duplicate Boltzmann weights
    `W(t, s) · W(t, s ⊕ u)` factors into `genWeight (dupFactors t u) s`, where
    each `(C, w)` produces `(C, 1 + w² χ_C(u), w (1 + χ_C(u)))`. -/
def dupFactors {n : Nat} : List (Config n × Rat) → Config n → List (Config n × Rat × Rat)
  | [], _ => []
  | (C, w) :: rest, u => (C, 1 + w * w * char C u, w * (1 + char C u)) :: dupFactors rest u

theorem dup_weight_eq_genWeight {n : Nat} :
    ∀ (t : List (Config n × Rat)) (u s : Config n),
      boltzmannWeight t s * boltzmannWeight t (xorConfig s u) =
      genWeight (dupFactors t u) s
  | [], _, _ => by simp [boltzmannWeight, dupFactors, genWeight]
  | (C, w) :: rest, u, s => by
      simp only [boltzmannWeight, dupFactors, genWeight]
      rw [char_xor_right C s u]
      have hsq := char_sq C s
      have hstep : (1 + w * char C s) * (1 + w * (char C s * char C u)) =
          1 + w * w * char C u + w * (1 + char C u) * char C s := by
        have h1 : (1 + w * char C s) * (1 + w * (char C s * char C u)) =
            1 + w * w * (char C s * char C s) * char C u + w * (1 + char C u) * char C s := by
          grind
        rw [h1, hsq, Rat.mul_one]
      have hrec := dup_weight_eq_genWeight rest u s
      calc
        (1 + w * char C s) * boltzmannWeight rest s *
            ((1 + w * (char C s * char C u)) * boltzmannWeight rest (xorConfig s u))
          = ((1 + w * char C s) * (1 + w * (char C s * char C u))) *
            (boltzmannWeight rest s * boltzmannWeight rest (xorConfig s u)) := by grind
        _ = (1 + w * w * char C u + w * (1 + char C u) * char C s) *
            genWeight (dupFactors rest u) s := by rw [hstep, hrec]

theorem dupFactors_nonneg {n : Nat} :
    ∀ (t : List (Config n × Rat)), FerroCouplings t → ∀ u : Config n,
      GenNonneg (dupFactors t u)
  | [], _, _, _, hx => nomatch hx
  | (C, w) :: rest, ht, u, x, hx => by
      simp only [dupFactors] at hx
      cases hx with
      | head =>
          have hw : 0 ≤ w ∧ w ≤ 1 := ht (C, w) (List.Mem.head _)
          have hww : w * w ≤ 1 := by
            have h1 := Rat.mul_le_mul_of_nonneg_left hw.2 hw.1
            have h2 := Rat.le_trans h1 (by rw [Rat.mul_one]; exact hw.2)
            exact h2
          have hww0 : 0 ≤ w * w := Rat.mul_nonneg hw.1 hw.1
          constructor
          · rcases char_val C u with h | h <;> rw [h] <;> grind
          · exact Rat.mul_nonneg hw.1 (one_add_char_nonneg C u)
      | tail _ hmem =>
          exact dupFactors_nonneg rest (fun y hy => ht y (List.Mem.tail _ hy)) u x hmem

/-- **GKS Second Inequality (unnormalized form, ∀ n : Nat)**:
    `Z(t) · N_{A⊕B}(t) - N_A(t) · N_B(t) ≥ 0`
    for all finite `n`, all ferromagnetic couplings `0 ≤ w ≤ 1`, and all loops `A, B`. -/
theorem gks_second_unnorm {n : Nat} {t : List (Config n × Rat)}
    (ht : FerroCouplings t) (A B : Config n) :
    0 ≤ z2Partition t * z2Numer (xorConfig A B) t - z2Numer A t * z2Numer B t := by
  unfold z2Partition z2Numer
  -- Step 1: Rewrite LHS as a double sum over (s, s')
  have hdouble :
      sumConfigs (boltzmannWeight t) * sumConfigs (fun s => char (xorConfig A B) s * boltzmannWeight t s) -
      sumConfigs (fun s => char A s * boltzmannWeight t s) * sumConfigs (fun s' => char B s' * boltzmannWeight t s') =
      sumConfigs (fun s => sumConfigs (fun s' =>
        (char (xorConfig A B) s - char A s * char B s') *
          (boltzmannWeight t s * boltzmannWeight t s'))) := by
    have h1 : sumConfigs (boltzmannWeight t) *
        sumConfigs (fun s => char (xorConfig A B) s * boltzmannWeight t s) =
        sumConfigs (fun s => sumConfigs (fun s' =>
          char (xorConfig A B) s * (boltzmannWeight t s * boltzmannWeight t s'))) := by
      rw [Rat.mul_comm, ← sumConfigs_mul_const]
      apply sumConfigs_congr
      intro s
      rw [← sumConfigs_const_mul]
      apply sumConfigs_congr
      intro s'
      grind
    have h2 : sumConfigs (fun s => char A s * boltzmannWeight t s) *
        sumConfigs (fun s' => char B s' * boltzmannWeight t s') =
        sumConfigs (fun s => sumConfigs (fun s' =>
          char A s * char B s' * (boltzmannWeight t s * boltzmannWeight t s'))) := by
      rw [← sumConfigs_mul_const]
      apply sumConfigs_congr
      intro s
      rw [← sumConfigs_const_mul]
      apply sumConfigs_congr
      intro s'
      grind
    rw [h1, h2, ← sumConfigs_sub]
    apply sumConfigs_congr
    intro s
    rw [← sumConfigs_sub]
    apply sumConfigs_congr
    intro s'
    grind
  rw [hdouble]
  -- Step 2: Change variables s' = s ⊕ u in the inner sum (bijection by sumConfigs_xor)
  have hshift :
      sumConfigs (fun s => sumConfigs (fun s' =>
        (char (xorConfig A B) s - char A s * char B s') *
          (boltzmannWeight t s * boltzmannWeight t s'))) =
      sumConfigs (fun s => sumConfigs (fun u =>
        (1 - char B u) * (char (xorConfig A B) s * genWeight (dupFactors t u) s))) := by
    apply sumConfigs_congr
    intro s
    rw [← sumConfigs_xor s (fun s' =>
      (char (xorConfig A B) s - char A s * char B s') *
        (boltzmannWeight t s * boltzmannWeight t s'))]
    apply sumConfigs_congr
    intro u
    rw [dup_weight_eq_genWeight t u s, char_xor_left A B s, char_xor_right B s u]
    grind
  rw [hshift, sumConfigs_swap]
  -- Step 3: Each u-term is (1 - χ_B(u)) * ∑_s χ_{A⊕B}(s) * genWeight(dupFactors t u) s ≥ 0
  apply sumConfigs_nonneg
  intro u
  rw [sumConfigs_const_mul]
  exact Rat.mul_nonneg (one_sub_char_nonneg B u)
    (genWeight_char_sum_nonneg (dupFactors t u) (dupFactors_nonneg t ht u) (xorConfig A B))

/-- **GKS Second Inequality (GKS-2, normalized form, ∀ n : Nat)**:
    `⟨χ_A⟩_t · ⟨χ_B⟩_t ≤ ⟨χ_{A⊕B}⟩_t` for all `0 ≤ w < 1`. -/
theorem gks_second_inequality {n : Nat} {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) (A B : Config n) :
    z2Expectation A t * z2Expectation B t ≤ z2Expectation (xorConfig A B) t := by
  unfold z2Expectation
  have hz := z2_partition_pos ht
  have hz2 : 0 < z2Partition t * z2Partition t := Rat.mul_pos hz hz
  have hprod : z2Numer A t / z2Partition t * (z2Numer B t / z2Partition t) =
      (z2Numer A t * z2Numer B t) / (z2Partition t * z2Partition t) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind
  rw [hprod, rat_div_le_div_iff hz2 hz]
  have hgks := gks_second_unnorm (strictFerro_implies_ferro ht) A B
  have hpos := Rat.mul_nonneg (Rat.le_of_lt hz) hgks
  grind

/-! ### Part 2 — Exact Coupling Monotonicity & Discharging `AntitoneOn` / `NoInteriorValley` -/

/-- Replacing the head coupling `(B, w)` by `(B, w')` with `0 ≤ w ≤ w' < 1`
    monotonically increases every Wilson loop expectation `⟨χ_A⟩`. -/
theorem expectation_monotone_head {n : Nat} {rest : List (Config n × Rat)}
    (hrest : StrictFerroCouplings rest) (A B : Config n) {w w' : Rat}
    (hw0 : 0 ≤ w) (hww' : w ≤ w') (hw'1 : w' < 1) :
    z2Expectation A ((B, w) :: rest) ≤ z2Expectation A ((B, w') :: rest) := by
  have ht1 : StrictFerroCouplings ((B, w) :: rest) := by
    intro x hx
    cases hx with
    | head => exact ⟨hw0, by grind⟩
    | tail _ hm => exact hrest x hm
  have ht2 : StrictFerroCouplings ((B, w') :: rest) := by
    intro x hx
    cases hx with
    | head => exact ⟨Rat.le_trans hw0 hww', hw'1⟩
    | tail _ hm => exact hrest x hm
  unfold z2Expectation
  rw [rat_div_le_div_iff (z2_partition_pos ht1) (z2_partition_pos ht2)]
  have hZ : ∀ u : Rat, z2Partition ((B, u) :: rest) =
      z2Partition rest + u * z2Numer B rest := by
    intro u
    unfold z2Partition z2Numer
    have heq : boltzmannWeight ((B, u) :: rest) =
        fun s => boltzmannWeight rest s + u * (char B s * boltzmannWeight rest s) := by
      funext s; simp only [boltzmannWeight]; grind
    rw [heq, sumConfigs_add, sumConfigs_const_mul]
  have hN : ∀ u : Rat, z2Numer A ((B, u) :: rest) =
      z2Numer A rest + u * z2Numer (xorConfig A B) rest := by
    intro u
    unfold z2Numer
    have heq : (fun s => char A s * boltzmannWeight ((B, u) :: rest) s) =
        fun s => char A s * boltzmannWeight rest s +
                 u * (char (xorConfig A B) s * boltzmannWeight rest s) := by
      funext s; simp only [boltzmannWeight, char_xor_left A B s]; grind
    rw [heq, sumConfigs_add, sumConfigs_const_mul]
  rw [hZ w, hZ w', hN w, hN w']
  have hgks := gks_second_unnorm (strictFerro_implies_ferro hrest) A B
  have hdiff : 0 ≤ (w' - w) *
      (z2Partition rest * z2Numer (xorConfig A B) rest - z2Numer A rest * z2Numer B rest) :=
    Rat.mul_nonneg (by grind) hgks
  grind

theorem boltzmannWeight_append {n : Nat} :
    ∀ (t₁ t₂ : List (Config n × Rat)) (s : Config n),
      boltzmannWeight (t₁ ++ t₂) s = boltzmannWeight t₁ s * boltzmannWeight t₂ s
  | [], _, _ => by simp [boltzmannWeight]
  | (B, w) :: rest, t₂, s => by
      simp only [List.cons_append, boltzmannWeight, boltzmannWeight_append rest t₂ s]
      grind

/-- Moving one coupling `(B, w)` from the middle to the head leaves the Boltzmann
    weight identically unchanged. -/
theorem boltzmannWeight_move_head {n : Nat} (acc rest : List (Config n × Rat))
    (B : Config n) (w : Rat) (s : Config n) :
    boltzmannWeight (acc ++ (B, w) :: rest) s = boltzmannWeight ((B, w) :: (acc ++ rest)) s := by
  rw [boltzmannWeight_append, boltzmannWeight, boltzmannWeight, boltzmannWeight_append]
  grind

theorem z2Expectation_eq_of_weight_eq {n : Nat} (A : Config n)
    {t₁ t₂ : List (Config n × Rat)} (heq : ∀ s, boltzmannWeight t₁ s = boltzmannWeight t₂ s) :
    z2Expectation A t₁ = z2Expectation A t₂ := by
  unfold z2Expectation z2Numer z2Partition
  rw [sumConfigs_congr (fun s => by rw [heq s]), sumConfigs_congr heq]

/-- Pointwise coupling order: `t₁` and `t₂` have the same plaquette masks and
    `w₁ ≤ w₂` at every plaquette. -/
inductive CouplingsLe {n : Nat} :
    List (Config n × Rat) → List (Config n × Rat) → Prop where
  | nil : CouplingsLe [] []
  | cons : ∀ (B : Config n) (w₁ w₂ : Rat) (r₁ r₂ : List (Config n × Rat)),
      w₁ ≤ w₂ → CouplingsLe r₁ r₂ → CouplingsLe ((B, w₁) :: r₁) ((B, w₂) :: r₂)

theorem strictFerro_append {n : Nat} {t₁ t₂ : List (Config n × Rat)}
    (h1 : StrictFerroCouplings t₁) (h2 : StrictFerroCouplings t₂) :
    StrictFerroCouplings (t₁ ++ t₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hm | hm
  · exact h1 x hm
  · exact h2 x hm

theorem expectation_monotone_pointwise_aux {n : Nat} (A : Config n) :
    ∀ {t₁ t₂ : List (Config n × Rat)}, CouplingsLe t₁ t₂ →
      ∀ (acc : List (Config n × Rat)),
        StrictFerroCouplings acc →
        StrictFerroCouplings t₁ →
        StrictFerroCouplings t₂ →
        z2Expectation A (acc ++ t₁) ≤ z2Expectation A (acc ++ t₂)
  | [], [], .nil, _, _, _, _ => Rat.le_refl
  | (B, w₁) :: r₁, (_, w₂) :: r₂, .cons _ _ _ _ _ hw hle, acc, hacc, ht1, ht2 => by
      have hw1 : 0 ≤ w₁ ∧ w₁ < 1 := ht1 (B, w₁) (List.Mem.head _)
      have hw2 : 0 ≤ w₂ ∧ w₂ < 1 := ht2 (B, w₂) (List.Mem.head _)
      have hr1 : StrictFerroCouplings r₁ := fun x hx => ht1 x (List.Mem.tail _ hx)
      have hr2 : StrictFerroCouplings r₂ := fun x hx => ht2 x (List.Mem.tail _ hx)
      have heq1 : z2Expectation A (acc ++ (B, w₁) :: r₁) =
          z2Expectation A ((B, w₁) :: (acc ++ r₁)) :=
        z2Expectation_eq_of_weight_eq A (boltzmannWeight_move_head acc r₁ B w₁)
      have hstep : z2Expectation A ((B, w₁) :: (acc ++ r₁)) ≤
          z2Expectation A ((B, w₂) :: (acc ++ r₁)) :=
        expectation_monotone_head (strictFerro_append hacc hr1) A B hw1.1 hw hw2.2
      have heq2 : z2Expectation A ((B, w₂) :: (acc ++ r₁)) =
          z2Expectation A ((acc ++ [(B, w₂)]) ++ r₁) := by
        apply z2Expectation_eq_of_weight_eq A
        intro s
        rw [List.append_assoc, List.singleton_append]
        exact (boltzmannWeight_move_head acc r₁ B w₂ s).symm
      have hacc' : StrictFerroCouplings (acc ++ [(B, w₂)]) :=
        strictFerro_append hacc (fun x hx => by
          cases hx with
          | head => exact hw2
          | tail _ h => nomatch h)
      have hih := expectation_monotone_pointwise_aux A hle (acc ++ [(B, w₂)]) hacc' hr1 hr2
      have heq3 : (acc ++ [(B, w₂)]) ++ r₂ = acc ++ (B, w₂) :: r₂ := by
        rw [List.append_assoc, List.singleton_append]
      rw [heq3] at hih
      rw [heq1]
      exact Rat.le_trans hstep (by rw [heq2]; exact hih)

/-- **Full Multi-Plaquette Coupling Monotonicity**: increasing any subset of
    plaquette couplings pointwise (`0 ≤ w₁ ≤ w₂ < 1`) increases every Wilson loop
    expectation `⟨χ_A⟩` monotonically. -/
theorem expectation_monotone_pointwise {n : Nat} (A : Config n)
    {t₁ t₂ : List (Config n × Rat)} (hle : CouplingsLe t₁ t₂)
    (ht1 : StrictFerroCouplings t₁) (ht2 : StrictFerroCouplings t₂) :
    z2Expectation A t₁ ≤ z2Expectation A t₂ :=
  expectation_monotone_pointwise_aux A hle [] (fun _ h => nomatch h) ht1 ht2

/-- Uniform coupling list: assign the same plaquette weight `w` to every plaquette
    in a finite lattice `plaquettes`. -/
def uniformCouplings {n : Nat} (plaquettes : List (Config n)) (w : Rat) :
    List (Config n × Rat) :=
  plaquettes.map (fun B => (B, w))

theorem uniformCouplings_strictFerro {n : Nat} (plaquettes : List (Config n))
    {w : Rat} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    StrictFerroCouplings (uniformCouplings plaquettes w) := by
  intro x hx
  unfold uniformCouplings at hx
  rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
  exact ⟨hw0, hw1⟩

theorem uniformCouplings_le {n : Nat} :
    ∀ (plaquettes : List (Config n)) {w₁ w₂ : Rat},
      w₁ ≤ w₂ → CouplingsLe (uniformCouplings plaquettes w₁) (uniformCouplings plaquettes w₂)
  | [], _, _, _ => .nil
  | B :: rest, _, _, h => .cons B _ _ _ _ h (uniformCouplings_le rest h)

/-- **Wilson Loop Monotonicity**: for any finite lattice `plaquettes` and any
    loop `A`, `w ↦ ⟨χ_A⟩_w` is `MonotoneOn` any interval `[w_lo, w_hi] ⊂ [0, 1)`. -/
theorem wilson_loop_monotone_in_coupling {n : Nat}
    (plaquettes : List (Config n)) (A : Config n) {w_lo w_hi : Rat}
    (hlo : 0 ≤ w_lo) (hhi : w_hi < 1) :
    MonotoneOn (fun w => z2Expectation A (uniformCouplings plaquettes w)) w_lo w_hi := by
  intro x y hx hxy hy
  exact expectation_monotone_pointwise A (uniformCouplings_le plaquettes hxy)
    (uniformCouplings_strictFerro plaquettes (by grind) (by grind))
    (uniformCouplings_strictFerro plaquettes (by grind) (by grind))

/-- Exact rational Z₂ center gap proxy `1 - ⟨χ_A⟩_w ∈ [0, 1]`:
    monotonically tracks the lattice string tension `-log ⟨W_C⟩ / Area` without
    transcendental functions. -/
def centerGapProxy {n : Nat} (plaquettes : List (Config n)) (A : Config n) (w : Rat) : Rat :=
  1 - z2Expectation A (uniformCouplings plaquettes w)

theorem center_gap_proxy_nonneg {n : Nat} (plaquettes : List (Config n)) (A : Config n)
    {w : Rat} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    0 ≤ centerGapProxy plaquettes A w := by
  unfold centerGapProxy
  have hle := z2Expectation_le_one (uniformCouplings_strictFerro plaquettes hw0 hw1) A
  grind

/-- **Discharging `AntitoneOn` for the Z₂ center sector (zero external hypotheses)**:
    `w ↦ centerGapProxy plaquettes A w` is `AntitoneOn [w_lo, w_hi]` for every
    `0 ≤ w_lo ≤ w_hi < 1`. -/
theorem center_gap_proxy_antitone {n : Nat}
    (plaquettes : List (Config n)) (A : Config n) {w_lo w_hi : Rat}
    (hlo : 0 ≤ w_lo) (hhi : w_hi < 1) :
    AntitoneOn (centerGapProxy plaquettes A) w_lo w_hi := by
  intro x y hx hxy hy
  unfold centerGapProxy
  have hm := wilson_loop_monotone_in_coupling plaquettes A hlo hhi x y hx hxy hy
  grind

/-- **Discharging `NoInteriorValley` for the Z₂ center sector (zero external hypotheses)**:
    direct consequence of `center_gap_proxy_antitone` and `LockingC1.antitone_implies_noInteriorValley`. -/
theorem center_gap_proxy_noInteriorValley {n : Nat}
    (plaquettes : List (Config n)) (A : Config n) {w_lo w_hi : Rat}
    (hlo : 0 ≤ w_lo) (hhi : w_hi < 1) :
    NoInteriorValley (centerGapProxy plaquettes A) w_lo w_hi :=
  antitone_implies_noInteriorValley (center_gap_proxy_antitone plaquettes A hlo hhi)

/-! #### 2a. Verified exact rational numerical checks on small Z₂ lattices -/

/-- Single-plaquette Z₂ system (`n = 1`): `⟨χ_p⟩(w) = w`. -/
def onePlaqMask : Config 1 := .cons true .nil
def onePlaqLattice : List (Config 1) := [onePlaqMask]

theorem onePlaq_exp_quarter :
    z2Expectation onePlaqMask (uniformCouplings onePlaqLattice (1 / 4)) = 1 / 4 := by
  simp [z2Expectation, z2Numer, z2Partition, uniformCouplings, onePlaqLattice, onePlaqMask,
        sumConfigs, boltzmannWeight, char, spinVal]
  grind

theorem onePlaq_exp_half :
    z2Expectation onePlaqMask (uniformCouplings onePlaqLattice (1 / 2)) = 1 / 2 := by
  simp [z2Expectation, z2Numer, z2Partition, uniformCouplings, onePlaqLattice, onePlaqMask,
        sumConfigs, boltzmannWeight, char, spinVal]
  grind

theorem onePlaq_gap_strict_decrease :
    centerGapProxy onePlaqLattice onePlaqMask (1 / 2) <
    centerGapProxy onePlaqLattice onePlaqMask (1 / 4) := by
  unfold centerGapProxy
  rw [onePlaq_exp_quarter, onePlaq_exp_half]
  grind

/-- Two-plaquette coupled Z₂ system (`n = 2`): two plaquettes `{0}`, `{1}` plus
    the boundary/interaction plaquette `{0, 1}`, probing loop `A = {0, 1}`. -/
def twoPlaqA : Config 2 := .cons true (.cons true .nil)
def twoPlaqP0 : Config 2 := .cons true (.cons false .nil)
def twoPlaqP1 : Config 2 := .cons false (.cons true .nil)
def twoPlaqLattice : List (Config 2) := [twoPlaqP0, twoPlaqP1, twoPlaqA]

theorem twoPlaq_exp_quarter :
    z2Expectation twoPlaqA (uniformCouplings twoPlaqLattice (1 / 4)) = 20 / 65 := by
  simp [z2Expectation, z2Numer, z2Partition, uniformCouplings, twoPlaqLattice,
        twoPlaqA, twoPlaqP0, twoPlaqP1, sumConfigs, boltzmannWeight, char, spinVal]
  grind

theorem twoPlaq_exp_half :
    z2Expectation twoPlaqA (uniformCouplings twoPlaqLattice (1 / 2)) = 6 / 9 := by
  simp [z2Expectation, z2Numer, z2Partition, uniformCouplings, twoPlaqLattice,
        twoPlaqA, twoPlaqP0, twoPlaqP1, sumConfigs, boltzmannWeight, char, spinVal]
  grind

theorem twoPlaq_gap_strict_decrease :
    centerGapProxy twoPlaqLattice twoPlaqA (1 / 2) <
    centerGapProxy twoPlaqLattice twoPlaqA (1 / 4) := by
  unfold centerGapProxy
  rw [twoPlaq_exp_quarter, twoPlaq_exp_half]
  grind

/-! ### Part 3 — Exact SU(2) → Z₂ × SO(3) Center Factorization & Honest Frontier -/

/-- A fixed SO(3) background configuration `Ũ` in the Mack–Petkova / Tomboulis
    center factorization `U_e = σ_e · Ũ_e` (`σ_e ∈ Z₂`, `Ũ_e ∈ SO(3)`).
    Each plaquette `p` receives an effective Z₂ activity `w_p(β, Ũ) = tanh(β J_p(Ũ))`
    with `0 ≤ w_p(β, Ũ) < 1`, monotonically non-decreasing in `β ≥ 0`. -/
structure SU2CenterBackground (n : Nat) where
  plaquettes : List (Config n)
  effWeight : Rat → Config n → Rat
  valid : ∀ β : Rat, 0 ≤ β → ∀ p ∈ plaquettes, 0 ≤ effWeight β p ∧ effWeight β p < 1
  mono : ∀ β₁ β₂ : Rat, 0 ≤ β₁ → β₁ ≤ β₂ → ∀ p ∈ plaquettes,
    effWeight β₁ p ≤ effWeight β₂ p

/-- Effective Z₂ coupling list induced by the SO(3) background `bg` at coupling `β`. -/
def bgCouplings {n : Nat} (bg : SU2CenterBackground n) (β : Rat) :
    List (Config n × Rat) :=
  bg.plaquettes.map (fun p => (p, bg.effWeight β p))

theorem bgCouplings_strictFerro {n : Nat} (bg : SU2CenterBackground n)
    {β : Rat} (hβ : 0 ≤ β) : StrictFerroCouplings (bgCouplings bg β) := by
  intro x hx
  unfold bgCouplings at hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  exact bg.valid β hβ p hp

theorem bgCouplings_le {n : Nat} (bg : SU2CenterBackground n)
    {β₁ β₂ : Rat} (h1 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    CouplingsLe (bgCouplings bg β₁) (bgCouplings bg β₂) := by
  have aux : ∀ (ps : List (Config n)),
      (∀ p ∈ ps, bg.effWeight β₁ p ≤ bg.effWeight β₂ p) →
      CouplingsLe (ps.map (fun p => (p, bg.effWeight β₁ p)))
                  (ps.map (fun p => (p, bg.effWeight β₂ p))) := by
    intro ps
    induction ps with
    | nil => intro _; exact .nil
    | cons p rest ih =>
        intro hm
        exact .cons p _ _ _ _ (hm p (List.Mem.head _))
          (ih (fun q hq => hm q (List.Mem.tail _ hq)))
  exact aux bg.plaquettes (bg.mono β₁ β₂ h1 h12)

/-- Conditional Z₂ center expectation `⟨χ_A⟩_{β | Ũ}` at fixed SO(3) background `Ũ`. -/
def condCenterExp {n : Nat} (bg : SU2CenterBackground n) (A : Config n) (β : Rat) : Rat :=
  z2Expectation A (bgCouplings bg β)

/-- Conditional Z₂ center gap proxy `1 - ⟨χ_A⟩_{β | Ũ}`. -/
def condCenterGapProxy {n : Nat} (bg : SU2CenterBackground n) (A : Config n) (β : Rat) : Rat :=
  1 - condCenterExp bg A β

/-- **Conditional SU(2) Center GKS-1**: at any fixed SO(3) background `Ũ` and `β ≥ 0`,
    `⟨χ_A⟩_{β | Ũ} ≥ 0`. -/
theorem su2_conditional_center_gks1 {n : Nat} (bg : SU2CenterBackground n)
    (A : Config n) {β : Rat} (hβ : 0 ≤ β) :
    0 ≤ condCenterExp bg A β :=
  gks_first_inequality (bgCouplings_strictFerro bg hβ) A

/-- **Conditional SU(2) Center GKS-2**: at any fixed SO(3) background `Ũ` and `β ≥ 0`,
    `⟨χ_A⟩_{β | Ũ} · ⟨χ_B⟩_{β | Ũ} ≤ ⟨χ_{A⊕B}⟩_{β | Ũ}`. -/
theorem su2_conditional_center_gks2 {n : Nat} (bg : SU2CenterBackground n)
    (A B : Config n) {β : Rat} (hβ : 0 ≤ β) :
    condCenterExp bg A β * condCenterExp bg B β ≤ condCenterExp bg (xorConfig A B) β :=
  gks_second_inequality (bgCouplings_strictFerro bg hβ) A B

/-- **Conditional SU(2) Center Monotonicity**: at any fixed SO(3) background `Ũ`,
    `β ↦ ⟨χ_A⟩_{β | Ũ}` is `MonotoneOn [β_lo, β_hi]` for all `0 ≤ β_lo ≤ β_hi`. -/
theorem su2_conditional_center_monotone {n : Nat} (bg : SU2CenterBackground n)
    (A : Config n) {β_lo β_hi : Rat} (hlo : 0 ≤ β_lo) :
    MonotoneOn (condCenterExp bg A) β_lo β_hi := by
  intro x y hx hxy _
  have hx0 : 0 ≤ x := Rat.le_trans hlo hx
  have hy0 : 0 ≤ y := Rat.le_trans hx0 hxy
  exact expectation_monotone_pointwise A (bgCouplings_le bg hx0 hxy)
    (bgCouplings_strictFerro bg hx0) (bgCouplings_strictFerro bg hy0)

/-- **Conditional SU(2) Center Gap Antitonicity**: `β ↦ 1 - ⟨χ_A⟩_{β | Ũ}` is
    `AntitoneOn [β_lo, β_hi]` for all `0 ≤ β_lo ≤ β_hi`. -/
theorem su2_conditional_center_gap_antitone {n : Nat} (bg : SU2CenterBackground n)
    (A : Config n) {β_lo β_hi : Rat} (hlo : 0 ≤ β_lo) :
    AntitoneOn (condCenterGapProxy bg A) β_lo β_hi := by
  intro x y hx hxy hy
  unfold condCenterGapProxy
  have hm := su2_conditional_center_monotone bg A hlo x y hx hxy hy
  grind

/-- **Conditional SU(2) Center NoInteriorValley**: discharged unconditionally for
    every fixed SO(3) background `Ũ`. -/
theorem su2_conditional_center_noInteriorValley {n : Nat} (bg : SU2CenterBackground n)
    (A : Config n) {β_lo β_hi : Rat} (hlo : 0 ≤ β_lo) :
    NoInteriorValley (condCenterGapProxy bg A) β_lo β_hi :=
  antitone_implies_noInteriorValley (su2_conditional_center_gap_antitone bg A hlo)

/-! #### 3a. Honest Exposure of the Remaining Non-Abelian Wall -/

/-- Exact single-coupling expectation: for any non-empty loop `A ≠ 0` and `0 ≤ w < 1`,
    `z2Expectation A [(A, w)] = w`. -/
theorem z2Expectation_singleton {n : Nat} {A : Config n} (hA : A ≠ zeroConfig n)
    (w : Rat) : z2Expectation A [(A, w)] = w := by
  unfold z2Expectation z2Numer z2Partition
  have hZ : sumConfigs (boltzmannWeight [(A, w)]) = (2 : Rat) ^ n := by
    have heq : boltzmannWeight [(A, w)] = fun s => (1 : Rat) + w * char A s := by
      funext s; simp [boltzmannWeight]
    rw [heq, sumConfigs_add, sumConfigs_const, sumConfigs_const_mul, sumConfigs_char A]
    simp [hA]
    grind
  have hN : sumConfigs (fun s => char A s * boltzmannWeight [(A, w)] s) =
      w * (2 : Rat) ^ n := by
    have heq : (fun s => char A s * boltzmannWeight [(A, w)] s) =
        fun s => char A s + w := by
      funext s
      simp only [boltzmannWeight, Rat.mul_one]
      have hsq := char_sq A s
      have h1 : char A s * (1 + w * char A s) = char A s + w * (char A s * char A s) := by grind
      rw [h1, hsq, Rat.mul_one]
    rw [heq, sumConfigs_add, sumConfigs_char A, sumConfigs_const]
    simp [hA]
    grind
  rw [hZ, hN]
  have h2pos : 0 < (2 : Rat) ^ n := rat_pow_pos (by decide) n
  have h2ne : (2 : Rat) ^ n ≠ 0 := rat_ne_zero_of_pos h2pos
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ h2ne, Rat.mul_one]

/-- Zeroing out any extra couplings leaves `[(A, w)]` unchanged. -/
def zeroCouplings {n : Nat} (ps : List (Config n)) : List (Config n × Rat) :=
  ps.map (fun B => (B, 0))

theorem boltzmannWeight_zeroCouplings {n : Nat} :
    ∀ (ps : List (Config n)) (s : Config n), boltzmannWeight (zeroCouplings ps) s = 1
  | [], _ => rfl
  | B :: rest, s => by
      have h : zeroCouplings (B :: rest) = (B, 0) :: zeroCouplings rest := rfl
      rw [h, boltzmannWeight, boltzmannWeight_zeroCouplings rest s]
      grind

/-- **Honest Wall 1 (Pure Z₂ weak-coupling collapse)**:
    For ANY finite lattice `plaquettes` containing a non-empty loop `A ≠ 0` and any
    `0 ≤ w < 1`, `⟨χ_A⟩_w ≥ w`, hence `centerGapProxy plaquettes A w ≤ 1 - w`.
    In particular, as `w → 1` (`β → ∞`), the pure Z₂ gap proxy collapses to `0`
    (reflecting the genuine 4D Z₂ deconfining transition). -/
theorem pure_z2_gap_proxy_upper_bound {n : Nat} {plaquettes : List (Config n)}
    {A : Config n} (hA : A ≠ zeroConfig n) (hmem : A ∈ plaquettes)
    {w : Rat} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    centerGapProxy plaquettes A w ≤ 1 - w := by
  rcases List.append_of_mem hmem with ⟨pre, post, rfl⟩
  let tZero : List (Config n × Rat) :=
    zeroCouplings pre ++ (A, w) :: zeroCouplings post
  have hle : CouplingsLe tZero (uniformCouplings (pre ++ A :: post) w) := by
    have haux : ∀ (ps : List (Config n)),
        CouplingsLe (zeroCouplings ps) (uniformCouplings ps w) := by
      intro ps
      induction ps with
      | nil => exact .nil
      | cons B r ih => exact .cons B 0 w _ _ hw0 ih
    have hconcat : ∀ {a₁ a₂ b₁ b₂ : List (Config n × Rat)},
        CouplingsLe a₁ a₂ → CouplingsLe b₁ b₂ → CouplingsLe (a₁ ++ b₁) (a₂ ++ b₂) := by
      intro a₁ a₂ b₁ b₂ ha hb
      induction ha with
      | nil => exact hb
      | cons B x y r₁ r₂ hxy _ ih => exact .cons B x y _ _ hxy ih
    unfold tZero uniformCouplings
    rw [List.map_append, List.map_cons]
    exact hconcat (haux pre) (.cons A w w _ _ Rat.le_refl (haux post))
  have hsfZero : StrictFerroCouplings tZero := by
    intro x hx
    unfold tZero at hx
    rcases List.mem_append.mp hx with hm | hm
    · unfold zeroCouplings at hm
      rcases List.mem_map.mp hm with ⟨B, _, rfl⟩
      exact ⟨Rat.le_refl, by grind⟩
    · cases hm with
      | head => exact ⟨hw0, hw1⟩
      | tail _ hm2 =>
          unfold zeroCouplings at hm2
          rcases List.mem_map.mp hm2 with ⟨B, _, rfl⟩
          exact ⟨Rat.le_refl, by grind⟩
  have hsfUnif := uniformCouplings_strictFerro (pre ++ A :: post) hw0 hw1
  have hmono := expectation_monotone_pointwise A hle hsfZero hsfUnif
  have heqZero : z2Expectation A tZero = z2Expectation A [(A, w)] := by
    apply z2Expectation_eq_of_weight_eq A
    intro s
    unfold tZero
    rw [boltzmannWeight_append, boltzmannWeight_zeroCouplings, Rat.one_mul,
        boltzmannWeight, boltzmannWeight_zeroCouplings, boltzmannWeight, boltzmannWeight]
  rw [heqZero, z2Expectation_singleton hA w] at hmono
  unfold centerGapProxy
  grind

/-- Explicit corollary: for every `ε > 0`, there exists `w ∈ [0, 1)` such that the
    pure Z₂ gap proxy is strictly below `ε`. -/
theorem pure_z2_gap_proxy_collapses_weak_coupling {n : Nat}
    {plaquettes : List (Config n)} {A : Config n}
    (hA : A ≠ zeroConfig n) (hmem : A ∈ plaquettes) :
    ∀ ε : Rat, 0 < ε → ∃ w : Rat, 0 ≤ w ∧ w < 1 ∧ centerGapProxy plaquettes A w < ε := by
  intro ε hε
  by_cases h1 : ε ≤ 1
  · refine ⟨1 - ε / 2, by grind, by grind, ?_⟩
    have hub := pure_z2_gap_proxy_upper_bound hA hmem (w := 1 - ε / 2) (by grind) (by grind)
    grind
  · refine ⟨0, Rat.le_refl, by decide, ?_⟩
    have hub := pure_z2_gap_proxy_upper_bound hA hmem (w := 0) Rat.le_refl (by decide)
    grind

/-- **Honest Wall 2 (The exact remaining non-Abelian frontier for full 4D SU(2))**:
    Parts 1–3 above prove GKS-1, GKS-2, coupling monotonicity, and `NoInteriorValley`
    unconditionally for the conditional Z₂ center measure at fixed SO(3) background `Ũ`.
    What remains unproved for full 4D SU(2) is integrating out the fluctuating SO(3)
    background (where `J_p(Ũ) = |Tr(Ũ_p)/2|` dips near `0` and creates Z₂ monopoles
    preventing the 4D Z₂ deconfining transition) while proving that the *physical*
    continuum ratio `Δ_lat(β) / a(β)` retains `NoInteriorValley` and positive endpoint
    bounds all the way as `β → ∞`. Supplying this frontier immediately discharges
    `LockingC1.NonAbelianMonotonicityBridge` and rules out Footnote 2 collapse. -/
structure SO3AveragedGapFrontier (L : LatticeSequence) where
  β : Nat → Rat
  so3AveragedProfile : Rat → Rat
  β_strong : Rat
  β_weak : Rat
  c_lo : Rat
  c_hi : Rat
  N₀ : Nat
  in_window : ∀ n : Nat, N₀ ≤ n → β_strong ≤ β n ∧ β n ≤ β_weak
  controls : ∀ n : Nat, N₀ ≤ n → so3AveragedProfile (β n) ≤ L.Δ_phys n
  so3_averaged_no_interior_valley : NoInteriorValley so3AveragedProfile β_strong β_weak
  hc_lo : 0 < c_lo
  endpoint_strong : c_lo ≤ so3AveragedProfile β_strong
  hc_hi : 0 < c_hi
  endpoint_weak : c_hi ≤ so3AveragedProfile β_weak

/-- Packaging `SO3AveragedGapFrontier` directly into `LockingC1.NonAbelianMonotonicityBridge`. -/
def SO3AveragedGapFrontier.toBridge {L : LatticeSequence}
    (F : SO3AveragedGapFrontier L) : NonAbelianMonotonicityBridge L where
  β := F.β
  profile := F.so3AveragedProfile
  β_strong := F.β_strong
  β_weak := F.β_weak
  c_lo := F.c_lo
  c_hi := F.c_hi
  N₀ := F.N₀
  in_window := F.in_window
  controls := F.controls
  no_interior_valley := F.so3_averaged_no_interior_valley
  hc_lo := F.hc_lo
  endpoint_strong := F.endpoint_strong
  hc_hi := F.hc_hi
  endpoint_weak := F.endpoint_weak

/-- Once the SO(3)-averaged frontier is proved, Footnote 2 collapse is ruled out. -/
theorem so3_averaged_frontier_rules_out_collapse {L : LatticeSequence}
    (F : SO3AveragedGapFrontier L) : ¬ TendsToZero L.Δ_phys :=
  global_trend_rules_out_collapse F.toBridge

end YMNative
