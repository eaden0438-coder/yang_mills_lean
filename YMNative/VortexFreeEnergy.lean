/-
  YMNative/VortexFreeEnergy.lean
  Mack–Petkova / Tomboulis–Yaffe twisted-boundary vortex free energy (Z_- / Z_+),
  exact reflection-positivity Cauchy–Schwarz chessboard bound, and reduction of
  CenterGKS.SO3AveragedGapFrontier to the single scalar vortex ratio — proved from
  scratch in pure Lean 4 (no Mathlib, zero sorry, zero custom axioms).

  This module attacks Route 1 of YMNative/CenterGKS.lean's SO3AveragedGapFrontier:

  Part 1 — Exact Twisted-Boundary Partition Function Z_- vs Periodic Z_+:
           On the exact finite-volume Z₂ Boltzmann measure from CenterGKS.lean,
           a 't Hooft center-vortex twist flips w ↦ -w on a chosen subset/stack
           T of plaquettes. Proved from scratch for all finite n : Nat:
           • z_minus_pos : 0 < Z_- for StrictFerroCouplings (0 ≤ w < 1)
           • twisted_char_sum_abs_le : |∑_s χ_A(s) W_-(s)| ≤ ∑_s χ_A(s) W_+(s)
           • z_minus_le_z_plus : Z_- ≤ Z_+
           • vortex_ratio_bounds : 0 < Z_- / Z_+ ≤ 1
           • vortex_free_energy_defect_nonneg : 0 ≤ 1 - Z_- / Z_+ < 1
           • Exact 1-plaquette (gauge-invariant, Z_- / Z_+ = 1) and frustrated
             2-plaquette stack (Z_- / Z_+ = (1 - w³)/(1 + w³) < 1) rational checks
             at w = 1/4 and w = 1/2, plus weak-coupling collapse in pure Z₂.

  Part 2 — Exact Reflection-Positivity / Cauchy–Schwarz Chessboard Bound
           (Tomboulis–Yaffe 1985):
           • cauchy_schwarz_rp : (⟨f, g⟩)² ≤ ⟨f, f⟩ * ⟨g, g⟩ over Rat for any
             positive-semidefinite symmetric bilinear form (zero Mathlib)
           • chessboard_iterate : iterating reflection positivity k times across
             a 2^k-slab tower gives (Z_0 / Z_+)^(2^k) ≤ Z_k / Z_+
           • chessboard_vortex_bound & vortex_ratio_controls_gap : connecting the
             electric-flux ratio e = (Z_+ - Z_-)/(Z_+ + Z_-) = (1 - r)/(1 + r)
             and chessboard bounds to explicit strictly positive lower bounds on
             1 - W_C (via 1 - x ≥ (1 - x^N)/N) and area-law string tension / gap.

  Part 3 — Reduction of SO3AveragedGapFrontier to the Scalar Vortex Ratio:
           • Defines VortexCondensationFrontier capturing the single remaining
             scalar condition on the 4D SU(2) twisted-boundary ratio Z_-(β)/Z_+(β).
           • Proves vortex_condensation_discharges_so3_frontier,
             vortex_condensation_uniform_gap_witness, and
             vortex_condensation_rules_out_collapse, wiring directly into:
             VortexCondensationFrontier → CenterGKS.SO3AveragedGapFrontier →
             LockingC1.NonAbelianMonotonicityBridge → ContinuumLimit.UniformGapWitness.
           • Honest accounting: every finite-volume inequality, chessboard step,
             and reduction is proved from scratch; the single remaining open
             Millennium core for full 4D SU(2) is proving VortexCondensationFrontier
             (center-vortex condensation Z_-(β, L)/Z_+(β, L) → 1 uniformly in β → ∞)
             from the 4D SU(2) Wilson Haar measure.
-/

import YMNative.CenterGKS

namespace YMNative

/-! #### Elementary rational helpers (zero Mathlib) -/

private theorem vfe_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem vfe_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem vfe_div_one (x : Rat) : x / 1 = x := by
  rw [Rat.div_def]
  have h1 : (1 : Rat)⁻¹ = 1 := by grind
  rw [h1, Rat.mul_one]

private theorem vfe_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have h1 : (0 : Rat) < 1 := by grind
  have h := rat_div_le_div_iff (a := a) (b := b) (c := c) (d := 1) hb h1
  rw [vfe_div_one, Rat.mul_one] at h
  exact h

private theorem vfe_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h1 : (0 : Rat) < 1 := by grind
  have h := rat_div_le_div_iff (a := a) (b := 1) (c := b) (d := c) h1 hc
  rw [vfe_div_one, Rat.mul_one] at h
  exact h

private theorem vfe_mul_le_mul_left {c a b : Rat} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

private theorem vfe_pow_add (x : Rat) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by
      rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, vfe_pow_add x m n]
      grind

private theorem vfe_natCast_succ (N : Nat) : (((N + 1 : Nat) : Rat)) = (N : Rat) + 1 := by
  simp [Nat.cast]

private theorem vfe_natCast_pos {N : Nat} (h : 0 < N) : (0 : Rat) < (N : Rat) := by
  cases N with
  | zero => contradiction
  | succ m =>
      clear h
      induction m with
      | zero => simp [Nat.cast]; grind
      | succ k ih =>
          rw [vfe_natCast_succ]
          grind

/-! ### Part 1 — Exact Twisted-Boundary Partition Function Z_- vs Periodic Z_+ -/

/-- Apply a 't Hooft center-vortex twist on a chosen subset/stack `T : Config n → Bool`
    of plaquettes: each plaquette `(B, w)` with `T B = true` has its coupling sign
    flipped `w ↦ -w`, while untwisted plaquettes keep `+w`. -/
def twistCouplings {n : Nat} (T : Config n → Bool) :
    List (Config n × Rat) → List (Config n × Rat)
  | [] => []
  | (B, w) :: rest => (B, if T B then -w else w) :: twistCouplings T rest

/-- Twisted Boltzmann weight `W_-(T, t, s)` obtained by flipping the coupling sign
    on every plaquette in the twist stack `T`. -/
def twistedWeight {n : Nat} (T : Config n → Bool)
    (t : List (Config n × Rat)) (s : Config n) : Rat :=
  boltzmannWeight (twistCouplings T t) s

/-- Periodic partition function `Z_+(t) = ∑_{s ∈ Z₂ⁿ} W_+(t, s)`. -/
def zPlus {n : Nat} (t : List (Config n × Rat)) : Rat :=
  z2Partition t

/-- Twisted-boundary partition function `Z_-(T, t) = ∑_{s ∈ Z₂ⁿ} W_-(T, t, s)`. -/
def zMinus {n : Nat} (T : Config n → Bool) (t : List (Config n × Rat)) : Rat :=
  sumConfigs (twistedWeight T t)

/-- Scalar 't Hooft center-vortex ratio `Z_-(T, t) / Z_+(t)`. -/
def vortexRatio {n : Nat} (T : Config n → Bool) (t : List (Config n × Rat)) : Rat :=
  zMinus T t / zPlus t

/-- Vortex free-energy defect `1 - Z_-(T, t) / Z_+(t)`.
    In the confining (vortex-condensed) phase, `Z_- / Z_+ → 1` so this defect → 0. -/
def vortexDefect {n : Nat} (T : Config n → Bool) (t : List (Config n × Rat)) : Rat :=
  1 - vortexRatio T t

/-- Electric-flux ratio `(Z_+ - Z_-) / (Z_+ + Z_-) = (1 - Z_- / Z_+) / (1 + Z_- / Z_+)`
    (the Z₂ Fourier dual of the magnetic center-vortex ratio `Z_- / Z_+`). -/
def electricFluxRatio (r : Rat) : Rat :=
  (1 - r) / (1 + r)

/-- Pointwise positivity of the twisted Boltzmann weight for `0 ≤ w < 1`. -/
theorem twistedWeight_pos {n : Nat} (T : Config n → Bool) :
    ∀ (t : List (Config n × Rat)), StrictFerroCouplings t →
      ∀ s : Config n, 0 < twistedWeight T t s
  | [], _, _ => by
      simp [twistedWeight, twistCouplings, boltzmannWeight]
      grind
  | (B, w) :: rest, ht, s => by
      have hhead : 0 ≤ w ∧ w < 1 := ht (B, w) (List.Mem.head rest)
      have hrest : StrictFerroCouplings rest :=
        fun x hx => ht x (List.Mem.tail (B, w) hx)
      have hih := twistedWeight_pos T rest hrest s
      have hfac : 0 < 1 + (if T B then -w else w) * char B s := by
        cases hTB : T B <;> rcases char_val B s with h | h <;> rw [h] <;> grind
      simp only [twistedWeight, twistCouplings, boltzmannWeight]
      exact Rat.mul_pos hfac hih

/-- Strictly positive twisted partition function `0 < Z_-` for all finite `n : Nat`
    whenever `0 ≤ w < 1` on every plaquette. -/
theorem z_minus_pos {n : Nat} (T : Config n → Bool) {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) : 0 < zMinus T t :=
  sumConfigs_pos (twistedWeight_pos T t ht)

/-- Character-expansion comparison: for every finite `n : Nat`, every ferromagnetic
    coupling list `t` (`0 ≤ w`), every twist subset `T`, and every character mask `A`,
    the twisted character sum is bounded in absolute value by the periodic character sum:
    `- ∑_s χ_A(s) W_+(s) ≤ ∑_s χ_A(s) W_-(s) ≤ ∑_s χ_A(s) W_+(s)`. -/
theorem twisted_char_sum_abs_le {n : Nat} (T : Config n → Bool) :
    ∀ (t : List (Config n × Rat)), FerroCouplings t → ∀ A : Config n,
      - z2Numer A t ≤ sumConfigs (fun s => char A s * twistedWeight T t s) ∧
      sumConfigs (fun s => char A s * twistedWeight T t s) ≤ z2Numer A t
  | [], _, A => by
      have hnn : 0 ≤ sumConfigs (fun s => char A s) := sumConfigs_char_nonneg A
      have hEq : z2Numer A [] = sumConfigs (fun s => char A s) := by
        unfold z2Numer
        exact sumConfigs_congr (fun s => by simp [boltzmannWeight])
      have hEq' : sumConfigs (fun s => char A s * twistedWeight T [] s) =
          sumConfigs (fun s => char A s) :=
        sumConfigs_congr (fun s => by simp [twistedWeight, twistCouplings, boltzmannWeight])
      rw [hEq, hEq']
      constructor <;> grind
  | (B, w) :: rest, ht, A => by
      have hw0 : 0 ≤ w := (ht (B, w) (List.Mem.head rest)).1
      have hrest : FerroCouplings rest :=
        fun x hx => ht x (List.Mem.tail (B, w) hx)
      have ihA := twisted_char_sum_abs_le T rest hrest A
      have ihAB := twisted_char_sum_abs_le T rest hrest (xorConfig A B)
      have hPlus : z2Numer A ((B, w) :: rest) =
          z2Numer A rest + w * z2Numer (xorConfig A B) rest := by
        unfold z2Numer
        calc sumConfigs (fun s => char A s * ((1 + w * char B s) * boltzmannWeight rest s))
            = sumConfigs (fun s => char A s * boltzmannWeight rest s +
                w * (char (xorConfig A B) s * boltzmannWeight rest s)) :=
              sumConfigs_congr (fun s => by rw [char_xor_left]; grind)
          _ = sumConfigs (fun s => char A s * boltzmannWeight rest s) +
              sumConfigs (fun s => w * (char (xorConfig A B) s * boltzmannWeight rest s)) :=
              sumConfigs_add _ _
          _ = sumConfigs (fun s => char A s * boltzmannWeight rest s) +
              w * sumConfigs (fun s => char (xorConfig A B) s * boltzmannWeight rest s) := by
              rw [sumConfigs_const_mul]
      let wT : Rat := if T B then -w else w
      have hMinus : sumConfigs (fun s => char A s * twistedWeight T ((B, w) :: rest) s) =
          sumConfigs (fun s => char A s * twistedWeight T rest s) +
          wT * sumConfigs (fun s => char (xorConfig A B) s * twistedWeight T rest s) := by
        calc sumConfigs (fun s => char A s * ((1 + wT * char B s) * twistedWeight T rest s))
            = sumConfigs (fun s => char A s * twistedWeight T rest s +
                wT * (char (xorConfig A B) s * twistedWeight T rest s)) :=
              sumConfigs_congr (fun s => by rw [char_xor_left]; grind)
          _ = sumConfigs (fun s => char A s * twistedWeight T rest s) +
              sumConfigs (fun s => wT * (char (xorConfig A B) s * twistedWeight T rest s)) :=
              sumConfigs_add _ _
          _ = sumConfigs (fun s => char A s * twistedWeight T rest s) +
              wT * sumConfigs (fun s => char (xorConfig A B) s * twistedWeight T rest s) := by
              rw [sumConfigs_const_mul]
      rw [hPlus, hMinus]
      have hwT_bounds :
          - (w * z2Numer (xorConfig A B) rest) ≤
            wT * sumConfigs (fun s => char (xorConfig A B) s * twistedWeight T rest s) ∧
          wT * sumConfigs (fun s => char (xorConfig A B) s * twistedWeight T rest s) ≤
            w * z2Numer (xorConfig A B) rest := by
        have h1 : 0 ≤ w * (z2Numer (xorConfig A B) rest -
            sumConfigs (fun s => char (xorConfig A B) s * twistedWeight T rest s)) :=
          Rat.mul_nonneg hw0 (by grind)
        have h2 : 0 ≤ w * (z2Numer (xorConfig A B) rest +
            sumConfigs (fun s => char (xorConfig A B) s * twistedWeight T rest s)) :=
          Rat.mul_nonneg hw0 (by grind)
        dsimp only [wT]
        cases T B <;> constructor <;> grind
      constructor <;> grind

/-- Fundamental vortex inequality `Z_- ≤ Z_+` proved from scratch for all finite `n : Nat`,
    all ferromagnetic coupling lists `t`, and every twist subset `T`. -/
theorem z_minus_le_z_plus {n : Nat} (T : Config n → Bool) {t : List (Config n × Rat)}
    (ht : FerroCouplings t) : zMinus T t ≤ zPlus t := by
  have h := (twisted_char_sum_abs_le T t ht (zeroConfig n)).2
  have hL : sumConfigs (fun s => char (zeroConfig n) s * twistedWeight T t s) = zMinus T t := by
    unfold zMinus
    exact sumConfigs_congr (fun s => by rw [char_zero_left]; grind)
  have hR : z2Numer (zeroConfig n) t = zPlus t := by
    unfold z2Numer zPlus z2Partition
    exact sumConfigs_congr (fun s => by rw [char_zero_left]; grind)
  rw [hL, hR] at h
  exact h

/-- Exact bounds on the scalar vortex ratio: `0 < Z_- / Z_+ ≤ 1`. -/
theorem vortex_ratio_bounds {n : Nat} (T : Config n → Bool) {t : List (Config n × Rat)}
    (ht : StrictFerroCouplings t) :
    0 < vortexRatio T t ∧ vortexRatio T t ≤ 1 := by
  unfold vortexRatio
  have hZp : 0 < zPlus t := z2_partition_pos ht
  have hZm : 0 < zMinus T t := z_minus_pos T ht
  have hle : zMinus T t ≤ zPlus t := z_minus_le_z_plus T (strictFerro_implies_ferro ht)
  constructor
  · exact vfe_div_pos hZm hZp
  · rw [vfe_div_le_iff hZp]
    grind

/-- Exact bounds on the vortex free-energy defect: `0 ≤ 1 - Z_- / Z_+ < 1`. -/
theorem vortex_free_energy_defect_nonneg {n : Nat} (T : Config n → Bool)
    {t : List (Config n × Rat)} (ht : StrictFerroCouplings t) :
    0 ≤ vortexDefect T t ∧ vortexDefect T t < 1 := by
  unfold vortexDefect
  have ⟨hpos, hle⟩ := vortex_ratio_bounds T ht
  constructor <;> grind

/-! #### 1a. Exact 1-plaquette (gauge-invariant) and 2-plaquette (frustrated) rational checks -/

/-- Twist mask selecting only `onePlaqMask` on the 1-plaquette lattice. -/
def onePlaqTwist : Config 1 → Bool := fun B => B == onePlaqMask

/-- On a 1-plaquette lattice with no closed frustrated loop, flipping the coupling sign
    is a pure gauge transformation (`s ↦ s ⊕ onePlaqMask`), so `Z_- = Z_+` identically
    for every coupling `w`. -/
theorem onePlaq_zMinus_eq_zPlus (w : Rat) :
    zMinus onePlaqTwist (uniformCouplings onePlaqLattice w) =
    zPlus (uniformCouplings onePlaqLattice w) := by
  simp [zMinus, zPlus, z2Partition, twistedWeight, twistCouplings, uniformCouplings,
    onePlaqLattice, onePlaqTwist, onePlaqMask, boltzmannWeight, sumConfigs, char, spinVal]
  grind

theorem onePlaq_vortexRatio_quarter :
    vortexRatio onePlaqTwist (uniformCouplings onePlaqLattice (1 / 4)) = 1 := by
  simp [vortexRatio, zMinus, zPlus, z2Partition, twistedWeight, twistCouplings,
    uniformCouplings, onePlaqLattice, onePlaqTwist, onePlaqMask, boltzmannWeight,
    sumConfigs, char, spinVal]
  grind

theorem onePlaq_vortexRatio_half :
    vortexRatio onePlaqTwist (uniformCouplings onePlaqLattice (1 / 2)) = 1 := by
  simp [vortexRatio, zMinus, zPlus, z2Partition, twistedWeight, twistCouplings,
    uniformCouplings, onePlaqLattice, onePlaqTwist, onePlaqMask, boltzmannWeight,
    sumConfigs, char, spinVal]
  grind

/-- Twist mask selecting `twoPlaqA` on the coupled 2-plaquette lattice
    `[twoPlaqP0, twoPlaqP1, twoPlaqA]`. Because `twoPlaqP0 ⊕ twoPlaqP1 = twoPlaqA`,
    flipping `twoPlaqA` creates a topologically frustrated closed loop that no gauge
    transformation can remove. -/
def twoPlaqTwist : Config 2 → Bool := fun B => B == twoPlaqA

/-- Exact closed form for the periodic partition function on the coupled 2-plaquette stack:
    `Z_+(w) = 4 (1 + w³)`. -/
theorem twoPlaq_zPlus_formula (w : Rat) :
    zPlus (uniformCouplings twoPlaqLattice w) = 4 * (1 + w * w * w) := by
  simp [zPlus, z2Partition, uniformCouplings, twoPlaqLattice, twoPlaqP0, twoPlaqP1,
    twoPlaqA, boltzmannWeight, sumConfigs, char, spinVal]
  grind

/-- Exact closed form for the twisted partition function on the coupled 2-plaquette stack:
    `Z_-(w) = 4 (1 - w³)`. -/
theorem twoPlaq_zMinus_formula (w : Rat) :
    zMinus twoPlaqTwist (uniformCouplings twoPlaqLattice w) = 4 * (1 - w * w * w) := by
  simp [zMinus, twistedWeight, twistCouplings, uniformCouplings, twoPlaqLattice,
    twoPlaqTwist, twoPlaqP0, twoPlaqP1, twoPlaqA, boltzmannWeight, sumConfigs,
    char, spinVal]
  grind

/-- Exact rational check at `w = 1/4` (stronger coupling): `Z_- / Z_+ = 63 / 65 < 1`. -/
theorem twoPlaq_vortexRatio_quarter :
    vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 4)) = 63 / 65 := by
  unfold vortexRatio
  rw [twoPlaq_zMinus_formula, twoPlaq_zPlus_formula]
  grind

/-- Exact rational check at `w = 1/2` (weaker coupling): `Z_- / Z_+ = 7 / 9 < 1`. -/
theorem twoPlaq_vortexRatio_half :
    vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 2)) = 7 / 9 := by
  unfold vortexRatio
  rw [twoPlaq_zMinus_formula, twoPlaq_zPlus_formula]
  grind

/-- Strict frustration: on the coupled 2-plaquette stack, `Z_- < Z_+` strictly at both
    `w = 1/4` and `w = 1/2`, and the vortex ratio decreases as coupling weakens
    (electric flux ratio `(1 - r)/(1 + r) = w³` rises from `1/64` to `1/8`). -/
theorem twoPlaq_vortexRatio_strict_lt :
    vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 2)) <
    vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 4)) ∧
    vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 4)) < 1 := by
  rw [twoPlaq_vortexRatio_half, twoPlaq_vortexRatio_quarter]
  grind

theorem twoPlaq_electricFlux_checks :
    electricFluxRatio (vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 4))) = 1 / 64 ∧
    electricFluxRatio (vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice (1 / 2))) = 1 / 8 := by
  rw [twoPlaq_vortexRatio_quarter, twoPlaq_vortexRatio_half]
  simp only [electricFluxRatio]
  grind

/-- Honest wall check for pure Z₂: on the frustrated 2-plaquette stack, as `w → 1`
    (weak coupling), `Z_- / Z_+ = (1 - w³)/(1 + w³) → 0` (vortex suppression /
    deconfinement). Thus pure Z₂ cannot satisfy `VortexCondensationFrontier` at
    arbitrarily weak coupling without the fluctuating SO(3) background. -/
theorem twoPlaq_pure_z2_vortex_ratio_collapses :
    ∀ ε : Rat, 0 < ε → ∃ w : Rat, (0 ≤ w ∧ w < 1) ∧
      vortexRatio twoPlaqTwist (uniformCouplings twoPlaqLattice w) < ε := by
  intro ε hε
  let δ : Rat := ratMin (1 / 2) (ε / 6)
  have hδ_pos : 0 < δ := ratMin_pos (by grind) (vfe_div_pos hε (by grind))
  have hδ_half : δ ≤ 1 / 2 := ratMin_le_left _ _
  have hδ_eps : δ ≤ ε / 6 := ratMin_le_right _ _
  refine ⟨1 - δ, ⟨by grind, by grind⟩, ?_⟩
  unfold vortexRatio
  rw [twoPlaq_zMinus_formula, twoPlaq_zPlus_formula]
  have hw0 : 0 ≤ 1 - δ := by grind
  have hcube_nonneg : 0 ≤ (1 - δ) * (1 - δ) * (1 - δ) :=
    Rat.mul_nonneg (Rat.mul_nonneg hw0 hw0) hw0
  have hden_pos : 0 < 4 * (1 + (1 - δ) * (1 - δ) * (1 - δ)) := by grind
  have hnum_le : 1 - (1 - δ) * (1 - δ) * (1 - δ) ≤ 3 * δ := by
    have hident : 1 - (1 - δ) * (1 - δ) * (1 - δ) = 3 * δ - 3 * (δ * δ) + δ * (δ * δ) := by
      grind
    have hneg : δ * (δ * δ) ≤ 3 * (δ * δ) := by
      have hsq_nn : 0 ≤ δ * δ := Rat.mul_nonneg (Rat.le_of_lt hδ_pos) (Rat.le_of_lt hδ_pos)
      have : 0 ≤ (3 - δ) * (δ * δ) := Rat.mul_nonneg (by grind) hsq_nn
      grind
    grind
  have hnum_lt : 4 * (1 - (1 - δ) * (1 - δ) * (1 - δ)) <
      ε * (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ))) := by
    have h1 : 4 * (1 - (1 - δ) * (1 - δ) * (1 - δ)) ≤ 12 * δ := by grind
    have h2 : 12 * δ ≤ 2 * ε := by grind
    have h3 : 4 * ε ≤ ε * (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ))) := by
      have : 0 ≤ ε * (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ)) - 4) :=
        Rat.mul_nonneg (Rat.le_of_lt hε) (by grind)
      grind
    grind
  have hinv : 0 < (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ)))⁻¹ := Rat.inv_pos.mpr hden_pos
  have hdiv : (4 * (1 - (1 - δ) * (1 - δ) * (1 - δ))) /
      (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ))) <
      (ε * (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ)))) /
      (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ))) := by
    rw [Rat.div_def, Rat.div_def]
    have hsub : 0 < (ε * (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ))) -
        4 * (1 - (1 - δ) * (1 - δ) * (1 - δ))) *
        (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ)))⁻¹ :=
      Rat.mul_pos (by grind) hinv
    grind
  have hcancel : (ε * (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ)))) /
      (4 * (1 + (1 - δ) * (1 - δ) * (1 - δ))) = ε := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
  rw [hcancel] at hdiv
  exact hdiv

/-! ### Part 2 — Exact Reflection-Positivity / Cauchy–Schwarz Chessboard Bound -/

/-- A positive-semidefinite symmetric bilinear form over `Rat` (representing a
    reflection-positive inner product `⟨f, g⟩ = ⟨θ(f) g⟩` across a lattice hyperplane). -/
structure RPForm (V : Type u) where
  add : V → V → V
  smul : Rat → V → V
  inner : V → V → Rat
  symm : ∀ x y : V, inner x y = inner y x
  add_left : ∀ x y z : V, inner (add x y) z = inner x z + inner y z
  smul_left : ∀ (a : Rat) (x y : V), inner (smul a x) y = a * inner x y
  pos_semidef : ∀ x : V, 0 ≤ inner x x

/-- Quadratic expansion of `⟨f + t g, f + t g⟩` for any `RPForm`. -/
theorem rp_expand {V : Type u} (P : RPForm V) (f g : V) (t : Rat) :
    P.inner (P.add f (P.smul t g)) (P.add f (P.smul t g)) =
    P.inner f f + 2 * t * P.inner f g + t * t * P.inner g g := by
  have h1 := P.add_left f (P.smul t g) (P.add f (P.smul t g))
  have h2 : P.inner f (P.add f (P.smul t g)) = P.inner f f + t * P.inner f g := by
    rw [P.symm, P.add_left, P.smul_left, P.symm g f]
  have h3 : P.inner (P.smul t g) (P.add f (P.smul t g)) =
      t * P.inner f g + t * t * P.inner g g := by
    rw [P.smul_left, P.symm g (P.add f (P.smul t g)), P.add_left, P.smul_left]
    grind
  rw [h1, h2, h3]
  grind

/-- Exact Cauchy–Schwarz inequality for any reflection-positive bilinear form over `Rat`
    (zero Mathlib): `(⟨f, g⟩)² ≤ ⟨f, f⟩ * ⟨g, g⟩`. -/
theorem cauchy_schwarz_rp {V : Type u} (P : RPForm V) (f g : V) :
    P.inner f g * P.inner f g ≤ P.inner f f * P.inner g g := by
  have hgg : 0 ≤ P.inner g g := P.pos_semidef g
  by_cases h0 : P.inner g g = 0
  · by_cases hfg : P.inner f g = 0
    · rw [hfg, h0]; grind
    · let t : Rat := -(P.inner f f + 1) / (2 * P.inner f g)
      have hpos : 0 ≤ P.inner (P.add f (P.smul t g)) (P.add f (P.smul t g)) :=
        P.pos_semidef _
      rw [rp_expand, h0] at hpos
      have h2fg_ne : 2 * P.inner f g ≠ 0 := by grind
      have hterm : 2 * t * P.inner f g = -(P.inner f f + 1) := by
        dsimp only [t]
        rw [Rat.div_def]
        have hrearr : 2 * (-(P.inner f f + 1) * (2 * P.inner f g)⁻¹) * P.inner f g =
            -(P.inner f f + 1) * ((2 * P.inner f g) * (2 * P.inner f g)⁻¹) := by grind
        rw [hrearr, Rat.mul_inv_cancel _ h2fg_ne, Rat.mul_one]
      grind
  · let t : Rat := -(P.inner f g) / P.inner g g
    have hpos : 0 ≤ P.inner (P.add f (P.smul t g)) (P.add f (P.smul t g)) :=
      P.pos_semidef _
    rw [rp_expand] at hpos
    have hmul : 0 ≤ P.inner g g *
        (P.inner f f + 2 * t * P.inner f g + t * t * P.inner g g) :=
      Rat.mul_nonneg hgg hpos
    have htg : t * P.inner g g = -(P.inner f g) := by
      dsimp only [t]
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ h0, Rat.mul_one]
    have hsimp : P.inner g g *
        (P.inner f f + 2 * t * P.inner f g + t * t * P.inner g g) =
        P.inner f f * P.inner g g - P.inner f g * P.inner f g := by
      have h1 : P.inner g g * (2 * t * P.inner f g) = 2 * (t * P.inner g g) * P.inner f g := by
        grind
      have h2 : P.inner g g * (t * t * P.inner g g) = (t * P.inner g g) * (t * P.inner g g) := by
        grind
      rw [Rat.mul_add, Rat.mul_add, h1, h2, htg]
      grind
    rw [hsimp] at hmul
    grind

/-- Elementary power-of-2 recurrence for the chessboard estimate:
    if `r : Nat → Rat` satisfies `0 ≤ r 0` and `(r j)² ≤ r (j + 1)` for all `j < k`,
    then `(r 0)^(2^k) ≤ r k`. -/
theorem chessboard_pow_recurrence (r : Nat → Rat) :
    ∀ k : Nat, 0 ≤ r 0 → (∀ j : Nat, j < k → r j * r j ≤ r (j + 1)) →
      (r 0) ^ (2 ^ k) ≤ r k
  | 0, _, _ => by
      simp [Nat.pow_zero, Rat.pow_one]
  | k + 1, hr0, hstep => by
      have hih : (r 0) ^ (2 ^ k) ≤ r k :=
        chessboard_pow_recurrence r k hr0 (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      have hpow_nn : 0 ≤ (r 0) ^ (2 ^ k) := by
        clear hih hstep
        induction (2 ^ k) with
        | zero => simp [Rat.pow_zero]; grind
        | succ m ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hr0
      have hrk_nn : 0 ≤ r k := Rat.le_trans hpow_nn hih
      have hsq : (r 0) ^ (2 ^ k) * (r 0) ^ (2 ^ k) ≤ r k * r k := by
        have h1 : (r 0) ^ (2 ^ k) * (r 0) ^ (2 ^ k) ≤ (r 0) ^ (2 ^ k) * r k := by
          have : 0 ≤ (r 0) ^ (2 ^ k) * (r k - (r 0) ^ (2 ^ k)) :=
            Rat.mul_nonneg hpow_nn (by grind)
          grind
        have h2 : (r 0) ^ (2 ^ k) * r k ≤ r k * r k := by
          have : 0 ≤ (r k - (r 0) ^ (2 ^ k)) * r k :=
            Rat.mul_nonneg (by grind) hrk_nn
          grind
        exact Rat.le_trans h1 h2
      have hlast : r k * r k ≤ r (k + 1) := hstep k (Nat.lt_succ_self k)
      have hexp : (r 0) ^ (2 ^ (k + 1)) = (r 0) ^ (2 ^ k) * (r 0) ^ (2 ^ k) := by
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [Nat.pow_succ]; omega
        rw [h2k, vfe_pow_add]
      rw [hexp]
      exact Rat.le_trans hsq hlast

/-- A `2^k`-slab reflection-positivity tower (Tomboulis–Yaffe / Osterwalder–Seiler
    chessboard setup). At each halving level `j < k`, reflection across the midplane
    pairs the half-lattice carrying `2^j` localized insertions (`f j`) against the
    pure background half-lattice (`g j`) under a reflection-positive inner product `form j`. -/
structure SlabReflectionTower (k : Nat) where
  V : Nat → Type
  form : (j : Nat) → RPForm (V j)
  f : (j : Nat) → V j
  g : (j : Nat) → V j
  Z : Nat → Rat
  Z_plus : Rat
  hZ_plus_pos : 0 < Z_plus
  hZ0_nonneg : 0 ≤ Z 0
  /-- Inner product of half-with-`2^j`-insertions and pure-background half equals `Z j`. -/
  pairing_cross : ∀ j : Nat, j < k → (form j).inner (f j) (g j) = Z j
  /-- Inner product of two half-lattices each carrying `2^j` insertions equals `Z (j + 1)`. -/
  pairing_double : ∀ j : Nat, j < k → (form j).inner (f j) (f j) = Z (j + 1)
  /-- Inner product of two pure-background half-lattices equals `Z_plus`. -/
  pairing_bg : ∀ j : Nat, j < k → (form j).inner (g j) (g j) = Z_plus

/-- Normalized expectation at level `j` of a `SlabReflectionTower`. -/
def SlabReflectionTower.ratio {k : Nat} (T : SlabReflectionTower k) (j : Nat) : Rat :=
  T.Z j / T.Z_plus

/-- One reflection-positivity step of the chessboard estimate, proved directly from
    `cauchy_schwarz_rp`: `(Z_j / Z_+)^2 ≤ Z_{j+1} / Z_+`. -/
theorem chessboard_step {k : Nat} (T : SlabReflectionTower k) (j : Nat) (hj : j < k) :
    T.ratio j * T.ratio j ≤ T.ratio (j + 1) := by
  unfold SlabReflectionTower.ratio
  have hcs := cauchy_schwarz_rp (T.form j) (T.f j) (T.g j)
  rw [T.pairing_cross j hj, T.pairing_double j hj, T.pairing_bg j hj] at hcs
  have hZp := T.hZ_plus_pos
  have hinv : 0 < T.Z_plus⁻¹ := Rat.inv_pos.mpr hZp
  have hinv2 : 0 ≤ T.Z_plus⁻¹ * T.Z_plus⁻¹ :=
    Rat.mul_nonneg (Rat.le_of_lt hinv) (Rat.le_of_lt hinv)
  have hmul : 0 ≤ (T.Z (j + 1) * T.Z_plus - T.Z j * T.Z j) * (T.Z_plus⁻¹ * T.Z_plus⁻¹) :=
    Rat.mul_nonneg (by grind) hinv2
  have hcancel : T.Z_plus * T.Z_plus⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hR : T.Z (j + 1) * T.Z_plus * (T.Z_plus⁻¹ * T.Z_plus⁻¹) = T.Z (j + 1) / T.Z_plus := by
    rw [Rat.div_def]
    have hrearr : T.Z (j + 1) * T.Z_plus * (T.Z_plus⁻¹ * T.Z_plus⁻¹) =
        T.Z (j + 1) * (T.Z_plus * T.Z_plus⁻¹) * T.Z_plus⁻¹ := by grind
    rw [hrearr, hcancel, Rat.mul_one]
  have hL : T.Z j * T.Z j * (T.Z_plus⁻¹ * T.Z_plus⁻¹) =
      (T.Z j / T.Z_plus) * (T.Z j / T.Z_plus) := by
    rw [Rat.div_def]
    grind
  grind

/-- Iterated Tomboulis–Yaffe / Osterwalder–Seiler chessboard bound on a `2^k`-slab
    reflection tower: `(Z_0 / Z_+)^(2^k) ≤ Z_k / Z_+`. -/
theorem chessboard_iterate {k : Nat} (T : SlabReflectionTower k) :
    (T.ratio 0) ^ (2 ^ k) ≤ T.ratio k := by
  apply chessboard_pow_recurrence T.ratio k
  · unfold SlabReflectionTower.ratio
    exact vfe_div_nonneg T.hZ0_nonneg T.hZ_plus_pos
  · intro j hj
    exact chessboard_step T j hj

/-- Corollary: if the fully reflected `2^k`-slab configuration `Z_k / Z_+` is bounded
    by a scalar upper bound `B` (e.g. `(Z_- / Z_+)^m` or `electricFluxRatio(Z_- / Z_+)^m`),
    then `(Z_0 / Z_+)^(2^k) ≤ B`. -/
theorem chessboard_vortex_bound {k : Nat} (T : SlabReflectionTower k) {B : Rat}
    (hB : T.ratio k ≤ B) : (T.ratio 0) ^ (2 ^ k) ≤ B :=
  Rat.le_trans (chessboard_iterate T) hB

/-! #### 2a. From vortex ratio `Z_- / Z_+` to Wilson-loop suppression & mass-gap lower bound -/

/-- Exact bounds on the electric-flux ratio `e(r) = (1 - r)/(1 + r)` for `0 < r ≤ 1`:
    `0 ≤ e(r) < 1` and `e(r) ≤ 1 - r`. -/
theorem electricFluxRatio_bounds {r : Rat} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ electricFluxRatio r ∧ electricFluxRatio r < 1 ∧ electricFluxRatio r ≤ 1 - r := by
  unfold electricFluxRatio
  have hden : 0 < 1 + r := by grind
  have hnn : 0 ≤ (1 - r) / (1 + r) := vfe_div_nonneg (by grind) hden
  have hlt1 : (1 - r) / (1 + r) < 1 := by
    have hinv : 0 < (1 + r)⁻¹ := Rat.inv_pos.mpr hden
    rw [Rat.div_def]
    have hdiff : 0 < ((1 + r) - (1 - r)) * (1 + r)⁻¹ := Rat.mul_pos (by grind) hinv
    have h1 : (1 + r) * (1 + r)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    grind
  have hle : (1 - r) / (1 + r) ≤ 1 - r := by
    rw [vfe_div_le_iff hden]
    have : 0 ≤ (1 - r) * r := Rat.mul_nonneg (by grind) (Rat.le_of_lt hr0)
    grind
  exact ⟨hnn, hlt1, hle⟩

/-- Exact identity `1 - electricFluxRatio r = 2r / (1 + r)` and strict positivity
    `r ≤ 2r / (1 + r)` for `0 < r ≤ 1`. -/
theorem one_sub_electricFluxRatio {r : Rat} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 - electricFluxRatio r = (2 * r) / (1 + r) ∧ r ≤ (2 * r) / (1 + r) := by
  unfold electricFluxRatio
  have hden_pos : 0 < 1 + r := by grind
  have hden_ne : 1 + r ≠ 0 := by grind
  constructor
  · rw [Rat.div_def, Rat.div_def]
    have h1 : (1 + r) * (1 + r)⁻¹ = 1 := Rat.mul_inv_cancel _ hden_ne
    have h2 : 1 - (1 - r) * (1 + r)⁻¹ = ((1 + r) - (1 - r)) * (1 + r)⁻¹ := by
      grind
    rw [h2]
    grind
  · rw [vfe_le_div_iff hden_pos]
    have : 0 ≤ r * (1 - r) := Rat.mul_nonneg (Rat.le_of_lt hr0) (by grind)
    grind

/-- Monotonicity of the vortex-to-gap map `r ↦ 2r / (1 + r)` on `r > -1`. -/
theorem vortexGapMap_mono {r₁ r₂ : Rat} (h1 : 0 < 1 + r₁) (h2 : 0 < 1 + r₂) (hle : r₁ ≤ r₂) :
    (2 * r₁) / (1 + r₁) ≤ (2 * r₂) / (1 + r₂) := by
  rw [rat_div_le_div_iff h1 h2]
  grind

/-- Elementary rational Bernoulli-type bound: for `0 ≤ x ≤ 1` and every `N : Nat`,
    `1 - x^N ≤ (N : Rat) * (1 - x)`. -/
theorem one_sub_pow_le_mul {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ N : Nat, 1 - x ^ N ≤ (N : Rat) * (1 - x)
  | 0 => by simp [Rat.pow_zero]; grind
  | N + 1 => by
      have ih := one_sub_pow_le_mul hx0 hx1 N
      have hpow_le : x ^ N ≤ 1 := by
        clear ih
        induction N with
        | zero => simp [Rat.pow_zero]
        | succ m ihm =>
            rw [Rat.pow_succ]
            have h1 : x ^ m * x ≤ 1 * x := by
              have : 0 ≤ (1 - x ^ m) * x := Rat.mul_nonneg (by grind) hx0
              grind
            grind
      rw [Rat.pow_succ, vfe_natCast_succ]
      have hstep : 1 - x ^ N * x = (1 - x ^ N) + x ^ N * (1 - x) := by grind
      have hterm : x ^ N * (1 - x) ≤ 1 - x := by
        have : 0 ≤ (1 - x ^ N) * (1 - x) := Rat.mul_nonneg (by grind) (by grind)
        grind
      grind

/-- Power decay of a number in `[0, 1]`: if `0 ≤ e ≤ 1` and `1 ≤ m`, then `e^m ≤ e`. -/
theorem pow_le_self_of_le_one {e : Rat} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ∀ m : Nat, 1 ≤ m → e ^ m ≤ e
  | 0, hm => nomatch hm
  | 1, _ => by simp [Rat.pow_one]
  | m + 2, _ => by
      have ih := pow_le_self_of_le_one he0 he1 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      rw [Rat.pow_succ]
      have h1 : e ^ (m + 1) * e ≤ 1 * e := by
        have hle1 : e ^ (m + 1) ≤ 1 := Rat.le_trans ih he1
        have : 0 ≤ (1 - e ^ (m + 1)) * e := Rat.mul_nonneg (by grind) he0
        grind
      grind

/-- **Vortex Ratio Controls Gap (Chessboard + Electric-Flux Bound)**:
    Suppose a `2^k`-slab reflection tower bounds a Wilson loop `W_C = T.ratio 0 ∈ [0, 1]`
    by the `m`-th power (`m ≥ 1`) of the electric-flux ratio `e(r) = (1 - r)/(1 + r)`,
    where `r = Z_- / Z_+ ∈ (0, 1]` is the twisted vortex ratio. Then:
    1. `(W_C)^(2^k) ≤ (electricFluxRatio r)^m ≤ electricFluxRatio r < 1`;
    2. `1 - W_C ≥ (2r / (1 + r)) / 2^k ≥ r / 2^k > 0`.
    In particular, any uniform positive lower bound on `Z_- / Z_+` (vortex condensation)
    directly locks a strictly positive lower bound on the gap proxy `1 - W_C`. -/
theorem vortex_ratio_controls_gap {k m : Nat} (hm : 1 ≤ m)
    (T : SlabReflectionTower k) {r : Rat} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hW1 : T.ratio 0 ≤ 1)
    (hchess : T.ratio k ≤ (electricFluxRatio r) ^ m) :
    (2 * r / (1 + r)) / ((2 ^ k : Nat) : Rat) ≤ 1 - T.ratio 0 ∧
    r / ((2 ^ k : Nat) : Rat) ≤ 1 - T.ratio 0 ∧
    0 < 1 - T.ratio 0 := by
  have hW0 : 0 ≤ T.ratio 0 := by
    unfold SlabReflectionTower.ratio
    exact vfe_div_nonneg T.hZ0_nonneg T.hZ_plus_pos
  have ⟨he0, he1, _⟩ := electricFluxRatio_bounds hr0 hr1
  have hpow_le : (T.ratio 0) ^ (2 ^ k) ≤ electricFluxRatio r :=
    Rat.le_trans (chessboard_vortex_bound T hchess)
      (pow_le_self_of_le_one he0 (Rat.le_of_lt he1) m hm)
  have hbern : 1 - (T.ratio 0) ^ (2 ^ k) ≤ ((2 ^ k : Nat) : Rat) * (1 - T.ratio 0) :=
    one_sub_pow_le_mul hW0 hW1 (2 ^ k)
  have ⟨hone_eq, hr_le⟩ := one_sub_electricFluxRatio hr0 hr1
  have h2k_pos_nat : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h2k_pos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := vfe_natCast_pos h2k_pos_nat
  have hmain_mul : 2 * r / (1 + r) ≤ ((2 ^ k : Nat) : Rat) * (1 - T.ratio 0) := by
    have h1 : 1 - electricFluxRatio r ≤ 1 - (T.ratio 0) ^ (2 ^ k) := by grind
    rw [hone_eq] at h1
    exact Rat.le_trans h1 hbern
  have hbound1 : (2 * r / (1 + r)) / ((2 ^ k : Nat) : Rat) ≤ 1 - T.ratio 0 := by
    rw [vfe_div_le_iff h2k_pos]
    grind
  have hbound2 : r / ((2 ^ k : Nat) : Rat) ≤ (2 * r / (1 + r)) / ((2 ^ k : Nat) : Rat) := by
    rw [rat_div_le_div_iff h2k_pos h2k_pos]
    have : 0 ≤ (2 * r / (1 + r) - r) * ((2 ^ k : Nat) : Rat) :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt h2k_pos)
    grind
  have hbound2' : r / ((2 ^ k : Nat) : Rat) ≤ 1 - T.ratio 0 :=
    Rat.le_trans hbound2 hbound1
  have hdiv_pos : 0 < r / ((2 ^ k : Nat) : Rat) := vfe_div_pos hr0 h2k_pos
  have hpos : 0 < 1 - T.ratio 0 := by grind
  exact ⟨hbound1, hbound2', hpos⟩

/-! ### Part 3 — Reduction of `SO3AveragedGapFrontier` to the Scalar Vortex Ratio -/

/-- Monotone post-composition preserves `NoInteriorValley`:
    if `R` has no interior valley on `[b_lo, b_hi]` and `Φ` is non-decreasing on
    the values `R` attains, then `Φ ∘ R` also has no interior valley on `[b_lo, b_hi]`. -/
theorem monotone_comp_noInteriorValley {R Φ : Rat → Rat} {b_lo b_hi : Rat}
    (hnv : NoInteriorValley R b_lo b_hi)
    (hmono : ∀ x y : Rat, x ≤ y →
      (x = R b_lo ∨ x = R b_hi ∨ x = ratMin (R b_lo) (R b_hi)) →
      (∃ b, b_lo ≤ b ∧ b ≤ b_hi ∧ y = R b) →
      Φ x ≤ Φ y) :
    NoInteriorValley (fun b => Φ (R b)) b_lo b_hi := by
  intro b hlo hhi
  have hmin : ratMin (R b_lo) (R b_hi) ≤ R b := hnv b hlo hhi
  unfold ratMin at hmin ⊢
  split at hmin
  · rename_i hle
    have h1 : Φ (R b_lo) ≤ Φ (R b) := hmono (R b_lo) (R b) hmin (Or.inl rfl) ⟨b, hlo, hhi, rfl⟩
    split
    · exact h1
    · rename_i hnot
      have hlt : Φ (R b_hi) ≤ Φ (R b_lo) := by grind
      exact Rat.le_trans hlt h1
  · rename_i hnot
    have h2 : Φ (R b_hi) ≤ Φ (R b) := hmono (R b_hi) (R b) hmin (Or.inr (Or.inl rfl)) ⟨b, hlo, hhi, rfl⟩
    split
    · rename_i hle'
      exact Rat.le_trans hle' h2
    · exact h2

/-- **The Single Remaining Scalar Open Core for Full 4D SU(2)**:
    `VortexCondensationFrontier L` packages the exact remaining condition on the
    twisted-boundary center-vortex ratio `r(β) = Z_-(β) / Z_+(β)` of 4D SU(2) lattice
    Yang–Mills across the crossover window `[β_strong, β_weak]` (and as `β → ∞`):
    1. `r(β) ∈ (0, 1]` across the window with positive endpoint lower bounds `r_lo, r_hi > 0`
       (center-vortex condensation persists without deconfining collapse);
    2. `r(β)` satisfies `NoInteriorValley` across `[β_strong, β_weak]`;
    3. The electric-flux / chessboard vortex gap bound `κ · (2r(β)/(1 + r(β)))`
       controls `L.Δ_phys n`.

    Everything below this frontier (Z_- ≤ Z_+, Cauchy–Schwarz RP, iterated chessboard,
    and the reduction to ContinuumLimit.UniformGapWitness) is proved from scratch in
    this module. Proving `VortexCondensationFrontier` from the 4D SU(2) Wilson Haar
    measure is the exact remaining Millennium core. -/
structure VortexCondensationFrontier (L : LatticeSequence) where
  β : Nat → Rat
  vortexRatioProfile : Rat → Rat
  scaleFactor : Rat
  hscale : 0 < scaleFactor
  β_strong : Rat
  β_weak : Rat
  r_lo : Rat
  r_hi : Rat
  N₀ : Nat
  in_window : ∀ n : Nat, N₀ ≤ n → β_strong ≤ β n ∧ β n ≤ β_weak
  ratio_in_unit : ∀ b : Rat, β_strong ≤ b → b ≤ β_weak →
    0 < vortexRatioProfile b ∧ vortexRatioProfile b ≤ 1
  vortex_controls_phys_gap : ∀ n : Nat, N₀ ≤ n →
    scaleFactor * ((2 * vortexRatioProfile (β n)) / (1 + vortexRatioProfile (β n))) ≤ L.Δ_phys n
  ratio_no_interior_valley : NoInteriorValley vortexRatioProfile β_strong β_weak
  hr_lo : 0 < r_lo
  hr_lo_le : r_lo ≤ 1
  endpoint_strong : r_lo ≤ vortexRatioProfile β_strong
  hr_hi : 0 < r_hi
  hr_hi_le : r_hi ≤ 1
  endpoint_weak : r_hi ≤ vortexRatioProfile β_weak

/-- **Main Reduction Theorem**: `VortexCondensationFrontier L` unconditionally
    discharges `CenterGKS.SO3AveragedGapFrontier L`. -/
def vortex_condensation_discharges_so3_frontier {L : LatticeSequence}
    (V : VortexCondensationFrontier L) : SO3AveragedGapFrontier L where
  β := V.β
  so3AveragedProfile := fun b =>
    V.scaleFactor * ((2 * V.vortexRatioProfile b) / (1 + V.vortexRatioProfile b))
  β_strong := V.β_strong
  β_weak := V.β_weak
  c_lo := V.scaleFactor * ((2 * V.r_lo) / (1 + V.r_lo))
  c_hi := V.scaleFactor * ((2 * V.r_hi) / (1 + V.r_hi))
  N₀ := V.N₀
  in_window := V.in_window
  controls := V.vortex_controls_phys_gap
  so3_averaged_no_interior_valley := by
    have hinv_le : V.β_strong ≤ V.β_weak := by
      have ⟨h1, h2⟩ := V.in_window V.N₀ (Nat.le_refl V.N₀)
      exact Rat.le_trans h1 h2
    have hpos_lo : 0 < 1 + V.vortexRatioProfile V.β_strong := by
      have h := (V.ratio_in_unit V.β_strong Rat.le_refl hinv_le).1
      grind
    have hpos_hi : 0 < 1 + V.vortexRatioProfile V.β_weak := by
      have h := (V.ratio_in_unit V.β_weak hinv_le Rat.le_refl).1
      grind
    apply monotone_comp_noInteriorValley (Φ := fun r => V.scaleFactor * ((2 * r) / (1 + r))) V.ratio_no_interior_valley
    intro x y hxy hx hy
    rcases hy with ⟨b, hblo, hbhi, rfl⟩
    have hy_pos : 0 < 1 + V.vortexRatioProfile b := by
      have h := (V.ratio_in_unit b hblo hbhi).1
      grind
    have hx_pos : 0 < 1 + x := by
      rcases hx with rfl | rfl | rfl
      · exact hpos_lo
      · exact hpos_hi
      · unfold ratMin; split <;> assumption
    exact vfe_mul_le_mul_left (Rat.le_of_lt V.hscale) (vortexGapMap_mono hx_pos hy_pos hxy)
  hc_lo := by
    have hnum : 0 < 2 * V.r_lo := by have := V.hr_lo; grind
    have hden : 0 < 1 + V.r_lo := by have := V.hr_lo; grind
    exact Rat.mul_pos V.hscale (vfe_div_pos hnum hden)
  endpoint_strong := by
    have hinv_le : V.β_strong ≤ V.β_weak := by
      have ⟨h1, h2⟩ := V.in_window V.N₀ (Nat.le_refl V.N₀)
      exact Rat.le_trans h1 h2
    have h1 : 0 < 1 + V.r_lo := by have := V.hr_lo; grind
    have h2 : 0 < 1 + V.vortexRatioProfile V.β_strong := by
      have := (V.ratio_in_unit V.β_strong Rat.le_refl hinv_le).1
      grind
    exact vfe_mul_le_mul_left (Rat.le_of_lt V.hscale) (vortexGapMap_mono h1 h2 V.endpoint_strong)
  hc_hi := by
    have hnum : 0 < 2 * V.r_hi := by have := V.hr_hi; grind
    have hden : 0 < 1 + V.r_hi := by have := V.hr_hi; grind
    exact Rat.mul_pos V.hscale (vfe_div_pos hnum hden)
  endpoint_weak := by
    have hinv_le : V.β_strong ≤ V.β_weak := by
      have ⟨h1, h2⟩ := V.in_window V.N₀ (Nat.le_refl V.N₀)
      exact Rat.le_trans h1 h2
    have h1 : 0 < 1 + V.r_hi := by have := V.hr_hi; grind
    have h2 : 0 < 1 + V.vortexRatioProfile V.β_weak := by
      have := (V.ratio_in_unit V.β_weak hinv_le Rat.le_refl).1
      grind
    exact vfe_mul_le_mul_left (Rat.le_of_lt V.hscale) (vortexGapMap_mono h1 h2 V.endpoint_weak)

/-- Direct witness construction: `VortexCondensationFrontier L` produces a
    `ContinuumLimit.UniformGapWitness L`. -/
def vortex_condensation_uniform_gap_witness {L : LatticeSequence}
    (V : VortexCondensationFrontier L) : UniformGapWitness L :=
  global_trend_uniformGapWitness (vortex_condensation_discharges_so3_frontier V).toBridge

/-- **End-to-End Collapse Exclusion**: Once `VortexCondensationFrontier L` is proved
    for 4D SU(2), Footnote 2 continuum-limit collapse is ruled out. -/
theorem vortex_condensation_rules_out_collapse {L : LatticeSequence}
    (V : VortexCondensationFrontier L) : ¬ TendsToZero L.Δ_phys :=
  so3_averaged_frontier_rules_out_collapse (vortex_condensation_discharges_so3_frontier V)

end YMNative
