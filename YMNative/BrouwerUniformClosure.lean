/-
  YMNative/BrouwerUniformClosure.lean
  Brouwer's constructive Fan Theorem (inductive bars -> uniform depth),
  discrete Brouwer hemisphere / monopole-parity invariance on SU(2) = S^3,
  finite-ensemble Haar-average non-cancellation of the SU(2) transverse
  softening, and an honest closure bridge to the continuum-limit gap witness.

  Parts
  1. Constructive Brouwer Fan Theorem.
     `IndBar P s` is Brouwer's inductive bar on the binary fan, children
     `s ++ [false]` and `s ++ [true]`.  Structural induction on the bar computes a
     uniform depth `N` such that every infinite dyadic path `f : Nat -> Bool` meets a
     barred node `prefixOf f k` with `k <= N`.  With an antitone positive depth
     profile `bound`, this yields one global constant `c1 = bound N > 0`.
  2. Discrete Brouwer degree / hemisphere invariance on SU2Q (S^3).
     A finite path from the north open hemisphere (halfTr > 0) to the south one
     (halfTr < 0) must contain a step with halfTr(g t) * halfTr(g (t+1)) <= 0.
     The 6-face hemisphere parity m_c = prod hemiSign(P_f) is conserved along any
     deformation keeping every face in the same open hemisphere; hence the
     explicit m_c = -1 monopole cube cannot be deformed to the m_c = +1 trivial
     cube without some face changing hemisphere (reaching or crossing the
     equator; a south-hemisphere face has wilsonAction > 1, an equatorial one
     has wilsonAction = 1).
  3. Finite-ensemble Haar-average non-cancellation.
     Symmetrized +-s averaging kills every odd perturbation on every
     configuration and in the ensemble expectation; a self-contained finite
     Jensen bound (tangent inequality of ExpModel) gives
     E(-<dS>) <= <E(-dS)> = Z_- / Z_+; a pointwise uniform discount
     dS_trans <= (1 - delta) dS_U1 survives positive-weight averaging exactly.
  4. Honest closure bridge `BrouwerBarClosureFrontier`.

  Constructivity note.  All proofs are direct: structural induction, decidable
  Rat / Bool case splits, and rational arithmetic; no Classical.em, no
  by_contra.  However, in Lean v4.37.0-rc1 the core definition of Rat
  arithmetic (e.g. Rat.add) is compiled through well-founded recursion
  (WellFounded.fixF, which uses Classical.choice).  Consequently
  `#print axioms` reports Classical.choice for every declaration whose type or
  proof mentions Rat -- even `(3/5 : Rat) = 3/5 := rfl`.  The Nat-only fan
  statements are audited separately.

  Note on `IndBar`: it is defined as a Type (data), not a Prop, exactly as
  Brouwer's bar is a construction.  A Prop-valued bar cannot be eliminated into
  Nat/Type, so the uniform depth N could only be extracted from it with
  Classical.choice.  As data, the depth `barHeight` is computed by recursion.

  OPEN (not proved here): constructing the actual inductive bar IndBar (or a
  uniform transverse-expectation discount <dS_trans>_b <= (1 - delta) <dS_U1>_b
  across the crossover b ~ O(1)) for the full interacting 4D SU(2) Wilson Haar
  measure.  This file proves the Brouwer / topological / finite-ensemble lemmas
  unconditionally and records that remaining step as explicit hypotheses.

  Pure Lean 4 (v4.37.0-rc1), no Mathlib, zero sorry, zero custom axioms,
  zero native_decide.
-/

import YMNative.HaarShiftNonAbelian

namespace YMNative
namespace BrouwerClosure

/-! ### Part 0 -- Small rational helpers (decidable case splits only) -/

theorem bc_mul_le_mul_left {a b c : Rat} (hc : 0 <= c) (hab : a <= b) : c * a <= c * b :=
  Rat.mul_le_mul_of_nonneg_left hab hc

theorem bc_mul_le_mul_right {a b c : Rat} (hc : 0 <= c) (hab : a <= b) : a * c <= b * c :=
  Rat.mul_le_mul_of_nonneg_right hab hc

/-- Ring normalization for rational identities (simp only, no grind). -/
macro "bc_ring" : tactic =>
  `(tactic| simp [Rat.mul_add, Rat.add_mul, Rat.mul_one, Rat.one_mul, Rat.mul_comm,
    Rat.add_comm, Rat.sub_eq_add_neg, Rat.mul_neg, Rat.neg_mul, Rat.add_assoc, Rat.mul_assoc,
    Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add, Rat.mul_zero,
    Rat.zero_mul, Rat.neg_neg, Rat.neg_add, Rat.neg_zero,
    Rat.add_left_comm, Rat.mul_assoc])

theorem bc_neg_zero : -(0 : Rat) = 0 := by bc_ring

/-- `a < 0` gives `0 < -a`. -/
theorem bc_pos_neg_of_neg {a : Rat} (h : a < 0) : 0 < -a := by
  have := Rat.neg_lt_neg h
  rwa [bc_neg_zero] at this

/-- `0 < a` gives `-a < 0`. -/
theorem bc_neg_neg_of_pos {a : Rat} (h : 0 < a) : -a < 0 := by
  have := Rat.neg_lt_neg h
  rwa [bc_neg_zero] at this

theorem bc_not_pos_of_neg {a : Rat} (h : a < 0) : ¬ 0 < a :=
  fun hp => Rat.lt_irrefl (YMNative.rat_lt_trans hp h)

theorem bc_not_neg_of_pos {a : Rat} (h : 0 < a) : ¬ a < 0 :=
  fun hn => Rat.lt_irrefl (YMNative.rat_lt_trans h hn)

theorem bc_not_pos_of_zero {a : Rat} (h : a = 0) : ¬ 0 < a := by
  rw [h]; exact Rat.lt_irrefl

theorem bc_not_neg_of_zero {a : Rat} (h : a = 0) : ¬ a < 0 := by
  rw [h]; exact Rat.lt_irrefl

/-- Not positive and not negative means zero. -/
theorem bc_eq_zero_of_not_pos_not_neg {a : Rat} (h1 : ¬ 0 < a) (h2 : ¬ a < 0) : a = 0 :=
  Rat.le_antisymm (Rat.not_lt.mp h1) (Rat.not_lt.mp h2)

/-- Not negative and nonzero means positive. -/
theorem bc_pos_of_not_neg_of_ne {a : Rat} (h1 : ¬ a < 0) (h2 : a ≠ 0) : 0 < a :=
  Rat.lt_of_le_of_ne (Rat.not_lt.mp h1) (Ne.symm h2)

/-- Not positive and nonzero means negative. -/
theorem bc_neg_of_not_pos_of_ne {a : Rat} (h1 : ¬ 0 < a) (h2 : a ≠ 0) : a < 0 :=
  Rat.lt_of_le_of_ne (Rat.not_lt.mp h1) h2

theorem bc_ne_zero_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun he => bc_not_pos_of_zero he h

theorem bc_ne_zero_of_neg {a : Rat} (h : a < 0) : a ≠ 0 :=
  fun he => bc_not_neg_of_zero he h

/-- Positive times negative is negative. -/
theorem bc_mul_neg_of_pos_of_neg {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Rat.mul_pos ha (bc_pos_neg_of_neg hb)
  rw [Rat.mul_neg] at h
  have h2 := bc_neg_neg_of_pos h
  rwa [Rat.neg_neg] at h2

/-- Negative times positive is negative. -/
theorem bc_mul_neg_of_neg_of_pos {a b : Rat} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Rat.mul_pos (bc_pos_neg_of_neg ha) hb
  rw [Rat.neg_mul] at h
  have h2 := bc_neg_neg_of_pos h
  rwa [Rat.neg_neg] at h2

/-- Negative times negative is positive. -/
theorem bc_mul_pos_of_neg_of_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h := Rat.mul_pos (bc_pos_neg_of_neg ha) (bc_pos_neg_of_neg hb)
  rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h

theorem bc_not_lt_of_le {a b : Rat} (h : a ≤ b) : ¬ b < a :=
  fun hlt => Rat.lt_irrefl (YMNative.rat_lt_of_lt_of_le hlt h)

theorem bc_not_le_of_lt {a b : Rat} (h : a < b) : ¬ b ≤ a :=
  fun hle => Rat.lt_irrefl (YMNative.rat_lt_of_lt_of_le h hle)

/-- `x < x + y` when `0 < y`. -/
theorem bc_lt_add_of_pos_right {x y : Rat} (hy : 0 < y) : x < x + y := by
  have := (Rat.add_lt_add_left (a := 0) (b := y) (c := x)).mpr hy
  rwa [Rat.add_zero] at this

/-- If `0 < x * c` and `0 < c` then `0 < x`. -/
theorem bc_pos_of_mul_pos_right {x c : Rat} (h : 0 < x * c) (hc : 0 < c) : 0 < x := by
  by_cases hx : 0 < x
  · exact hx
  · have hxle : x ≤ 0 := Rat.not_lt.mp hx
    have hle : x * c ≤ 0 * c := bc_mul_le_mul_right (Rat.le_of_lt hc) hxle
    rw [Rat.zero_mul] at hle
    exact absurd hle (bc_not_le_of_lt h)

/-- `0 < 3/5`. -/
theorem bc_three_fifths_pos : (0 : Rat) < 3 / 5 :=
  bc_pos_of_mul_pos_right (c := 5)
    (by rw [show (3 / 5 : Rat) * 5 = 3 by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]]
        decide)
    (by decide)

/-- `0 < 7/25`. -/
theorem bc_seven_25_pos : (0 : Rat) < 7 / 25 :=
  bc_pos_of_mul_pos_right (c := 25)
    (by rw [show (7 / 25 : Rat) * 25 = 7 by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]]
        decide)
    (by decide)

/-- `-7/25 < 0`. -/
theorem bc_neg_seven_25_neg : (-7 / 25 : Rat) < 0 := by
  have e : (-7 / 25 : Rat) = -(7 / 25) := by
    rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
  rw [e]
  exact bc_neg_neg_of_pos bc_seven_25_pos

/-- `0 < 9/25`. -/
theorem bc_nine_25_pos : (0 : Rat) < 9 / 25 :=
  bc_pos_of_mul_pos_right (c := 25)
    (by rw [show (9 / 25 : Rat) * 25 = 9 by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]]
        decide)
    (by decide)

/-! ### Part 1 -- Constructive Brouwer Fan Theorem -/

/-- Prefix of length `k` of an infinite dyadic path `f : Nat -> Bool`. -/
def prefixOf (f : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | k + 1 => prefixOf f k ++ [f k]

theorem prefixOf_length (f : Nat -> Bool) (k : Nat) : (prefixOf f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixOf, ih]

/-- If a path agrees with a node `s` up to depth `s.length`, its next prefix is the
    child `s ++ [f s.length]`. -/
theorem prefixOf_succ_of_eq (f : Nat -> Bool) (s : List Bool)
    (h : prefixOf f s.length = s) : prefixOf f (s.length + 1) = s ++ [f s.length] := by
  show prefixOf f s.length ++ [f s.length] = s ++ [f s.length]
  rw [h]

/-- Brouwer's inductive bar on the binary fan.  A node is barred if it satisfies
    `P` now, or if both of its children are barred. -/
inductive IndBar (P : List Bool -> Prop) : List Bool -> Type where
  | now {s : List Bool} : P s -> IndBar P s
  | step {s : List Bool} : IndBar P (s ++ [false]) -> IndBar P (s ++ [true]) -> IndBar P s

/-- Computable uniform bar height: `0` at a node barred now, and
    `max h_false h_true + 1` at a step node. -/
def barHeight {P : List Bool -> Prop} : {s : List Bool} -> IndBar P s -> Nat
  | _, .now _ => 0
  | _, .step hF hT => max (barHeight hF) (barHeight hT) + 1

/-- Localized fan bound: a bar at `s` gives a uniform depth `N` for every path
    passing through `s`. -/
theorem indBar_uniform_bound_at {P : List Bool -> Prop} {s : List Bool}
    (h : IndBar P s) :
    Exists fun N : Nat => forall f : Nat -> Bool, prefixOf f s.length = s ->
      Exists fun k : Nat => s.length <= k /\ k <= s.length + N /\ P (prefixOf f k) := by
  induction h with
  | @now s hP =>
    refine Exists.intro 0 (fun f hf => ?_)
    refine Exists.intro s.length ?_
    refine And.intro (Nat.le_refl _) (And.intro ?_ ?_)
    . exact Nat.le_add_right _ _
    . rw [hf]; exact hP
  | @step s _ _ ihF ihT =>
    match ihF, ihT with
    | Exists.intro NF hF, Exists.intro NT hT =>
      refine Exists.intro (max NF NT + 1) (fun f hf => ?_)
      have hchild := prefixOf_succ_of_eq f s hf
      cases hb : f s.length with
      | false =>
        rw [hb] at hchild
        have hlen : (s ++ [false]).length = s.length + 1 := by simp
        have hagree : prefixOf f (s ++ [false]).length = s ++ [false] := by
          rw [hlen]; exact hchild
        match hF f hagree with
        | Exists.intro k hk =>
          obtain ⟨hk1, hk2, hkP⟩ := hk
          refine Exists.intro k ?_
          refine And.intro ?_ (And.intro ?_ hkP)
          . rw [hlen] at hk1
            exact Nat.le_trans (Nat.le_succ _) hk1
          . rw [hlen] at hk2
            have hm := Nat.le_max_left NF NT
            have h3 : k <= s.length + 1 + NF := hk2
            have h4 : s.length + 1 + NF <= s.length + 1 + max NF NT :=
              Nat.add_le_add_left hm _
            have h5 := Nat.le_trans h3 h4
            rw [Nat.add_assoc, Nat.add_comm 1 (max NF NT)] at h5
            exact h5
      | true =>
        rw [hb] at hchild
        have hlen : (s ++ [true]).length = s.length + 1 := by simp
        have hagree : prefixOf f (s ++ [true]).length = s ++ [true] := by
          rw [hlen]; exact hchild
        match hT f hagree with
        | Exists.intro k hk =>
          obtain ⟨hk1, hk2, hkP⟩ := hk
          refine Exists.intro k ?_
          refine And.intro ?_ (And.intro ?_ hkP)
          . rw [hlen] at hk1
            exact Nat.le_trans (Nat.le_succ _) hk1
          . rw [hlen] at hk2
            have hm := Nat.le_max_right NF NT
            have h3 : k <= s.length + 1 + NT := hk2
            have h4 : s.length + 1 + NT <= s.length + 1 + max NF NT :=
              Nat.add_le_add_left hm _
            have h5 := Nat.le_trans h3 h4
            rw [Nat.add_assoc, Nat.add_comm 1 (max NF NT)] at h5
            exact h5

/-- **Constructive Brouwer Fan Theorem**: an inductive bar at the root yields a
    single uniform depth `N` such that EVERY infinite dyadic path hits a barred
    node within the first `N` steps. -/
theorem brouwer_fan_uniform_bound {P : List Bool -> Prop} (h : IndBar P []) :
    Exists fun N : Nat => forall f : Nat -> Bool,
      Exists fun k : Nat => k <= N /\ P (prefixOf f k) := by
  match indBar_uniform_bound_at h with
  | Exists.intro N hN =>
    refine Exists.intro N (fun f => ?_)
    match hN f rfl with
    | Exists.intro k hk =>
      obtain ⟨_, hk2, hkP⟩ := hk
      refine Exists.intro k (And.intro ?_ hkP)
      rw [List.length_nil, Nat.zero_add] at hk2
      exact hk2

/-- Localized monotone threshold lift. -/
theorem indBar_uniform_lower_bound_at {P : List Bool -> Prop} {s : List Bool}
    (val : List Bool -> Rat) (bound : Nat -> Rat)
    (hanti : forall m n : Nat, m <= n -> bound n <= bound m)
    (hpos : forall n : Nat, 0 < bound n)
    (hval : forall t : List Bool, P t -> bound t.length <= val t)
    (h : IndBar P s) :
    Exists fun N : Nat => forall f : Nat -> Bool, prefixOf f s.length = s ->
      Exists fun k : Nat => s.length <= k /\ k <= s.length + N /\
        0 < bound (s.length + N) /\ bound (s.length + N) <= val (prefixOf f k) := by
  match indBar_uniform_bound_at h with
  | Exists.intro N hN =>
    refine Exists.intro N (fun f hf => ?_)
    match hN f hf with
    | Exists.intro k hk =>
      obtain ⟨hk1, hk2, hkP⟩ := hk
      refine Exists.intro k ?_
      refine And.intro hk1 (And.intro hk2 (And.intro (hpos _) ?_))
      have hlen : (prefixOf f k).length = k := prefixOf_length f k
      have hb := hval _ hkP
      rw [hlen] at hb
      exact Rat.le_trans (hanti k (s.length + N) hk2) hb

/-- **Constructive Monotone Threshold Lift (Fan Theorem => global uniform constant)**:
    if every barred node has `val s >= bound s.length > 0` with `bound` antitone,
    then a root bar produces ONE global constant `c1 = bound N > 0` such that every
    infinite dyadic path attains `val (prefixOf f k) >= c1` for some `k <= N`. -/
theorem brouwer_fan_uniform_lower_bound {P : List Bool -> Prop}
    (val : List Bool -> Rat) (bound : Nat -> Rat)
    (hanti : forall m n : Nat, m <= n -> bound n <= bound m)
    (hpos : forall n : Nat, 0 < bound n)
    (hval : forall t : List Bool, P t -> bound t.length <= val t)
    (h : IndBar P []) :
    Exists fun N : Nat => 0 < bound N /\
      forall f : Nat -> Bool, Exists fun k : Nat => k <= N /\ bound N <= val (prefixOf f k) := by
  match indBar_uniform_lower_bound_at val bound hanti hpos hval h with
  | Exists.intro N hN =>
    refine Exists.intro N (And.intro (hpos N) (fun f => ?_))
    match hN f rfl with
    | Exists.intro k hk =>
      obtain ⟨_, hk2, _, hle⟩ := hk
      simp only [List.length_nil, Nat.zero_add] at hk2 hle
      exact Exists.intro k (And.intro hk2 hle)

/-! ### Part 2 -- Discrete Brouwer Hemisphere Invariance on SU(2) = S^3 -/

/-- `U` and `V` lie in the same open hemisphere of `S^3` (north `halfTr > 0` or south
    `halfTr < 0`). -/
def SameHemisphere (U V : SU2Q) : Prop :=
  (0 < halfTr U /\ 0 < halfTr V) \/ (halfTr U < 0 /\ halfTr V < 0)

/-- Hemisphere sign: `+1` north, `-1` south, `0` on the equator `halfTr = 0`. -/
def hemiSign (U : SU2Q) : Int :=
  if 0 < halfTr U then 1 else if halfTr U < 0 then -1 else 0

theorem hemiSign_pos {U : SU2Q} (h : 0 < halfTr U) : hemiSign U = 1 := by
  unfold hemiSign; rw [ite_eq_left h]

theorem hemiSign_neg {U : SU2Q} (h : halfTr U < 0) : hemiSign U = -1 := by
  unfold hemiSign
  have hn : Not (0 < halfTr U) := bc_not_pos_of_neg h
  rw [ite_eq_right hn, ite_eq_left h]

theorem hemiSign_eq_zero {U : SU2Q} (h : halfTr U = 0) : hemiSign U = 0 := by
  unfold hemiSign
  have h1 : Not (0 < halfTr U) := bc_not_pos_of_zero h
  have h2 : Not (halfTr U < 0) := bc_not_neg_of_zero h
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Off the equator the hemisphere sign is nonzero. -/
theorem hemiSign_ne_zero {U : SU2Q} (h : halfTr U ≠ 0) : hemiSign U ≠ 0 := by
  by_cases hp : 0 < halfTr U
  . rw [hemiSign_pos hp]; decide
  . have hn : halfTr U < 0 := bc_neg_of_not_pos_of_ne hp h
    rw [hemiSign_neg hn]; decide

/-- Same open hemisphere implies equal hemisphere signs. -/
theorem hemiSign_eq_of_sameHemisphere {U V : SU2Q} (h : SameHemisphere U V) :
    hemiSign U = hemiSign V := by
  rcases h with ⟨hU, hV⟩ | ⟨hU, hV⟩
  . rw [hemiSign_pos hU, hemiSign_pos hV]
  . rw [hemiSign_neg hU, hemiSign_neg hV]

/-- Same open hemisphere implies both endpoints off the equator. -/
theorem sameHemisphere_off_equator {U V : SU2Q} (h : SameHemisphere U V) :
    halfTr U ≠ 0 /\ halfTr V ≠ 0 := by
  rcases h with ⟨hU, hV⟩ | ⟨hU, hV⟩
  . exact And.intro (bc_ne_zero_of_pos hU) (bc_ne_zero_of_pos hV)
  . exact And.intro (bc_ne_zero_of_neg hU) (bc_ne_zero_of_neg hV)

/-- Off the equator, `hemiSign` agrees with `MonopoleCell.plaqSign`. -/
theorem hemiSign_eq_plaqSign {U : SU2Q} (h : halfTr U ≠ 0) : hemiSign U = plaqSign U := by
  unfold plaqSign
  by_cases hn : halfTr U < 0
  . rw [hemiSign_neg hn, ite_eq_left hn]
  . have hp : 0 < halfTr U := bc_pos_of_not_neg_of_ne hn h
    rw [hemiSign_pos hp, ite_eq_right hn]

/-- **Equator-Barrier Theorem**: any finite discrete path in `SU(2) = S^3` that starts
    in the north open hemisphere and ends in the south open hemisphere has an
    explicit step `t < T` with `halfTr (g t) * halfTr (g (t+1)) <= 0`. -/
theorem su2_sign_flip_requires_equator (g : Nat -> SU2Q) :
    forall T : Nat, 0 < halfTr (g 0) -> halfTr (g T) < 0 ->
      Exists fun t : Nat => t < T /\ halfTr (g t) * halfTr (g (t + 1)) <= 0 := by
  intro T
  induction T with
  | zero =>
    intro h0 hT
    exact absurd hT (bc_not_neg_of_pos h0)
  | succ n ih =>
    intro h0 hT
    by_cases hn : 0 < halfTr (g n)
    . refine Exists.intro n (And.intro (Nat.lt_succ_self n) ?_)
      have hneg : halfTr (g (n + 1)) < 0 := hT
      exact Rat.le_of_lt (bc_mul_neg_of_pos_of_neg hn hneg)
    . by_cases hz : halfTr (g n) < 0
      . match ih h0 hz with
        | Exists.intro t ht =>
          exact Exists.intro t (And.intro (Nat.lt_succ_of_lt ht.1) ht.2)
      . refine Exists.intro n (And.intro (Nat.lt_succ_self n) ?_)
        have hzero : halfTr (g n) = 0 := bc_eq_zero_of_not_pos_not_neg hn hz
        rw [hzero, Rat.zero_mul]
        exact Rat.le_refl

/-- If two elements have nonpositive product of traces, they are not in the same
    open hemisphere. -/
theorem not_sameHemisphere_of_mul_nonpos {U V : SU2Q}
    (hmul : halfTr U * halfTr V <= 0) : Not (SameHemisphere U V) := by
  intro h
  rcases h with ⟨hU, hV⟩ | ⟨hU, hV⟩
  . exact bc_not_lt_of_le hmul (Rat.mul_pos hU hV)
  . exact bc_not_lt_of_le hmul (bc_mul_pos_of_neg_of_neg hU hV)

/-- A south-hemisphere plaquette (`halfTr < 0`) has Wilson action strictly above `1`. -/
theorem wilsonAction_south {U : SU2Q} (h : halfTr U < 0) : 1 < wilsonAction U := by
  unfold wilsonAction
  have := (Rat.add_lt_add_left (a := 0) (b := -halfTr U) (c := 1)).mpr (bc_pos_neg_of_neg h)
  rw [Rat.add_zero] at this
  rw [Rat.sub_eq_add_neg]
  exact this

/-- An equatorial plaquette (`halfTr = 0`) has Wilson action exactly `1`. -/
theorem wilsonAction_equator {U : SU2Q} (h : halfTr U = 0) : wilsonAction U = 1 := by
  unfold wilsonAction; rw [h]; bc_ring

/-- A hemisphere change between off-equator faces means one endpoint lies in the
    south hemisphere, where `wilsonAction > 1`. -/
theorem hemisphere_change_south_face {U V : SU2Q}
    (hne : Not (SameHemisphere U V)) (hU : halfTr U ≠ 0) (hV : halfTr V ≠ 0) :
    (halfTr U < 0 /\ 1 < wilsonAction U) \/ (halfTr V < 0 /\ 1 < wilsonAction V) := by
  by_cases hp : halfTr U < 0
  . exact Or.inl (And.intro hp (wilsonAction_south hp))
  . right
    have hp' : 0 < halfTr U := bc_pos_of_not_neg_of_ne hp hU
    by_cases hq : halfTr V < 0
    . exact And.intro hq (wilsonAction_south hq)
    . exfalso
      have hq' : 0 < halfTr V := bc_pos_of_not_neg_of_ne hq hV
      exact hne (Or.inl (And.intro hp' hq'))

/-- Six-face hemisphere parity `m_c = prod hemiSign(P_f)` of a 3-cube. -/
def cubeHemiCharge (c : CubeConfig) : Int :=
  hemiSign (U_bottom c) * hemiSign (U_top c) * hemiSign (U_front c) *
  hemiSign (U_back c) * hemiSign (U_left c) * hemiSign (U_right c)

/-- All six faces of the cube are strictly off the equator. -/
def CubeOffEquator (c : CubeConfig) : Prop :=
  halfTr (U_bottom c) ≠ 0 /\ halfTr (U_top c) ≠ 0 /\ halfTr (U_front c) ≠ 0 /\
  halfTr (U_back c) ≠ 0 /\ halfTr (U_left c) ≠ 0 /\ halfTr (U_right c) ≠ 0

/-- Consecutive cubes keep every face in the same open hemisphere. -/
def CubeSameHemisphere (c d : CubeConfig) : Prop :=
  SameHemisphere (U_bottom c) (U_bottom d) /\ SameHemisphere (U_top c) (U_top d) /\
  SameHemisphere (U_front c) (U_front d) /\ SameHemisphere (U_back c) (U_back d) /\
  SameHemisphere (U_left c) (U_left d) /\ SameHemisphere (U_right c) (U_right d)

/-- A finite deformation `G 0, ..., G T` along which every face stays in the same
    open hemisphere at every step. -/
def CubeDeformationSameHemisphere (G : Nat -> CubeConfig) : Nat -> Prop
  | 0 => True
  | T + 1 => CubeDeformationSameHemisphere G T /\ CubeSameHemisphere (G T) (G (T + 1))

/-- Off the equator the hemisphere parity equals the Z2 monopole charge of
    `MonopoleCell`. -/
theorem cubeHemiCharge_eq_monopoleCharge (c : CubeConfig) (h : CubeOffEquator c) :
    cubeHemiCharge c = monopoleCharge c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold cubeHemiCharge monopoleCharge
  rw [hemiSign_eq_plaqSign h1, hemiSign_eq_plaqSign h2, hemiSign_eq_plaqSign h3,
      hemiSign_eq_plaqSign h4, hemiSign_eq_plaqSign h5, hemiSign_eq_plaqSign h6]

theorem cubeHemiCharge_eq_of_sameHemisphere {c d : CubeConfig}
    (h : CubeSameHemisphere c d) : cubeHemiCharge c = cubeHemiCharge d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold cubeHemiCharge
  rw [hemiSign_eq_of_sameHemisphere h1, hemiSign_eq_of_sameHemisphere h2,
      hemiSign_eq_of_sameHemisphere h3, hemiSign_eq_of_sameHemisphere h4,
      hemiSign_eq_of_sameHemisphere h5, hemiSign_eq_of_sameHemisphere h6]

/-- **Brouwer monopole homotopy invariance**: along any finite deformation that
    keeps every face in the same open hemisphere at each step, the monopole
    parity `m_c` is strictly conserved. -/
theorem brouwer_monopole_homotopy_invariance (G : Nat -> CubeConfig) :
    forall T : Nat, CubeDeformationSameHemisphere G T ->
      cubeHemiCharge (G T) = cubeHemiCharge (G 0) := by
  intro T
  induction T with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    obtain ⟨hprev, hstep⟩ := h
    rw [← cubeHemiCharge_eq_of_sameHemisphere hstep]
    exact ih hprev

/-- The trivial vacuum cube: all 12 links equal to `1`. -/
def trivialCube : CubeConfig where
  ex00 := su2One
  ex10 := su2One
  ex01 := su2One
  ex11 := su2One
  ey00 := su2One
  ey10 := su2One
  ey01 := su2One
  ey11 := su2One
  ez00 := su2One
  ez10 := su2One
  ez01 := su2One
  ez11 := su2One

theorem trivialCube_faces :
    U_bottom trivialCube = su2One /\ U_top trivialCube = su2One /\
    U_front trivialCube = su2One /\ U_back trivialCube = su2One /\
    U_left trivialCube = su2One /\ U_right trivialCube = su2One := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
    (apply Subtype.ext; simp [U_bottom, U_top, U_front, U_back, U_left, U_right,
      trivialCube, su2Mul, su2Inv, su2One, qMul, qConj, qOne]; bc_ring)

theorem hemiSign_one : hemiSign su2One = 1 := hemiSign_pos (by rw [halfTr_one]; decide)

theorem trivialCube_hemiCharge : cubeHemiCharge trivialCube = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := trivialCube_faces
  unfold cubeHemiCharge
  rw [h1, h2, h3, h4, h5, h6, hemiSign_one]
  decide

theorem explicitMonopole_hemiCharge : cubeHemiCharge explicitMonopoleCube = -1 := by
  unfold cubeHemiCharge
  rw [hemiSign_pos (U := U_bottom explicitMonopoleCube) (by rw [explicitMonopole_trace_bottom]; exact bc_three_fifths_pos),
      hemiSign_pos (U := U_top explicitMonopoleCube) (by rw [explicitMonopole_trace_top]; exact bc_three_fifths_pos),
      hemiSign_pos (U := U_front explicitMonopoleCube) (by rw [explicitMonopole_trace_front]; exact bc_three_fifths_pos),
      hemiSign_neg (U := U_back explicitMonopoleCube) (by rw [explicitMonopole_trace_back]; exact bc_neg_seven_25_neg),
      hemiSign_pos (U := U_left explicitMonopoleCube) (by rw [explicitMonopole_trace_left]; exact bc_three_fifths_pos),
      hemiSign_pos (U := U_right explicitMonopoleCube) (by rw [explicitMonopole_trace_right]; exact bc_nine_25_pos)]
  decide

theorem explicitMonopole_offEquator : CubeOffEquator explicitMonopoleCube :=
  explicitMonopole_faces_nonzero

/-- **The `m_c = -1` monopole cannot be flattened to the trivial vacuum** without
    some face leaving its open hemisphere: any finite deformation starting at
    `explicitMonopoleCube` and keeping every face in the same open hemisphere at each
    step ends with hemisphere parity `-1`, hence never at `trivialCube`. -/
theorem monopole_not_flattenable_without_equator (G : Nat -> CubeConfig) (T : Nat)
    (hstart : G 0 = explicitMonopoleCube)
    (hdef : CubeDeformationSameHemisphere G T) :
    cubeHemiCharge (G T) = -1 /\ G T ≠ trivialCube := by
  have h := brouwer_monopole_homotopy_invariance G T hdef
  rw [hstart, explicitMonopole_hemiCharge] at h
  refine And.intro h ?_
  intro hend
  rw [hend, trivialCube_hemiCharge] at h
  exact absurd h (by decide)


theorem bc_two_ne_zero : (2 : Rat) ≠ 0 := by decide

theorem bc_two_eq : (2 : Rat) = 1 + 1 := by rw [Rat.add_def]; rfl

/-- \`(a + a) / 2 = a\`. -/
theorem bc_half_double (a : Rat) : (a + a) / 2 = a := by
  have e : a + a = a * 2 := by rw [bc_two_eq, Rat.mul_add, Rat.mul_one]
  rw [Rat.div_def, e, Rat.mul_assoc, Rat.mul_inv_cancel _ bc_two_ne_zero, Rat.mul_one]

/-! ### Part 3 -- Finite-Ensemble Haar-Average Non-Cancellation -/

/-- Ensemble expectation `<X>_w = sum_i w i * X i` over a finite ensemble. -/
def ensExpect {N : Nat} (w X : Fin N -> Rat) : Rat :=
  listSum (fun i => w i * X i) (List.finRange N)

/-- Ensemble total mass `sum_i w i`. -/
def ensMass {N : Nat} (w : Fin N -> Rat) : Rat :=
  listSum w (List.finRange N)

/-- **Symmetrized `+-s` odd-term cancellation (pointwise)**: for an odd perturbation
    `d (-s) = -d s`, the symmetrized average vanishes at every `s`. -/
theorem symmetrized_odd_cancel (d_odd : Rat -> Rat)
    (hodd : forall s : Rat, d_odd (-s) = -d_odd s) (s : Rat) :
    (d_odd s + d_odd (-s)) / 2 = 0 := by
  rw [hodd s, Rat.add_neg_cancel]
  rw [Rat.div_def, Rat.zero_mul]

/-- **Symmetrized `+-s` odd-term cancellation (every configuration and full ensemble)**:
    if for every configuration `i` the perturbation is odd in the shift `s`, then the
    symmetrized average `(D i s + D i (-s)) / 2` is identically zero on EVERY
    configuration `i`, hence also in the full ensemble expectation, for arbitrary
    weights `w`. -/
theorem ensemble_symmetrized_odd_cancel {N : Nat} (w : Fin N -> Rat)
    (D : Fin N -> Rat -> Rat) (hodd : forall i : Fin N, forall s : Rat, D i (-s) = -D i s)
    (s : Rat) :
    (forall i : Fin N, (D i s + D i (-s)) / 2 = 0) /\
    ensExpect w (fun i => (D i s + D i (-s)) / 2) = 0 := by
  have hpt : forall i : Fin N, (D i s + D i (-s)) / 2 = 0 :=
    fun i => symmetrized_odd_cancel (D i) (hodd i) s
  refine And.intro hpt ?_
  unfold ensExpect
  have hzero : listSum (fun i => w i * ((D i s + D i (-s)) / 2)) (List.finRange N) =
      listSum (fun _ : Fin N => (0 : Rat)) (List.finRange N) := by
    congr 1
    funext i
    rw [hpt i, Rat.mul_zero]
  rw [hzero]
  generalize List.finRange N = l
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSum, ih]; bc_ring

/-- Symmetrized `+-s` averaging of a decomposition `even + odd` leaves exactly the
    even part (the odd linear cross-term is killed). -/
theorem symmetrized_even_plus_odd (d_even d_odd : Rat -> Rat)
    (heven : forall s : Rat, d_even (-s) = d_even s)
    (hodd : forall s : Rat, d_odd (-s) = -d_odd s) (s : Rat) :
    ((d_even s + d_odd s) + (d_even (-s) + d_odd (-s))) / 2 = d_even s := by
  rw [heven s, hodd s]
  have e : (d_even s + d_odd s) + (d_even s + -d_odd s) = d_even s + d_even s := by
    simp only [Rat.add_assoc, Rat.add_left_comm, Rat.add_neg_cancel, Rat.add_zero]
  rw [e]
  exact bc_half_double (d_even s)

/-- **Self-contained finite-ensemble Jensen bound** (tangent inequality only):
    for nonnegative weights `w` of total mass `1` and any observable `X`,
    `E(<X>_w) <= <E(X)>_w`. -/
theorem ensemble_jensen (M : ExpModel) {N : Nat} (w X : Fin N -> Rat)
    (hw : forall i : Fin N, 0 <= w i) (hsum : ensMass w = 1) :
    M.E (ensExpect w X) <= ensExpect w (fun i => M.E (X i)) := by
  let avg := ensExpect w X
  have hpoint : forall i, i ∈ List.finRange N ->
      w i * (M.E avg * (1 + (X i - avg))) <= w i * M.E (X i) :=
    fun i _ => bc_mul_le_mul_left (hw i) (M.E_convex_tangent avg (X i))
  have hsum_le := listSum_le (List.finRange N) hpoint
  have hlin : listSum (fun i => w i * (M.E avg * (1 + (X i - avg)))) (List.finRange N) =
      M.E avg * (ensMass w + ensExpect w X - avg * ensMass w) := by
    have hrew : listSum (fun i => w i * (M.E avg * (1 + (X i - avg)))) (List.finRange N) =
        listSum (fun i => M.E avg * (w i + (w i * X i - avg * w i))) (List.finRange N) := by
      congr 1; funext i; bc_ring
    rw [hrew, listSum_mul_left, listSum_add, listSum_sub, listSum_mul_left]
    unfold ensMass ensExpect
    bc_ring
  rw [hlin, hsum] at hsum_le
  have havg : avg = ensExpect w X := rfl
  have hsimp : M.E avg * (1 + ensExpect w X - avg * 1) = M.E avg := by
    rw [havg]; bc_ring
  rw [hsimp] at hsum_le
  exact hsum_le

/-- **Ensemble Haar-shift Jensen lower bound**: if the twisted numerator is the
    untwisted ensemble reweighted by `E(-dS i)` (Haar-shift bijection, Jacobian 1),
    then `E(-<dS>_w) <= Z_- / Z_+`, where `Z_- / Z_+ = <E(-dS)>_w`. -/
theorem ensemble_haar_shift_jensen (M : ExpModel) {N : Nat} (w dS : Fin N -> Rat)
    (hw : forall i : Fin N, 0 <= w i) (hsum : ensMass w = 1) :
    M.E (-ensExpect w dS) <= ensExpect w (fun i => M.E (-dS i)) := by
  have hj := ensemble_jensen M w (fun i => -dS i) hw hsum
  have hneg : ensExpect w (fun i => -dS i) = -ensExpect w dS := by
    unfold ensExpect
    have h : listSum (fun i => w i * (-dS i)) (List.finRange N) =
        listSum (fun i => (-1) * (w i * dS i)) (List.finRange N) := by
      congr 1; funext i; bc_ring
    rw [h, listSum_mul_left]; bc_ring
  rw [hneg] at hj
  exact hj

/-- Strict monotonicity of the exponential model. -/
theorem expModel_strict_mono (M : ExpModel) {x y : Rat} (hxy : x < y) : M.E x < M.E y := by
  have ht := M.E_convex_tangent x y
  have hpos := M.E_pos x
  have hyx : 0 < y - x := (Rat.lt_iff_sub_pos x y).mp hxy
  have h2 : 0 < M.E x * (y - x) := Rat.mul_pos hpos hyx
  have h1 : M.E x < M.E x * (1 + (y - x)) := by
    have := bc_lt_add_of_pos_right (x := M.E x) h2
    have e : M.E x * (1 + (y - x)) = M.E x + M.E x * (y - x) := by bc_ring
    rw [e]
    exact this
  exact YMNative.rat_lt_of_lt_of_le h1 ht

/-- **Ensemble Jensen strict improvement over `U(1)`**: if the ensemble-averaged
    transverse-shifted action is strictly smaller than the ensemble-averaged
    unscreened `U(1)` action, then
    `E(-<dS_U1>_w) < E(-<dS_trans>_w) <= Z_-^trans / Z_+`. -/
theorem ensemble_jensen_strict_improvement (M : ExpModel) {N : Nat}
    (w dS_trans dS_U1 : Fin N -> Rat)
    (hw : forall i : Fin N, 0 <= w i) (hsum : ensMass w = 1)
    (hlt : ensExpect w dS_trans < ensExpect w dS_U1) :
    M.E (-ensExpect w dS_U1) < M.E (-ensExpect w dS_trans) /\
    M.E (-ensExpect w dS_trans) <= ensExpect w (fun i => M.E (-dS_trans i)) :=
  And.intro (expModel_strict_mono M (by
    have := Rat.neg_lt_neg hlt
    have e1 : -ensExpect w dS_U1 = -ensExpect w dS_U1 := rfl
    exact this))
    (ensemble_haar_shift_jensen M w dS_trans hw hsum)

/-- Weighted expectations are monotone under pointwise comparison with
    nonnegative weights. -/
theorem ensExpect_mono {N : Nat} (w X Y : Fin N -> Rat)
    (hw : forall i : Fin N, 0 <= w i) (hXY : forall i : Fin N, X i <= Y i) :
    ensExpect w X <= ensExpect w Y :=
  listSum_le _ (fun i _ => bc_mul_le_mul_left (hw i) (hXY i))

/-- **Pointwise-to-ensemble softening**: if EVERY configuration of a finite
    nonnegative-weight ensemble satisfies `dS_trans i <= (1 - d) * dS_U1 i`, then the
    full ensemble average keeps exactly the same discount factor
    `<dS_trans>_w <= (1 - d) * <dS_U1>_w`.  If moreover `d < 1` and
    `<dS_U1>_w > 0`, the ensemble average is strictly smaller than the `U(1)` one:
    positive-weight averaging cannot cancel a uniform softening shift. -/
theorem ensemble_uniform_su2_softening {N : Nat} (w dS_trans dS_U1 : Fin N -> Rat)
    (d : Rat) (hw : forall i : Fin N, 0 <= w i)
    (hpt : forall i : Fin N, dS_trans i <= (1 - d) * dS_U1 i) :
    ensExpect w dS_trans <= (1 - d) * ensExpect w dS_U1 /\
    (0 < d -> d < 1 -> 0 < ensExpect w dS_U1 -> ensExpect w dS_trans < ensExpect w dS_U1) := by
  have h1 : ensExpect w dS_trans <= ensExpect w (fun i => (1 - d) * dS_U1 i) :=
    ensExpect_mono w _ _ hw hpt
  have h2 : ensExpect w (fun i => (1 - d) * dS_U1 i) = (1 - d) * ensExpect w dS_U1 := by
    unfold ensExpect
    rw [← listSum_mul_left]
    congr 1; funext i
    dsimp only
    rw [← Rat.mul_assoc, Rat.mul_comm (w i) (1 - d), Rat.mul_assoc]
  rw [h2] at h1
  refine And.intro h1 (fun hd0 hd hpos => ?_)
  have h3 : 0 < d * ensExpect w dS_U1 :=
    Rat.mul_pos hd0 hpos
  have h4 : (1 - d) * ensExpect w dS_U1 = ensExpect w dS_U1 - d * ensExpect w dS_U1 := by
    bc_ring
  rw [h4] at h1
  have h5 : ensExpect w dS_U1 - d * ensExpect w dS_U1 < ensExpect w dS_U1 := by
    rw [Rat.sub_eq_add_neg]
    have hneg := bc_neg_neg_of_pos h3
    have := (Rat.add_lt_add_left (a := -(d * ensExpect w dS_U1)) (b := 0)
      (c := ensExpect w dS_U1)).mpr hneg
    rwa [Rat.add_zero] at this
  exact YMNative.rat_lt_of_le_of_lt h1 h5

/-- Full chain: a pointwise uniform discount `d < 1` with positive `U(1)` ensemble
    average gives the strict Jensen improvement of the twisted-ratio lower bound
    over the unscreened `U(1)` bound. -/
theorem ensemble_uniform_softening_jensen_improvement (M : ExpModel) {N : Nat}
    (w dS_trans dS_U1 : Fin N -> Rat) (d : Rat)
    (hw : forall i : Fin N, 0 <= w i) (hsum : ensMass w = 1)
    (hd0 : 0 < d) (hd : d < 1) (hU1 : 0 < ensExpect w dS_U1)
    (hpt : forall i : Fin N, dS_trans i <= (1 - d) * dS_U1 i) :
    M.E (-ensExpect w dS_U1) < M.E (-ensExpect w dS_trans) /\
    M.E (-ensExpect w dS_trans) <= ensExpect w (fun i => M.E (-dS_trans i)) :=
  ensemble_jensen_strict_improvement M w dS_trans dS_U1 hw hsum
    ((ensemble_uniform_su2_softening w dS_trans dS_U1 d hw hpt).2 hd0 hd hU1)

/-- Transfer data as a Type-valued witness (so the threshold `N0` is data). -/
abbrev TransferWitness (L_seq : LatticeSequence) (c1 : Rat) : Type :=
  Σ' N0 : Nat, (forall n : Nat, N0 <= n -> c1 <= L_seq.Δ_phys n)

/-! ### Part 4 -- Honest Closure Bridge -/

/-- **Brouwer bar closure frontier.**  Records, as explicit hypotheses, the data
    that the remaining non-perturbative step must supply for a lattice sequence:
    a constructive inductive bar over dyadic scale-refinement paths, an antitone
    positive depth profile `bound`, barred nodes certifying
    `val s >= bound s.length`, and a transfer saying that a value certified at a
    barred node on the refinement paths bounds the physical gap from below at all
    sufficiently fine cutoffs.
    OPEN: constructing such a bar (or the uniform transverse discount) for the
    full interacting 4D SU(2) Wilson Haar measure across `b ~ O(1)`. -/
structure BrouwerBarClosureFrontier (L_seq : LatticeSequence) where
  P : List Bool -> Prop
  val : List Bool -> Rat
  bound : Nat -> Rat
  bar : IndBar P []
  bound_pos : forall n : Nat, 0 < bound n
  bound_antitone : forall m n : Nat, m <= n -> bound n <= bound m
  node_bound : forall s : List Bool, P s -> bound s.length <= val s
  /-- Transfer: a uniform certified value on all dyadic paths bounds the physical
      gap from below at all sufficiently fine cutoffs. -/
  transfer : forall (N : Nat) (c1 : Rat), 0 < c1 ->
    (forall f : Nat -> Bool, Exists fun k : Nat => k <= N /\ c1 <= val (prefixOf f k)) ->
    TransferWitness L_seq c1

/-- The uniform depth computed from the frontier's bar. -/
def BrouwerBarClosureFrontier.depth {L_seq : LatticeSequence}
    (F : BrouwerBarClosureFrontier L_seq) : Nat :=
  barHeight F.bar

/-- Every path through the root meets a barred node within `barHeight` steps
    (data-level fan bound, with the explicit computed depth). -/
theorem indBar_hits_within_barHeight {P : List Bool -> Prop} {s : List Bool}
    (h : IndBar P s) :
    forall f : Nat -> Bool, prefixOf f s.length = s ->
      Exists fun k : Nat => s.length <= k /\ k <= s.length + barHeight h /\ P (prefixOf f k) := by
  induction h with
  | @now s hP =>
    intro f hf
    refine Exists.intro s.length ?_
    refine And.intro (Nat.le_refl _) (And.intro ?_ ?_)
    . show s.length <= s.length + 0; exact Nat.le_add_right _ _
    . rw [hf]; exact hP
  | @step s hF hT ihF ihT =>
    intro f hf
    have hchild := prefixOf_succ_of_eq f s hf
    cases hb : f s.length with
    | false =>
      rw [hb] at hchild
      have hlen : (s ++ [false]).length = s.length + 1 := by simp
      have hagree : prefixOf f (s ++ [false]).length = s ++ [false] := by
        rw [hlen]; exact hchild
      match ihF f hagree with
      | Exists.intro k hk =>
        obtain ⟨hk1, hk2, hkP⟩ := hk
        refine Exists.intro k (And.intro ?_ (And.intro ?_ hkP))
        . rw [hlen] at hk1
          exact Nat.le_trans (Nat.le_succ _) hk1
        . rw [hlen] at hk2
          have hm := Nat.le_max_left (barHeight hF) (barHeight hT)
          have h3 : k <= s.length + 1 + barHeight hF := hk2
          have h4 : s.length + 1 + barHeight hF <=
              s.length + 1 + max (barHeight hF) (barHeight hT) := Nat.add_le_add_left hm _
          have h5 := Nat.le_trans h3 h4
          rw [Nat.add_assoc, Nat.add_comm 1 (max (barHeight hF) (barHeight hT))] at h5
          exact h5
    | true =>
      rw [hb] at hchild
      have hlen : (s ++ [true]).length = s.length + 1 := by simp
      have hagree : prefixOf f (s ++ [true]).length = s ++ [true] := by
        rw [hlen]; exact hchild
      match ihT f hagree with
      | Exists.intro k hk =>
        obtain ⟨hk1, hk2, hkP⟩ := hk
        refine Exists.intro k (And.intro ?_ (And.intro ?_ hkP))
        . rw [hlen] at hk1
          exact Nat.le_trans (Nat.le_succ _) hk1
        . rw [hlen] at hk2
          have hm := Nat.le_max_right (barHeight hF) (barHeight hT)
          have h3 : k <= s.length + 1 + barHeight hT := hk2
          have h4 : s.length + 1 + barHeight hT <=
              s.length + 1 + max (barHeight hF) (barHeight hT) := Nat.add_le_add_left hm _
          have h5 := Nat.le_trans h3 h4
          rw [Nat.add_assoc, Nat.add_comm 1 (max (barHeight hF) (barHeight hT))] at h5
          exact h5

/-- Data-level fan theorem with the explicitly computed uniform depth. -/
theorem brouwer_fan_bound_barHeight {P : List Bool -> Prop} (h : IndBar P []) :
    forall f : Nat -> Bool, Exists fun k : Nat => k <= barHeight h /\ P (prefixOf f k) := by
  intro f
  match indBar_hits_within_barHeight h f rfl with
  | Exists.intro k hk =>
    obtain ⟨_, hk2, hkP⟩ := hk
    refine Exists.intro k (And.intro ?_ hkP)
    rw [List.length_nil, Nat.zero_add] at hk2
    exact hk2

/-- Data-level monotone threshold lift with the explicitly computed depth. -/
theorem brouwer_fan_lower_bound_barHeight {P : List Bool -> Prop}
    (val : List Bool -> Rat) (bound : Nat -> Rat)
    (hanti : forall m n : Nat, m <= n -> bound n <= bound m)
    (hval : forall t : List Bool, P t -> bound t.length <= val t)
    (h : IndBar P []) :
    forall f : Nat -> Bool,
      Exists fun k : Nat => k <= barHeight h /\ bound (barHeight h) <= val (prefixOf f k) := by
  intro f
  match brouwer_fan_bound_barHeight h f with
  | Exists.intro k hk =>
    obtain ⟨hk2, hkP⟩ := hk
    refine Exists.intro k (And.intro hk2 ?_)
    have hlen : (prefixOf f k).length = k := prefixOf_length f k
    have hb := hval _ hkP
    rw [hlen] at hb
    exact Rat.le_trans (hanti k (barHeight h) hk2) hb


/-- The frontier produces a Martin-Lof uniform continuum-gap witness, with the
    lower bound `c1 = bound (barHeight bar) > 0` computed from the bar. -/
def brouwer_bar_frontier_uniform_gap_witness {L_seq : LatticeSequence}
    (F : BrouwerBarClosureFrontier L_seq) : UniformGapWitness L_seq :=
  let N := F.depth
  let w := F.transfer N (F.bound N) (F.bound_pos N)
    (brouwer_fan_lower_bound_barHeight F.val F.bound F.bound_antitone F.node_bound F.bar)
  ⟨F.bound N, w.1, F.bound_pos N, w.2⟩

/-- The frontier rules out Footnote 2 continuum-limit gap collapse. -/
theorem brouwer_bar_frontier_rules_out_collapse {L_seq : LatticeSequence}
    (F : BrouwerBarClosureFrontier L_seq) : Not (TendsToZero L_seq.Δ_phys) :=
  uniformGapWitness_rules_out_collapse (brouwer_bar_frontier_uniform_gap_witness F)

end BrouwerClosure
end YMNative
