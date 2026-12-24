import E8Transitions.Gap
import E8Constants.DepthEvents
import PersistenceMechanics.TickRegistration

/-!
# What one fill costs in Toll: an atomic local swap, not a handoff chain

`Gap.fill r` is `Equiv.swap (none, false) (some r, true)` on one site's local
state `Option A × Bool`. This module records exactly what follows from that
definition for Toll, and what does not.

* `fill_start_unique`: on a fixed site there is exactly one directed start
  state for a fill, `(none, false)`; it lands on `(some r, true)`.
* `fill_involutive`, `fill_iterate_even`, `fill_iterate_odd`: the fill is an
  involution. A complete fill-and-return cycle has two applications, and every
  odd iterate is the same single swap. There is no intermediate site state and
  no sequence of distinct layers inside one fill.
* `fill_one_event`: under `PersistenceMechanics.TickRegistration`, one fill step
  registers one local transition event. It is not a chain of independent
  handoffs with a length `n`: `DepthEvents.crossProb p n = p ^ n` concerns `n`
  crossings of distinct layers, while `Gap.fill` has only the two-state local
  orbit and no layer or clock coordinate.
* `fill_cycle_two`: the fill's own reversible cycle has period two, not the
  clock period `43` (`DepthEvents.closed_loop_handoffs`). No weight or admittance
  parameter is attached to `Gap.fill`; identifying it with one `DepthEvents`
  handoff is an extra premise.

The remaining physical identifications — what counts as a full working site,
whether a local fill is one handoff event in the gravitational price law, and
which lattice ray a zipper may choose — are premises, not consequences of
`Gap.fill`. They are recorded in `SCOPE.md` and `E8Transitions/TODO.md`.
-/

namespace E8Transitions.GapToll
open E8Transitions.Gap
open PersistenceMechanics.TickRegistration

variable {A : Type*}

lemma gap_ne_node (r : A) : ((none, false) : Option A × Bool) ≠ (some r, true) := by
  simp

lemma fill_involutive [DecidableEq A] (r : A) : Function.Involutive (fill r) := by
  intro x
  unfold fill
  by_cases h1 : x = (none, false)
  · subst x
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h2 : x = (some r, true)
    · subst x
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    · have hfix : Equiv.swap ((none, false) : Option A × Bool) (some r, true) x = x :=
        Equiv.swap_apply_of_ne_of_ne h1 h2
      rw [hfix, hfix]

lemma fill_preimage_node [DecidableEq A] (r : A) (x : Option A × Bool) :
    fill r x = (some r, true) ↔ x = (none, false) := by
  constructor
  · intro h
    calc x = fill r (fill r x) := (fill_involutive r x).symm
      _ = fill r (some r, true) := by rw [h]
      _ = (none, false) := fill_undone r
  · rintro rfl
    exact fill_gap r

/-- On a fixed site there is exactly one directed start state for a fill. -/
theorem fill_start_unique [DecidableEq A] (r : A) :
    ∃! x : Option A × Bool, fill r x = (some r, true) :=
  ⟨(none, false), fill_gap r, fun x hx => (fill_preimage_node r x).mp hx⟩

lemma fill_apply_eq_self [DecidableEq A] (r : A) (x : Option A × Bool) :
    fill r x = x ↔ x ≠ (none, false) ∧ x ≠ (some r, true) := by
  constructor
  · intro h
    constructor
    · intro hx
      subst x
      have hg := fill_gap r
      rw [hg] at h
      exact gap_ne_node r h.symm
    · intro hx
      subst x
      have hu := fill_undone r
      rw [hu] at h
      exact gap_ne_node r h
  · rintro ⟨h1, h2⟩
    unfold fill
    exact Equiv.swap_apply_of_ne_of_ne h1 h2

lemma fill_iterate_even [DecidableEq A] (r : A) (k : ℕ) (x : Option A × Bool) :
    (fill r)^[2 * k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    rw [Function.iterate_add_apply]
    have h2 : (fill r)^[2] x = x := by
      simpa using fill_involutive r x
    rw [h2, ih]

lemma fill_iterate_odd [DecidableEq A] (r : A) (k : ℕ) (x : Option A × Bool) :
    (fill r)^[2 * k + 1] x = fill r x := by
  rw [show 2 * k + 1 = 2 * k + 1 by rfl]
  rw [Function.iterate_add_apply, fill_iterate_even]
  rfl

/-- The fill has a two-step reversible cycle and is not the identity. -/
theorem fill_cycle_two [DecidableEq A] (r : A) :
    (∀ x, (fill r)^[2] x = x) ∧ ∃ x, fill r x ≠ x := by
  constructor
  · intro x
    simpa using fill_iterate_even r 1 x
  · refine ⟨(none, false), ?_⟩
    rw [fill_gap]
    exact (gap_ne_node r).symm

/-- A single fill step registers exactly one local transition event in Toll's
counting, not `n` independent handoffs. -/
theorem fill_one_event [DecidableEq A] (r : A) (tag : Unit) :
    registered ((none, false) : Option A × Bool)
      [(tag, ((some r, true) : Option A × Bool))] =
      {(tag, ((some r, true) : Option A × Bool))} := by
  apply one_outcome_one_event
  · exact gap_ne_node r |>.symm
  · simp
  · intro s hs
    simp only [List.mem_singleton] at hs
    exact hs

/-- The same restriction for a nonempty word of repeated identical fill steps:
Protocol merges equivalent attempts, so repeating the local swap does not create
a chain of separate registered events. -/
theorem fill_repeated_one_event [DecidableEq A] (r : A) (tag : Unit)
    (n : ℕ) (hn : 0 < n) :
    registered ((none, false) : Option A × Bool)
      (List.replicate n (tag, ((some r, true) : Option A × Bool))) =
      {(tag, ((some r, true) : Option A × Bool))} := by
  apply one_outcome_one_event
  · exact gap_ne_node r |>.symm
  · intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  · intro s hs
    rw [List.mem_replicate] at hs
    exact hs.2

/-- The Toll count of one fill word is one registered event. -/
theorem fill_event_count_one [DecidableEq A] (r : A) (tag : Unit) :
    (registered ((none, false) : Option A × Bool)
      [(tag, ((some r, true) : Option A × Bool))]).card = 1 := by
  rw [fill_one_event]
  simp

end E8Transitions.GapToll
