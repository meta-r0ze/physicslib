import Mathlib.Tactic

/-!
# Registration: what one tick counts

Toll counts transitions (`EventCount`); Protocol identifies equivalent attempts (PM-1; merging never
increases a count, `ReturnCoordination`). This module states which steps inside one tick are
registered, for any update with typed steps. Substrate independent.

A tick runs a word of steps. Each step has a type (which carrier or channel moved, and which way)
and a landing state. Two steps are **equivalent attempts** when they have the same type and the
same landing state; Protocol merges them into one event. A step that lands back on the refresh
state is the refresh itself, which the record already pays (`ReturnCoordination`).

* `registered`: the tick's events, the distinct (type, landing) pairs other than the refresh.
* `registered_le_steps`: never more events than steps; `steps_merge`: repeating an equivalent
  attempt adds no event.
* `return_free`: a tick whose steps all land on the refresh registers nothing.
* `one_outcome_one_event`: a tick whose steps all have one type and one landing registers one event,
  however many internal factors the word has. So internal factors of a tick are not separate
  transitions (the scope `SectorToll.RegisteredTransition` leaves open), and a transition of a
  different type (for example a conjugate change, `RouteCount`) is a separate event.
* `channel_events`: for a decay, the registered events of a tick are its final cohorts, one per
  distinct final (`DecayChannel`: one channel per final cohort), so a channel's event family is
  its cohort and the per-tick cost is the sum of the cohorts' probabilities (`EventCount`).
-/

namespace PersistenceMechanics.TickRegistration

variable {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]

/-- A step: its type and the state it lands on. -/
abbrev Step (τ σ : Type*) := τ × σ

/-- **The registered events of a tick**: distinct (type, landing) pairs not landing on the refresh. -/
def registered (refresh : σ) (word : List (Step τ σ)) : Finset (Step τ σ) :=
  word.toFinset.filter fun s => s.2 ≠ refresh

theorem registered_le_steps (refresh : σ) (word : List (Step τ σ)) :
    (registered refresh word).card ≤ word.length :=
  (Finset.card_filter_le _ _).trans (List.toFinset_card_le word)

/-- **An equivalent attempt adds no event.** -/
theorem steps_merge (refresh : σ) (word : List (Step τ σ)) (s : Step τ σ) (hs : s ∈ word) :
    registered refresh (s :: word) = registered refresh word := by
  unfold registered
  rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.2 hs)]

/-- **A tick that only returns registers nothing.** -/
theorem return_free (refresh : σ) (word : List (Step τ σ)) (h : ∀ s ∈ word, s.2 = refresh) :
    registered refresh word = ∅ := by
  unfold registered
  apply Finset.filter_eq_empty_iff.2
  intro s hs
  simpa using h s (List.mem_toFinset.1 hs)

/-- **One type and one landing: one event**, for any number of internal factors. -/
theorem one_outcome_one_event (refresh : σ) (t : τ) (x : σ) (hx : x ≠ refresh)
    (word : List (Step τ σ)) (hne : word ≠ []) (h : ∀ s ∈ word, s = (t, x)) :
    registered refresh word = {(t, x)} := by
  unfold registered
  ext s
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, -⟩; exact h s hs
  · rintro rfl
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil word hne
    exact ⟨by rw [← h y hy]; exact hy, hx⟩

/-- **A decay tick's events are its distinct finals.** With one step type (the decay transition),
the registered events are the finals reached other than staying, one per final cohort. -/
theorem channel_events (stay : σ) (t : τ) (finals : List σ) :
    registered stay (finals.map fun f => (t, f)) =
      ((finals.toFinset.filter fun f => f ≠ stay).image fun f => (t, f)) := by
  unfold registered
  ext s
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hs⟩; exact ⟨f, ⟨hf, hs⟩, rfl⟩
  · rintro ⟨f, ⟨hf, hs⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, hs⟩

end PersistenceMechanics.TickRegistration
