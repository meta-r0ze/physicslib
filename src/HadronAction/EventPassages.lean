import HadronSubstrate.Occupancy
import ParticleTransfer.ConductionRule
import ParticleSubstrate.HandoffAdmittance

/-!
# An event on a coloured constituent moves two records

ParticleTransfer reads a path conductance `G` as a quark amplitude and a lepton probability
(`ParticleTransfer.ConductionRule.readout`), and its candidate reason is the passage count
(`ConductionRule.passages`, `readout_sq_passages`): an event moves `n` records across the interface,
each with probability `G`, so the event has probability `G ^ n`. This module derives `n` from the
composite, the level where owners exist.

* `coloured_not_alone`: a coloured carrier (`Occupancy.IsColoured`) is not a colour-neutral record
  by itself. `colourless_alone`: a colourless object is.
* `owner_is_other`: a colour-neutral composite of coloured carriers that contains `o` is not `[o]`
  (it has at least two carriers, `Occupancy.two_le_length_of_colourNeutral`). So a coloured
  carrier's persisting record has a separate owner, the composite (FC `CoveringAtRest`: the owner
  saves the closing path).
* `eventPassages`: the records an event on `o` moves, its own plus a separate owner when `o` is not
  its own colour-neutral record. `eventPassages_eq_passages`: this is `ConductionRule.passages` with
  "own record" in the place of "on the lepton axis". `quark_two`, `antiquark_two`, `lepton_one`.

* `event_probability`: the owner crosses at the runner's weight. The node prices a crossing by no
  internal label (Closure, `ParticleSubstrate.HandoffAdmittance.closure_one_price`), so every record the
  event moves crosses with one weight `G`; the crossings are independent (as in
  `HandoffAdmittance.direct_crossing_prob`), so the event has probability `G ^ n`.
  `coloured_event_probability`: `G²` for a coloured constituent, `colourless_event_probability`: `G`.

Premises (cited): Closure's one price, and independent crossings (the survival law's form). Check
left: t is not read by colour (FC `TopReading.top_unread`), so a top event has no owner and reads
`n = 1` (ParticleTransfer TODO).
-/

open HadronSubstrate
namespace HadronAction.EventPassages
open ParticleAction.Catalogue

/-- **A coloured carrier is not a colour-neutral record by itself.** -/
theorem coloured_not_alone {o : Object} (ho : Occupancy.IsColoured o) :
    ¬ Composite.ColourNeutral [o] := by
  obtain ⟨k, k', h⟩ := ho
  intro hn
  exact h (by simpa [Composite.colourCount] using hn k k')

/-- **A colourless object is its own colour-neutral record.** -/
theorem colourless_alone {o : Object} (ho : ¬ Occupancy.IsColoured o) :
    Composite.ColourNeutral [o] := by
  intro k k'
  by_contra h
  exact ho ⟨k, k', by simpa [Composite.colourCount] using h⟩

/-- **The owner of a coloured constituent is another record.** -/
theorem owner_is_other {x : Composite} {o : Object} (hx : Composite.ColourNeutral x)
    (hq : ∀ o' ∈ x, Occupancy.IsColoured o') (ho : o ∈ x) : x ≠ [o] := by
  intro h
  have hne : x ≠ [] := by rintro rfl; simp at ho
  have h2 := Occupancy.two_le_length_of_colourNeutral hx hq hne
  rw [h] at h2
  simp at h2

/-- A separate owner exists when `o` is not its own colour-neutral record. -/
def ownerPassage (o : Object) : ℕ := if Composite.ColourNeutral [o] then 0 else 1

/-- **The records an event on `o` moves**: its own, plus its owner's when that is separate. -/
def eventPassages (o : Object) : ℕ := 1 + ownerPassage o

/-- **The passage count of `ConductionRule` is the owner count.** -/
theorem eventPassages_eq_passages (o : Object) :
    eventPassages o = ParticleTransfer.ConductionRule.passages (decide (Composite.ColourNeutral [o])) := by
  unfold eventPassages ownerPassage ParticleTransfer.ConductionRule.passages
  by_cases h : Composite.ColourNeutral [o] <;> simp [h]

/-- **A coloured carrier's event moves two records.** -/
theorem coloured_two {o : Object} (ho : Occupancy.IsColoured o) : eventPassages o = 2 := by
  simp [eventPassages, ownerPassage, coloured_not_alone ho]

/-- **A colourless object's event moves one.** -/
theorem colourless_one {o : Object} (ho : ¬ Occupancy.IsColoured o) : eventPassages o = 1 := by
  simp [eventPassages, ownerPassage, colourless_alone ho]

theorem quark_two (c : Fin 3) : eventPassages (Composite.u c) = 2 ∧
    eventPassages (Composite.d c) = 2 ∧ eventPassages (Composite.sbar c) = 2 := by
  fin_cases c <;> decide +kernel

/-- Every lepton channel object, of any generation and sign, moves one record. -/
theorem lepton_one (anti : Bool) (g : E8Substrate.Generation) (s : Fin 2) :
    eventPassages (.inl (anti, g, .inr (.inr (.inl s)))) = 1 ∧
      eventPassages (.inl (anti, g, .inr (.inr (.inr s)))) = 1 := by
  constructor <;>
    simp [eventPassages, ownerPassage, Composite.ColourNeutral, Composite.colourCount,
      Composite.colourOn]

/-- **Every record an event moves crosses at one weight (Closure), independently.** -/
theorem event_probability {L : Type*} [DecidableEq L] (weight : L → ℝ)
    (hsym : ∀ σ : Equiv.Perm L, ∀ a, weight (σ a) = weight a) (runner : L) (crossers : List L) :
    (crossers.map weight).prod = weight runner ^ crossers.length := by
  induction crossers with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [ParticleSubstrate.HandoffAdmittance.closure_one_price weight hsym x runner, ih]
    ring

/-- **A coloured constituent's event has probability `G²`.** -/
theorem coloured_event_probability {L : Type*} [DecidableEq L] (weight : L → ℝ)
    (hsym : ∀ σ : Equiv.Perm L, ∀ a, weight (σ a) = weight a) (runner : L) (crossers : List L)
    {o : Object} (ho : Occupancy.IsColoured o) (hn : crossers.length = eventPassages o) :
    (crossers.map weight).prod = weight runner ^ 2 := by
  rw [event_probability weight hsym runner crossers, hn, coloured_two ho]

/-- **A colourless object's event has probability `G`.** -/
theorem colourless_event_probability {L : Type*} [DecidableEq L] (weight : L → ℝ)
    (hsym : ∀ σ : Equiv.Perm L, ∀ a, weight (σ a) = weight a) (runner : L) (crossers : List L)
    {o : Object} (ho : ¬ Occupancy.IsColoured o) (hn : crossers.length = eventPassages o) :
    (crossers.map weight).prod = weight runner := by
  rw [event_probability weight hsym runner crossers, hn, colourless_one ho, pow_one]

end HadronAction.EventPassages
