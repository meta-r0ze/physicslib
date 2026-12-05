import Mathlib.Tactic

/-!
# Coordinating carried returns at the refresh

Carried branches return the configuration at known ticks. Uncoordinated, each
return is its own counted event (Toll counts transitions that return the
configuration). Protocol identifies equivalent attempts
(PM-1 Protocol; merging never increases a count): returns at the same tick are one event,
and a return at the refresh tick `T` is the refresh event itself, which the record already
pays. What remains is one event per distinct return tick other than `T` (`newEvents`).

* `no_new_events_iff`: no event remains exactly when every return lands on the refresh.
* `saving_all_at_refresh`: then Protocol saves one event per branch, the full count.
* `fewest_events`: such a state has the fewest remaining events, so Economy keeps it
  when it is available.

Generic accounting: which branches exist and when they return are inputs.
-/
namespace PersistenceMechanics.ReturnCoordination
open Finset

variable (l : List ℕ) (T : ℕ)

/-- Return events left after coordination: distinct return ticks other than the refresh. -/
def newEvents : Finset ℕ := l.toFinset.erase T

/-- Events saved against one event per returning branch. -/
def saving : ℕ := l.length - (newEvents l T).card

theorem saving_le : saving l T ≤ l.length := Nat.sub_le _ _

/-- **No event remains exactly when every return lands on the refresh.** -/
theorem no_new_events_iff : newEvents l T = ∅ ↔ ∀ x ∈ l, x = T := by
  constructor
  · intro h x hx
    by_contra hne
    have hm : x ∈ newEvents l T := mem_erase.2 ⟨hne, List.mem_toFinset.2 hx⟩
    rw [h] at hm
    exact notMem_empty _ hm
  · intro h
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxT, hx'⟩ := mem_erase.1 hx
    exact hxT (h x (List.mem_toFinset.1 hx'))

/-- **All returns at the refresh: Protocol saves every branch's return.** -/
theorem saving_all_at_refresh (h : ∀ x ∈ l, x = T) : saving l T = l.length := by
  rw [saving, (no_new_events_iff l T).2 h, card_empty, Nat.sub_zero]

/-- **Economy keeps the all-at-refresh state.** It leaves no more events than any other. -/
theorem fewest_events (h : ∀ x ∈ l, x = T) (l' : List ℕ) :
    (newEvents l T).card ≤ (newEvents l' T).card := by
  rw [(no_new_events_iff l T).2 h, card_empty]
  exact Nat.zero_le _

end PersistenceMechanics.ReturnCoordination
