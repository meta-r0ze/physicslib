import PersistenceMechanics.Execution.LocalSchedule
import Mathlib.Data.ZMod.Basic

/-!
# A completed round is one update of the system above

A schedule does one instruction in each slot of a round of `n` slots. The state is the slot and the payload.
* `round_word`: a whole round brings the slot back and does the ordered word on the payload once. `rounds`: so `k` rounds are `k` updates of the payload. The clock below goes `k n` slots, and the
  system above goes `k` updates.
* `payload_alone_iff`: from slot to slot the payload alone is a system only if all instructions are the same. Else it needs the slot. So the system above has an update for a round and none for a slot.

No substrate is assumed, and no length of time is given to a slot or to a round.
-/

namespace PersistenceMechanics.Execution.CompletedWord

variable {X : Type*} {n : ℕ}

/-- One slot. -/
def slot (act : ZMod n → X → X) (s : ZMod n × X) : ZMod n × X := (s.1 + 1, act s.1 s.2)

/-- The first `k` instructions in order. -/
def word (act : ZMod n → X → X) : ℕ → X → X
  | 0, x => x
  | k + 1, x => act k (word act k x)

theorem slots (act : ZMod n → X → X) (x : X) (k : ℕ) : (slot act)^[k] (0, x) = ((k : ZMod n), word act k x) := by
  induction k with
  | zero => simp [word]
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [slot, word]

/-- **A round is the word, once.** -/
theorem round_word (act : ZMod n → X → X) (x : X) : (slot act)^[n] (0, x) = (0, word act n x) := by
  rw [slots, ZMod.natCast_self]

/-- **`k` rounds are `k` updates.** -/
theorem rounds (act : ZMod n → X → X) (x : X) (k : ℕ) : (slot act)^[n * k] (0, x) = (0, (word act n)^[k] x) := by
  rw [Function.iterate_mul]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, round_word, Function.iterate_succ_apply']

/-- **From slot to slot the payload alone is no system**, but if all instructions are the same. -/
theorem payload_alone_iff (act : ZMod n → X → X) :
    (∃ f : X → X, ∀ s : ZMod n × X, (slot act s).2 = f s.2) ↔ ∀ i j x, act i x = act j x := by
  constructor
  · rintro ⟨f, h⟩ i j x
    exact (h (i, x)).trans (h (j, x)).symm
  · intro h
    exact ⟨act 0, fun s => h s.1 0 s.2⟩

end PersistenceMechanics.Execution.CompletedWord
