import PersistenceMechanics.Distinguishability
import PersistenceMechanics.Requirements

/-!
# What Causality asks, and of what

The paper says that a system that persists "evolves through an ordered sequence of states", and that without it the system cannot be told from something static. The library has this in three forms.

| Form | Where | Says |
| --- | --- | --- |
| A history | `Requirements.PMRequirements.causality` | Each state has a state before it |
| Each tick changes the state | `Distinguishability.Apart`, `.causality` | The next state is another one |
| Not static | the sentence of the paper, `NotStatic` here | The state changes at some tick |

* `history_allows_static`: the first form alone allows an update that does nothing. So it does not exclude a static system.
* `once_is_always`: **if no two states merge, a closed system that changes at one tick changes at each tick.** So for a closed system the last two forms are one, by Conservation. The strong form adds nothing there.
* `part_can_wait`: **this is not true of a part.** The whole can change at each tick while a reading of it never does. To ask that a chosen part changes is a further premise.
* `outside_program`: it is not true of a rule that comes from outside and differs from tick to tick.
* A record that does not change (`StationaryNecessity`, the vacuum cell) is such a part. It is no closed world by itself in the sense of the paper.

No substrate is assumed.
-/

namespace PersistenceMechanics.CausalityReadings
open Function

variable {S : Type*} (step : S → S) (a : S)

/-- The state changes at some tick. -/
def NotStatic : Prop := ∃ n, step^[n + 1] a ≠ step^[n] a

/-- The state changes at each tick. -/
def Moves : Prop := ∀ n, step^[n + 1] a ≠ step^[n] a

theorem history_allows_static : ∃ r : Requirements.PMRequirements (Fin 2), ∀ s, ¬ NotStatic r.step s :=
  ⟨⟨id, fun _ => 0, fun _ => Set.toFinite _, injective_id, surjective_id⟩, fun s ⟨n, h⟩ => h (by simp)⟩

variable {step} in
/-- **Once is always**, if the update never merges two states. -/
theorem once_is_always (h : Injective step) : NotStatic step a ↔ Moves step a := by
  refine ⟨fun ⟨n, c⟩ m e => c ?_, fun h => ⟨0, h 0⟩⟩
  have f : step a = a := h.iterate m e
  change step^[n] (step a) = _
  rw [f]

/-- The strong form is the one of `Distinguishability`. -/
theorem moves_iff (inside : S → Prop) (b : S) : Moves step a ↔ Completeness.Always (Distinguishability.twin step a b) (Distinguishability.Apart inside step .causality) := by
  constructor
  · intro h x hx
    obtain ⟨t, rfl⟩ := (Distinguishability.reached_iff _ _ _ _).1 hx
    change step (step^[t] a) ≠ step^[t] a
    exact fun e => h t ((iterate_succ_apply' step t a).trans e)
  · intro h n
    have := h _ ((Distinguishability.reached_iff step a b _).2 ⟨n, rfl⟩)
    exact fun e => this ((iterate_succ_apply' step n a).symm.trans e)

/-- **A part can wait** while the whole changes at each tick. -/
theorem part_can_wait : ∃ r : Requirements.PMRequirements (Bool × Bool), (∀ s, Moves r.step s) ∧ ∀ s n, (r.step^[n] s).1 = s.1 := by
  have k : ∀ (s : Bool × Bool) n, ((fun s : Bool × Bool => (s.1, !s.2))^[n] s).1 = s.1 := by
    intro s n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih
  refine ⟨⟨fun s => (s.1, !s.2), fun _ => 0, fun _ => Set.toFinite _, by decide, by decide⟩, fun s n => ?_, k⟩
  rw [iterate_succ_apply']
  intro e
  have := congrArg Prod.snd e
  simp at this

/-- **With a rule from outside** the state can change at one tick and rest at the next, though no tick merges states. -/
theorem outside_program : ∃ (rule : ℕ → Bool → Bool) (x : ℕ → Bool), (∀ n, Bijective (rule n)) ∧ (∀ n, x (n + 1) = rule n (x n)) ∧ x 1 ≠ x 0 ∧ x 2 = x 1 :=
  ⟨fun n => if n = 0 then not else id, fun n => decide (n ≠ 0), fun n => by
    change Bijective (if n = 0 then not else id)
    by_cases h : n = 0
    · rw [ite_eq_left h]; exact ⟨by decide, by decide⟩
    · rw [ite_eq_right h]; exact bijective_id, fun n => by by_cases h : n = 0 <;> simp [h], by decide, by decide⟩

end PersistenceMechanics.CausalityReadings
