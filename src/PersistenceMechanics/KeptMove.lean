import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# A step that is done only if it keeps what is kept

Take a step that is undone by itself, and a reading that has to stay. The step may break it. **Do the step if the reading stays, and nothing if not** (`kept`).
* `kept_reading`, `kept_back`: this keeps the reading and loses nothing.
* `kept_only`: it is the only rule that does the step or nothing, and does it wherever the reading allows.
* `conditional_iff`: it has a real condition exactly if the reading allows the step at some states and not at others.

So Conservation can make a condition out of a step that has none. **It does not say that the step is tried**, and to do nothing is one way to refuse. If a tick must do something, the refused states need another step.

No substrate is assumed here.
-/

namespace PersistenceMechanics.KeptMove

variable {S R : Type*} [DecidableEq R]

/-- Do the step if the reading stays the same, and nothing if not. -/
def kept (f : S → S) (F : S → R) (s : S) : S := if F (f s) = F s then f s else s

/-- It keeps the reading. -/
theorem kept_reading (f : S → S) (F : S → R) (s : S) : F (kept f F s) = F s := by unfold kept; split_ifs with h; exacts [h, rfl]

/-- **It loses nothing**, if the step is undone by itself. -/
theorem kept_back {f : S → S} (F : S → R) (h : ∀ s, f (f s) = s) (s : S) : kept f F (kept f F s) = s := by
  by_cases k : F (f s) = F s
  · have e : kept f F s = f s := ite_eq_left k
    rw [e, kept, h, ite_eq_left k.symm]
  · have e : kept f F s = s := ite_eq_right k
    rw [e, e]

/-- **It is the only rule** that does the step or nothing, keeps the reading, and does the step wherever the reading allows it. -/
theorem kept_only {f : S → S} {F : S → R} (g : S → S) (two : ∀ s, g s = s ∨ g s = f s) (keeps : ∀ s, F (g s) = F s) (does : ∀ s, F (f s) = F s → g s = f s) : g = kept f F := by
  funext s
  unfold kept
  split_ifs with h
  · exact does s h
  · rcases two s with e | e
    · exact e
    · exact absurd (e ▸ keeps s) h

/-- **The condition is a real one** exactly if the step is allowed at some states and forbidden at others. -/
theorem conditional_iff (f : S → S) (F : S → R) (moves : ∀ s, f s ≠ s) : (kept f F ≠ f ∧ kept f F ≠ id) ↔ (∃ s, F (f s) ≠ F s) ∧ ∃ s, F (f s) = F s := by
  constructor
  · rintro ⟨a, b⟩
    refine ⟨by_contra fun h => a ?_, by_contra fun h => b ?_⟩
    · push Not at h; funext s; exact ite_eq_left (h s)
    · push Not at h; funext s; exact ite_eq_right (h s)
  · rintro ⟨⟨s, hs⟩, t, ht⟩
    refine ⟨fun e => moves s ?_, fun e => moves t ?_⟩
    · have := congrFun e s; rw [kept, ite_eq_right hs] at this; exact this.symm
    · have := congrFun e t; rw [kept, ite_eq_left ht] at this; exact this

end PersistenceMechanics.KeptMove
