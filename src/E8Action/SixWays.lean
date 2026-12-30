import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# The six ways along the axes

A way is an axis and a sense. The six forward roots are of this form (`E8Transitions.PortRoots`). This module has only the names: the opposite way, the hop, the six reflections of the slice that exchange the ways, and the table of the pairings of the six roots.
-/

namespace E8Action.SixWays

/-- An axis and a sense. -/
abbrev Way := Fin 3 × Bool

/-- The opposite one. -/
def flip (a : Way) : Way := (a.1, !a.2)

theorem flip_flip (a : Way) : flip (flip a) = a := by simp [flip]

/-- The two axes that are not `k`. -/
def others (k j : Fin 3) : Fin 3 := if j = k then k else 3 - k - j

/-- The six reflections in the slice. `some (k, false)` exchanges the two axes that are not `k`, and `some (k, true)` does it with both signs changed. -/
def mir : Option (Fin 3 × Bool) → Way → Way
  | none, a => a
  | some (k, b), a => (others k a.1, if a.1 = k then a.2 else xor a.2 b)

theorem mir_flip (r a) : mir r (flip a) = flip (mir r a) := by revert r a; decide +kernel

/-- The table of the pairings of the six forward roots: two with itself, zero with the opposite, one with the other four. -/
def gram : Matrix Way Way ℂ := fun a b => if a = b then 2 else if a = flip b then 0 else 1

section
variable {X : Type*} [AddCommGroup X]

/-- The hop along `a`. -/
def hop (d : Fin 3 → X) (a : Way) : X := if a.2 then d a.1 else -d a.1

theorem hop_flip (d : Fin 3 → X) (a : Way) : hop d (flip a) = -hop d a := by unfold hop flip; cases a.2 <;> simp

variable (d : Fin 3 → X)

/-- Two places that are one hop apart, in order. -/
def Dart := {p : X × X // ∃ a, p.2 = p.1 + hop d a}

/-- **The same as an ordered pair of neighbours**, if the six neighbours are six places. -/
noncomputable def dart (inj : Function.Injective (hop d)) : X × Way ≃ Dart d :=
  Equiv.ofBijective (fun s => ⟨(s.1, s.1 + hop d s.2), s.2, rfl⟩) (by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      obtain ⟨p, q⟩ := Prod.mk.inj (congrArg Subtype.val h)
      simp only at p q
      subst p
      rw [inj (add_left_cancel q)]
    · rintro ⟨⟨x, y⟩, a, h⟩
      exact ⟨(x, a), Subtype.ext (Prod.ext rfl h.symm)⟩)
end

end E8Action.SixWays
