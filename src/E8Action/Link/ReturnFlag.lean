import E8Action.Link.LinkWorld
import PersistenceMechanics.TickRegistration

/-!
# Does the return of a link clear the reading of a triangle?

A hop writes one unit on a link, and the hop back takes it off. A triangle is read by its flux.

* `undo`: there and back gives the same state.
* `same`: **so the return does not clear a flag.** Who reads after it finds what was there before.
* `loop`: the flux of a triangle does not see a change of the frames at its corners.
* `clear`: what makes a new event is a new word, with its own flags. That is a step of the clock and not a write on a link.

So the count of readings goes with the steps of the clock (`E8Action.CoupledStep`), and not with the number on a link.
-/

namespace E8Action.ReturnFlag
open LinkWorld FieldMoves PersistenceMechanics.TickRegistration
variable {V E : Type} (src tgt : E → V)

/-- The exact inverse restores every charge and link number. -/
theorem undo (e : E) (s : World V E) :
    hop src tgt (e,false) (hop src tgt (e,true) s) = s := by
  classical
  simp [hop, FieldMoves.head, FieldMoves.tail, FieldMoves.sign, Finsupp.single_neg]

/-- A round reads the same link configuration after the excursion.
A flag set before the writes need not become zero. -/
theorem same (read : World V E → Bool) (e : E) (s : World V E) (set : read s = true) :
    read (hop src tgt (e,false) (hop src tgt (e,true) s)) = true := by
  rw [undo, set]

/-- The boundary between two words matters even for a return to the
refresh landing inside a word. -/
theorem clear :
    (registered false [((),true),((),false),((),true)]).card = 1 ∧
    (registered false [((),true),((),false)]).card +
      (registered false [((),true)]).card = 2 := by decide +kernel

/-- A unit phase on each edge gives a loop flag independent of the
integer write. The reverse path uses conjugate edges. -/
theorem loop (a b c u v w : ℂ) (hu : u * star u = 1)
    (hv : v * star v = 1) (hw : w * star w = 1) :
    (u*a*star v)*(v*b*star w)*(w*c*star u) = a*b*c := by
  calc
    _ = a*b*c*(u*star u)*(v*star v)*(w*star w) := by ring
    _ = _ := by rw [hu,hv,hw]; ring

end E8Action.ReturnFlag
