import PMAtoms.NuclearGraph
import Mathlib.Tactic

/-!
# Binding identities for the typed nuclear graph

A common set of pair weights fixes the four-body prediction and mirror
difference for arbitrary three-body inputs. An excess rules out the same
pair weights but does not identify its cause.
-/

namespace PMAtoms

theorem pairwise_binding (wpp wpn wnn h t : ℝ)
    (ht : 2 * wpn + wnn = t) (hh : wpp + 2 * wpn = h) :
    wpp + 4 * wpn + wnn = t + h ∧ wnn - wpp = t - h := by
  constructor <;> linarith

end PMAtoms
