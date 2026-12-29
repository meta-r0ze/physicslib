import AtomSubstrate.Nucleus
import PersistenceMechanics.Selection

/-! # Selection under a supplied nuclide cost -/
namespace PMAtoms
open AtomSubstrate

/-- A supplied cost/binding ledger. `Persists` is local minimality under decay. -/
def Persists (cost : Nuclide → ℝ) (n : Nuclide) : Prop :=
  ∀ ns ls, Decay n ns ls → ∀ d ∈ ns, cost n ≤ cost d

theorem persists_of_no_lower {cost : Nuclide → ℝ} {n : Nuclide}
    (h : ∀ ns ls, Decay n ns ls → ∀ d ∈ ns, cost n ≤ cost d) : Persists cost n := h

theorem not_persists_of_lower {cost : Nuclide → ℝ} {n d : Nuclide}
    {ns : List Nuclide} {ls : List Lepton}
    (hdec : Decay n ns ls) (hd : d ∈ ns) (hcost : cost d < cost n) :
    ¬ Persists cost n := by
  intro hp
  exact (not_lt_of_ge (hp ns ls hdec d hd)) hcost

/-- **PM selection rule for nuclei.** If a daughter has strictly lower cost, the
parent's survivor share tends to zero. This is `PersistenceMechanics.Selection.selection`
with constant rate `cost`. -/
theorem lower_cost_species_vanishes {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) {β : ℝ} (hβ : 0 < β)
    (cost : ι → ℝ) {parent daughter : ι} (h : cost daughter < cost parent) :
    Filter.Tendsto
      (fun T => PersistenceMechanics.Selection.survivor p β (fun k => cost k * T) parent)
      Filter.atTop (nhds 0) := by
  refine PersistenceMechanics.Selection.selection hp hβ (fun k T => cost k * T) cost ?_ h
  intro k
  simp

end PMAtoms
