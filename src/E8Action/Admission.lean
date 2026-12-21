import E8Action.SplitUpdate
import E8Action.ClockLedger

/-!
# Admission of the coherent substrate dynamics

Which local amplitude factors does the substrate implement?

**Rule (Persistence Mechanics).** A factor is admitted when it conserves the total amplitude
(unitary, so population is conserved), is local (its matrix is supported on the neighbour relation,
so one tick reads a bounded stencil), and is priced (its flags cost `toll·m` each,
`ClockLedger.tick_cost`). Nothing in the survival law excludes a conserving, local, priced factor,
so admission is by default, as for the glue classes (`ClassAdmission`); a factor is excluded only
with a persistence reason.

* `Admitted`: unitary and supported on a given neighbour relation.

The root walk's factors meet the rule: each root factor is a completed rotation
(`ConfinedCarrier.axisStep_unitary`) and the whole word is unitary
(`AlignedRootWalk.walk_unitary`); each moves amplitude by one root. The cost side needs no further
statement: every factor has a flag cost (`repairCost` is defined for every matrix).
-/

noncomputable section
namespace E8Action.Admission
open Matrix ConcreteFermion

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The admission rule's conditions:** unitary and local on the relation `R`. -/
structure Admitted (R : X → X → Prop) (A : Matrix (X × Sites) (X × Sites) ℂ) : Prop where
  isUnitary : A ∈ unitary (Matrix (X × Sites) (X × Sites) ℂ)
  isLocal : SplitUpdate.Supported R A

/-- The identity matrix is admitted for the diagonal relation. This shows only that `Admitted` is
consistent; the updates the library uses are admitted by their own theorems. -/
theorem admitted_identity :
    Admitted (fun x y : X => x = y) (1 : Matrix (X × Sites) (X × Sites) ℂ) := by
  refine ⟨(unitary _).one_mem, ?_⟩
  intro x y a b hn
  have hne : (x, a) ≠ (y, b) := by
    intro h
    exact hn (congrArg Prod.fst h)
  simp [hne]

end E8Action.Admission
