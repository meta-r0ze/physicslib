import PMFermionConstants.SectorCurrency
import PMConstants.SurfaceBudget
/-!
# One canonical mass

`MassConsistency`: the event ledger, the mode's mass and `y B` are one mass.
-/
noncomputable section
namespace PMFermionConstants.SectorCurrency
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values Matrix

/-- Named physical consistency of the two event readings, not an identity
between an arbitrary held-event footprint and an occupied eigenmode. -/
def MassConsistency (M_A y B : ℝ) : Prop := M_A=y*B

end PMFermionConstants.SectorCurrency
