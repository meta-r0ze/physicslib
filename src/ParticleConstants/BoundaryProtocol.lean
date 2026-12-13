import ParticleConstants.BoundaryCredits
/-!
# The Governor entry

`governorEntry`: a record's Governor ledger entry (`Coefficients`). Its price is zero at minimal
provision (`BoundaryClosures.governor_zero`).

The v1 Protocol/interval accounting that lived here is retired (git history); the rows use
`RowTemplate`.
-/
noncomputable section
namespace ParticleConstants.BoundaryCredits
open ParticleAction
open Finset E8Substrate E8Substrate.E8Values SectorCurrency SupportDimension
open CorrectionsII PersistenceMechanics

/-- A Governor ledger entry of price `x`. -/
def governorEntry (x : ℝ) (hx : 0≤ x) : SourcedEntry :=
 ⟨.native ⟨x⟩,.native ⟨0⟩,hx,le_rfl⟩

end ParticleConstants.BoundaryCredits
