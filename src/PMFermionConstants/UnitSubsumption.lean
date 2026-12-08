import PMFermionConstants.BoundaryClosures
/-!
# The record's unit

`ConfigurationImpliesExistence`: a record that returns its configuration persists, so its unit is
not paid again. `ElectronIsMarginFloor`: the electron unit includes its Margin floor (PM-3).
-/
noncomputable section
namespace PMFermionConstants.UnitSubsumption
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension CorrectionsII BoundaryCredits

/-- [Named accounting identification] Coordinates suffice for existence;
zero configuration keeps the unit as its sole coordinate. -/
def ConfigurationImpliesExistence (unitBill : ℕ → ℝ) : Prop :=
 unitBill 0=1 ∧ ∀ count,0<count → unitBill count=0

/-- [Named unit/spectral identification] The unit already contains the floor;
no second correction is billed on this same electron record. -/
def ElectronIsMarginFloor (unit extra : ℝ) : Prop := unit=1 ∧ extra=0

end PMFermionConstants.UnitSubsumption
