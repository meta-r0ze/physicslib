import PMFermionConstants.LeadingMultiplicity
import PMFermionConstants.SectorLedger
/-!
# The t row's budget level (open)

`zero_reserve_mass`: with the coupling readout and an admissible zero reserve, the mass is the
budget, `M = B`. `ReserveMarginIdentification` and the zero reserve
(`MassInterface.ZeroReserveIdentification`) are the t row's two `model` premises (FC TODO).
-/
noncomputable section
namespace PMFermionConstants.LeadingSlots
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open SectorCurrency LeadingMultiplicity

/-- Saturated interface, composed directly from the existing two readouts. -/
theorem zero_reserve_mass {P reserve y s l M B : ℝ}
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hz : MassInterface.ZeroReserveIdentification reserve)
 (ha : ImpedanceMatching.Admissible P reserve s l) (hm : MassConsistency M y B) : M=B := by
 have hu := (MassInterface.zero_reserve_readout hP hs hl hy hz ha).2
 change M=y*B at hm
 simpa only [hu,one_mul] using hm

/-- Named resource identification, distinct from reserve+spent=offered.
It is NOT derived from retention or from the amplitude readout. -/
def ReserveMarginIdentification (reserve w tau price W R : ℝ) : Prop :=
 reserve=w*SectorMargin.refreshCost tau price W R

/-! Common ambient representation of the EXISTING cones, so the following
countermodels use the same point/worldline/spatial nesting. No new cone count. -/
open PersistencePremises.CausalCones

end PMFermionConstants.LeadingSlots
