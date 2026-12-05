import PMFermionConstants.CorrectionsIIMargin

/-!
# Regulated boundary coordinates by tier

`regulatedBoundary n`: the boundary coordinates restored at tier `n`. None at tier one, `chi` at
tier two. The v1 normalizer and correction scoreboard that lived here are retired (git history).
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency PersistenceMechanics SupportDimension

def regulatedBoundary (n : ℕ) : Finset Coordinate := restored n∩boundaries

theorem boundary_credit_tier_one : (regulatedBoundary 1).card=0 := by decide +kernel

theorem boundary_credit_tier_two : (regulatedBoundary 2).card=chi := by decide +kernel

end PMFermionConstants.CorrectionsII
