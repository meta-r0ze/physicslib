import PMConstants.RegulatoryLabels
import PMConstants.ReferenceDirections
import PMFermionConstants.SectorMap
import PMFermionConstants.ColourRecord
/-!
# Hop labels and increment multiplicity

The scalar hop's labels: 16 channels, 5 wires, 2 boundary units (`channelLabels`, `wireLabels`,
`boundaryLabels`). `multiplicity`: labels an increment adds above its parent. `RecordKind`,
`SupportAssignment`, `prior`: the labels a record kind holds below tier `n`.
-/
noncomputable section
namespace PMFermionConstants.LeadingMultiplicity
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMConstants.RegulatoryLabels

/-- Tags, not a fitted multiplicity. -/
def channelLabels : Finset Label := univ.image (fun c : Fin 16 => Sum.inl c)
def wireLabels : Finset Label := univ.image (fun w : Fin 5 => Sum.inr (Sum.inl w))
def boundaryLabels : Finset Label := univ.image (fun b : Fin 2 => Sum.inr (Sum.inr b))

def multiplicity (parent increment : Finset Label) : ℕ := (increment\parent).card

/-- Which hop labels the increment moves is an application input. Neither
record type nor cone dimension determines this map in the existing tree. -/
inductive RecordKind | lepton | colour deriving DecidableEq
abbrev SupportAssignment := RecordKind → Fin 3 → Finset Label

def prior (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) : Finset Label :=
 (univ.filter fun j : Fin 3 => j<n).biUnion (assignment kind)

end PMFermionConstants.LeadingMultiplicity
