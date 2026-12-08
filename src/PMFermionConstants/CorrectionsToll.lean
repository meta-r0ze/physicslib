import PMFermionConstants.LocalizationFloor
import PMElementaryParticles.Catalogue
/-!
# Subsystem C: the coupling legs

`ChannelIsIdentity`: a matter record is its channel. Its coupling labels are the restored support
coordinates (`couplingLabels`), `sigma + chi = 7` for a lepton (`coupling_label_count`).
-/
noncomputable section
namespace PMFermionConstants.Corrections
open PMElementaryParticles
open PMConstants.PacketGaugeActions
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency
open PMConstants.RegulatoryLabels

/-- Template values, not joint configurations or held spatial sites. -/
def couplingLabels : Finset Label :=
 (univ : Finset (Fin 5 ⊕ Fin 2)).image Sum.inr

/-- [Named per-coupling identity/restoration contract] All remaining template
labels are independently regulated. That admission is NOT bare identity. -/
structure ChannelIsIdentity (channel : Channels) (index : Channels ≃ Fin 16) (hop : ℕ → Hop) (legs : ℕ → Finset Label) : Prop where
 fixed : ∀ tick,(hop tick).1=index channel
 template : ∀ tier,legs tier=couplingLabels

theorem coupling_label_count : couplingLabels.card=sigma+chi ∧ couplingLabels.card=7 := by
 decide +kernel

end PMFermionConstants.Corrections
