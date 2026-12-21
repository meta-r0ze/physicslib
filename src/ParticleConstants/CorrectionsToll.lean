import ParticleConstants.LocalizationFloor
import ParticleAction.Catalogue
/-!
# Subsystem C: the coupling legs

`ChannelIsIdentity`: a matter record is its channel. Its coupling labels are the restored support
coordinates (`couplingLabels`), `sigma + chi = 7` for a lepton (`coupling_label_count`).
-/
noncomputable section
namespace ParticleConstants.Corrections
open ParticleAction
open E8Constants.PacketGaugeActions
open Finset E8Substrate E8Substrate.E8Values SectorCurrency
open E8Constants.RegulatoryLabels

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

/-- Any channel and channel-indexing admit the `ChannelIsIdentity` contract with the
channel-indexed hop and the restored coupling-label template. -/
theorem channelIsIdentityWitness (channel : Channels) (index : Channels ≃ Fin 16) :
    ChannelIsIdentity channel index
      (fun _ => (index channel, 0, (0 : Fin 2))) (fun _ => couplingLabels) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end ParticleConstants.Corrections
