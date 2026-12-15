import ParticleAction.Transfer.ExchangeConventions
import E8Transfer.ReferenceRouting

/-! The native class of a placed active channel and the change of a
two-bank label are different observables. No rate or routing law assumed. -/
namespace ParticleAction.Transfer.ActiveAddress
open E8Action.CarrierEvents E8Substrate.Channels E8Constants.PacketGaugeActions
open ProtocolInventory EPLabelGen ExchangeConventions E8Substrate.Generation

/-- Both signs and every colour give the same shift from the omitted
native class. Static channels give the other shift. -/
theorem bank_class : ∀ (p : Fin 3) (c : Channels),
    glueClass (channelCoordGen p c) =
      classLabel (if active c then indexTransport p - 1 else p) := by
  decide +kernel

/-- Apply the charged row order to the actual active coordinates. -/
theorem active_order (c : Channels) (hc : active c = true) :
    glueClass (channelCoordGen 1 c) = classLabel 2 ∧
    glueClass (channelCoordGen 0 c) = classLabel 1 ∧
    glueClass (channelCoordGen 2 c) = classLabel 0 := by
  simp only [bank_class, hc, ↓reduceIte]
  decide +kernel

/-- The first two active endpoints differ by the reference class.
Their static partners differ by class 2 and the joint labels by class 1. -/
theorem first_pair :
    (packetToKey 2).val + (packetToKey 1).val = (packetToKey 0).val ∧
    (packetToKey 1).val + (packetToKey 0).val = (packetToKey 2).val ∧
    (key 1).val + (key 0).val = (packetToKey 1).val ∧
    E8Transfer.ReferenceRouting.Direct (packetToKey 0).val (packetToKey 0).val ∧
    ¬ E8Transfer.ReferenceRouting.Direct (packetToKey 0).val (packetToKey 1).val := by
  decide +kernel

/-- The net translation on both banks is g. A carrier a on the active
bank plus any such common translation has a unique solution for 1 → 0.
In particular a cannot be the direct class 0. This is endpoint algebra,
without assuming that the intermediate state is admitted. -/
theorem completion : ∀ a g : E8Substrate.Glue,
    ((packetToKey 2).val + a + g = (packetToKey 1).val ∧
     (packetToKey 1).val + g = (packetToKey 0).val) ↔
    (a = (packetToKey 1).val ∧ g = (packetToKey 2).val) := by
  decide +kernel

/-- A bare minimal displacement cannot implement a uniform same-colour
transition on this pair, either before or after toggling the weak sign. -/
theorem colour_test : ∀ s t : Fin 2, ∀ c : Fin 3,
    norm4 (channelCoordGen 0 (.inl (c,t)) - channelCoordGen 1 (.inl (c,s))) =
      if (c = 2 ↔ s ≠ t) then 4 else 12 := by
  decide +kernel

end ParticleAction.Transfer.ActiveAddress
