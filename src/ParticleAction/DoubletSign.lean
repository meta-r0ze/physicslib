import E8Constants.CarrierActions
import ParticleSubstrate.Interface

/-!
# Internal carrier partner geometry
The weak-partner and antipode identities describe the internal D4 carrier table.
Spin and wall matrices act on the separate spacetime Sites factor in ParticleSubstrate TypedModes.
These coordinate identities supply neither a Dirac placement nor an event price.
-/

namespace ParticleAction.DoubletSign
open E8Action E8Action.CarrierEvents E8Constants.CarrierRepresentation

theorem weak_partner_is_antipode : ∀ v : V,
    E8Constants.CarrierActions.signExchange v = CarrierParity.antipode 0 v := by decide +kernel

end ParticleAction.DoubletSign
