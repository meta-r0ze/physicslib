import PMConstants.CarrierActions
import PMKAutomaton.Interface

/-!
# Internal carrier partner geometry
The weak-partner and antipode identities describe the internal D4 carrier table.
Spin and wall matrices act on the separate spacetime Sites factor in KA TypedModes.
These coordinate identities supply neither a Dirac placement nor an event price.
-/

namespace PMElementaryParticles.DoubletSign
open PMAction PMAction.CarrierEvents PMConstants.CarrierRepresentation

theorem weak_partner_is_antipode : ∀ v : V,
    PMConstants.CarrierActions.signExchange v = CarrierParity.antipode 0 v := by decide +kernel

theorem words_commute_antipode : ∀ (c : Fin 3) (g : Fin 6) (v : Carrier c),
    CarrierWeyl.lookup c g (CarrierParity.antipode c v) =
      CarrierParity.antipode c (CarrierWeyl.lookup c g v) := by decide +kernel

end PMElementaryParticles.DoubletSign
