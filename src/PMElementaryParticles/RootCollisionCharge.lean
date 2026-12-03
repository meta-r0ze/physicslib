import PMKAutomaton.RootCollisionRoutes
import PMConstants.CarrierChannels

/-!
# Canonical channel charge on the supplied fixed-payload collision family

Roots and channel labels are supplied as paired payloads. The two port routings
keep those pairs intact. This theorem uses PMConstants.CarrierChannels.electric; it does
not assign a channel to a bare E8 root or admit either routing as physics.
-/
namespace PMElementaryParticles.RootCollisionCharge
open PMKAutomaton.RootCollisionRoutes

theorem routes_preserve_electric (b g : Bool)
    (p : Ports (PMKAutomaton.ClockSymmetry.Root × PMConstants.PacketGaugeActions.Channels)) :
    ((update b g p).1.elim 0 (fun r => PMConstants.CarrierChannels.electric r.2) +
      (update b g p).2.elim 0 (fun r => PMConstants.CarrierChannels.electric r.2)) =
      p.1.elim 0 (fun r => PMConstants.CarrierChannels.electric r.2) +
      p.2.elim 0 (fun r => PMConstants.CarrierChannels.electric r.2) :=
  charge_conserved (fun r => PMConstants.CarrierChannels.electric r.2) b g p

end PMElementaryParticles.RootCollisionCharge
