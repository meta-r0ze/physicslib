import E8Constants.CarrierRepresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The in-cycle mixing as a half-turn shared over the type-preserving channels

`ExchangeAxis`: one generation pair per sector mixes inside the cycle, through the reference's
(vector) class, with no `α`. Mechanism: the weak refresh is the
sign exchange, a half-turn (`CarrierActions.same_axis_iff`); shared evenly over the `N` carriers
the sector's hop may use, each channel carries `π/N`, and the in-cycle mixing is that share.

**The channel count is the type-preserving set.** A sector holds `ν = 16` carriers, the vector
class and one spinor class (`E8Substrate.ChannelSymmetry`). A vector carrier lies on exactly one
axis and that axis fixes its channel type (`CarrierRepresentation.one_axis`, `leftType`); a hop
that changes type is not a cycle event (`LeptonAxisRestriction.repair_cannot_restore`). A spinor
carrier lies on no single axis (`spinor_on_no_axis`: all four coordinates nonzero), so it carries no
type. So the type-preserving channels are the sector's own vector carriers plus the spinor class:
* `quark_channels`: `6` colour carriers + `8` spinor = `14`;
* `lepton_channels`: `2` lepton-axis carriers + `8` spinor = `10`.

**Values.** Quarks, amplitude: `s₁₂ = π/14`. Leptons, probability: the share `π/10`.
One rule covers both sectors. The share is the conductance `π/N`, not the rotation
`sin(π/N)` (`ParticleTransfer.HalfTurnAperture.channel_element`); e8p `CandidateTests` keeps the
rotation comparison. So `s₁₂ = π/14` and `sin²θ₁₂ = π/10` (`ConductionRule`).

The amplitude-versus-probability split matches `NodeElimination` (quarks reach the reference node
by two legs, lepton-axis states by one). The share is derived, not fitted:
`ParticleTransfer.HalfTurnAperture.in_cycle_share` (PM-4 interface conduction and Closure). The
quark value is SCOPE "Coherent return interface". The lepton value rides on the 12 jump, which keeps
one named premise, whole-jump conductance (a ParticleTransfer named premise).
-/

namespace ParticleAction.Transfer.HalfTurnMixing
open E8Action.CarrierEvents E8Constants.CarrierRepresentation

theorem spinor_on_no_axis :
    ∀ d : Carrier 1, (Finset.univ.filter fun i => vector d i ≠ 0).card = 4 := by
  decide +kernel

theorem quark_channels :
    (Finset.univ.filter fun v : V => onLepton v = false).card + Fintype.card (Carrier 1) = 14 := by
  rw [lepton_axis_split.1, carrier_card]

theorem lepton_channels :
    (Finset.univ.filter fun v : V => onLepton v = true).card + Fintype.card (Carrier 1) = 10 := by
  rw [lepton_axis_split.2, carrier_card]

end ParticleAction.Transfer.HalfTurnMixing
