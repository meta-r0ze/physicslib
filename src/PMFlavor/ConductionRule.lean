import PMFlavor.HalfTurnAperture
import PMFlavor.TransferGraph
import PMFlavor.CKM
import PMFlavor.PMNS

/-!
# One rule for the in-cycle transfer in both sectors

`TransferGraph`: the in-cycle transfer is boundary conduction. `HalfTurnAperture` (candidate, premises
there) gives each type-preserving channel the conductance `π/N` of the half-turn aperture:
`N = 14` for quarks, `10` for leptons (`in_cycle_quark`, `in_cycle_lepton`).

How a conductance becomes a mixing observable is the rule the node crossings already use:
* a quark coupling is the admittance between the two generations, and that admittance is the mixing
  amplitude itself (`KronSeries`: the reduced coupling is the series admittance, no further function
  applied);
* a lepton-axis coupling is a conductance read as a probability (`PMAction.NodeElimination.one_leg`,
  Landauer).

Applied to the in-cycle share with no sine: `quark_rule`, `s₁₂ = π/14` (`= CKM.s12`), and
`lepton_rule`, `sin²θ₁₂ = π/10`.

`PMNS.sineSquared 0` is this share (`lepton_rule`). The finite-rotation reading `sin(π/N)` (which
gave the earlier solar form `sin(π/10) = 1/(2φ) = 0.3090`) is retired: on the quark side it gives
`sin(π/14) = 0.22252`, several sigma below `|V_us|`, while `π/14 = 0.22440` fits
(`E8PConstants.CandidateTests.quark_share_fits`, `rotation_excluded`). One rule for both sectors
then fixes `sin²θ₁₂ = π/10 = 0.3142` (JUNO first data `0.3092 ± 0.0087`, `+0.6σ`).

Premises: Closure's equal share and PM-4's interface-limited conduction across the unit boundary
(`HalfTurnAperture`, both cited readings; `in_cycle_share`). Open: that the quark/lepton
amplitude-versus-probability split of the node crossings applies to the in-cycle transfer. The
node rule splits by leg count (`NodeElimination`); the in-cycle transfer has no node, so the split
would have to come from the axis: a lepton-axis state passes through the reference's own conductor
(Landauer: probability), a colour state couples to its partner through a link admittance
(`KronSeries`: amplitude).
-/

noncomputable section
namespace PMFlavor.ConductionRule

/-- The in-cycle channel share for `N` channels. -/
def share (N : ℕ) : ℝ := Real.pi / N

/-- **Quark rule: the share is the mixing amplitude, `s₁₂ = π/14`.** -/
theorem quark_rule : share 14 = CKM.s12 := by
  unfold share CKM.s12; norm_num

/-- **Lepton rule: the share is the mixing probability, `sin²θ₁₂ = π/10`.** -/
theorem lepton_rule : share 10 = PMNS.sineSquared 0 := by
  unfold share; norm_num [PMNS.sineSquared]

end PMFlavor.ConductionRule
