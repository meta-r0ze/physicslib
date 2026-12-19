import HadronAction.EventPassages
import ParticleTransitions.MuonDecay
import HadronConstants.CompositeMasses

/-!
# The Map slot of a charged-current channel is `G ^ n`

`PersistenceMechanics.Decay.DecayChannel` puts the overlap of the conserved identity between parent
and products in its Map slot; PM-4's mismatch `K` (`D = c K f`) is the same number seen from the
other side. For a charged current that number is the event's probability: the event moves `n`
records across the interface, each crossing with the path's conductance `G` at one price (Closure),
independently (`HadronAction.EventPassages.event_probability`), so

  `map = G ^ n`   (`currentMap`),

with `n` from the composite (`EventPassages.eventPassages`: a coloured constituent moves itself and
its owner, `2`; a colourless record moves itself, `1`).

* `currentMap_readout`: `G ^ n` is the square of Flavor's readout (`ConductionRule.readout`: `G` as
  an amplitude for a quark, as a probability for a lepton), so the Map slot is `|V|²` or `sin²θ`.
* `quark_map`, `lepton_map`: `G²` for a coloured constituent, `G` for a colourless one.
* `quark_12_map`: the Cabibbo current's Map is `s₁₂²` (`CKM.s12 = π/14`); `lepton_12_map`: the solar
  current's is `sin²θ₁₂` (`π/10`).
* `same_generation_map`: a current that changes no generation crosses no wall, `G = 1`, so its Map
  is `1` whatever `n` is. `muon_map`: the muon channel's Map (`MuonDecay.muonChannel`, `1`, "a
  same-generation lepton current") is this case; the tau's leptonic channels are the same
  (`TauLeptonic`, lepton universality), so both are checks of the rule, not inputs.
-/

open HadronSubstrate HadronAction
namespace HadronTransitions.ChannelMap
open ParticleTransfer.ConductionRule HadronAction.EventPassages ParticleAction.Catalogue

/-- **The Map slot of a current**: `n` records each crossing with probability `G`. -/
def currentMap (G : ℝ) (n : ℕ) : ℝ := G ^ n

/-- The Map slot is the square of Flavor's readout. -/
theorem currentMap_readout (onAxis : Bool) {G : ℝ} (hG : 0 ≤ G) :
    currentMap G (passages onAxis) = readout onAxis G ^ 2 :=
  (readout_sq_passages onAxis hG).symm

/-- A coloured constituent's current: `G²`. -/
theorem quark_map {o : Object} (ho : HadronSubstrate.Occupancy.IsColoured o) (G : ℝ) :
    currentMap G (eventPassages o) = G ^ 2 := by
  rw [currentMap, coloured_two ho]

/-- A colourless record's current: `G`. -/
theorem lepton_map {o : Object} (ho : ¬ HadronSubstrate.Occupancy.IsColoured o) (G : ℝ) :
    currentMap G (eventPassages o) = G := by
  rw [currentMap, colourless_one ho, pow_one]

theorem share_nonneg (N : ℕ) : 0 ≤ share N := by
  unfold share; positivity

/-- **The Cabibbo current's Map is `s₁₂²`.** -/
theorem quark_12_map : currentMap (share 14) (passages false) = ParticleTransfer.CKM.s12 ^ 2 := by
  rw [currentMap_readout false (share_nonneg 14), readout_quark_12]

/-- **The solar current's Map is `sin²θ₁₂`.** -/
theorem lepton_12_map : currentMap (share 10) (passages true) = ParticleTransfer.PMNS.sine 0 ^ 2 := by
  rw [currentMap_readout true (share_nonneg 10), readout_lepton_12]

/-- **A same-generation current has Map `1`.** -/
theorem same_generation_map (n : ℕ) : currentMap 1 n = 1 := one_pow n

/-- **The muon channel's Map is the same-generation case.** -/
theorem muon_map :
    ParticleTransitions.MuonDecay.muonChannel.map = currentMap 1 (passages true) := by
  rw [same_generation_map]; rfl

end HadronTransitions.ChannelMap
