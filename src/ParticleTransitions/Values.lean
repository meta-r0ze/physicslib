import ParticleTransitions.MuonDecay
import ParticleTransitions.TauLeptonic

/-! Public elementary-particle decay exports. `tools/e8p` reads only these. -/

namespace ParticleTransitions.Values
export ParticleTransitions.MuonDecay (muonLifetimeSeconds muonLifetimeSeconds_bounds treeLifetimeSeconds
  treeLifetimeSeconds_bounds radiativeFactor radiativeFactor_bounds wFactor wFactor_bounds)
export ParticleTransitions.TauLeptonic (muOverE muOverE_bounds muOverECorrected muOverECorrected_bounds
  universality universality_bounds)
end ParticleTransitions.Values
