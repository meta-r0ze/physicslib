import PMElementaryParticlesDecay.MuonDecay
import PMElementaryParticlesDecay.TauLeptonic

/-! Public elementary-particle decay exports. `tools/e8p` reads only these. -/

namespace PMElementaryParticlesDecay.Values
export PMElementaryParticlesDecay.MuonDecay (muonLifetimeSeconds muonLifetimeSeconds_bounds treeLifetimeSeconds
  treeLifetimeSeconds_bounds radiativeFactor radiativeFactor_bounds wFactor wFactor_bounds)
export PMElementaryParticlesDecay.TauLeptonic (muOverE muOverE_bounds muOverECorrected muOverECorrected_bounds
  universality universality_bounds)
end PMElementaryParticlesDecay.Values
