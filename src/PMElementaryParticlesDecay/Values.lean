import PMElementaryParticlesDecay.MuonDecay
import PMElementaryParticlesDecay.TauLeptonic

/-! Public elementary-particle decay exports. `tools/e8p` reads only these. -/

namespace PMElementaryParticlesDecay.Values
export PMElementaryParticlesDecay.MuonDecay (muonLifetimeSeconds muonLifetimeSeconds_bounds)
export PMElementaryParticlesDecay.TauLeptonic (muOverE muOverE_bounds universality universality_bounds)
end PMElementaryParticlesDecay.Values
