import ParticleConstants.RowTemplate
import ParticleConstants.LightPair
import ParticleConstants.TopReserve
/-! Public Tier Ladder exports: the canonical rows and their certified enclosures
(`RowTemplate`). `tools/e8p` reads only these. -/

namespace ParticleConstants.Values
export ParticleConstants.RowTemplate (LeptonRow leptonRowValue rowBounds row_bounds muon tau muon_value tau_value
  bOverS cOverS bOverC bOverS_value cOverS_value bOverC_value sOverU sOverU_value)
export ParticleConstants.TopReserve (top top_value)
export ParticleConstants.LightPair (sOverMud sOverMud_value uOverD uOverD_value sOverD sOverD_value)
end ParticleConstants.Values
