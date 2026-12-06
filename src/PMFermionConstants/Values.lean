import PMFermionConstants.RowTemplate
import PMFermionConstants.MuonDecay
import PMFermionConstants.TauLeptonic

/-! Public Tier Ladder exports: the canonical rows and their certified enclosures
(`RowTemplate`), the muon lifetime (`MuonDecay`) and the tau leptonic ratios (`TauLeptonic`). `tools/e8p` reads only these. -/

namespace PMFermionConstants.Values
export PMFermionConstants.RowTemplate (LeptonRow leptonRowValue rowBounds row_bounds muon tau muon_value tau_value
  bOverS cOverS bOverC bOverS_value cOverS_value bOverC_value)
export PMFermionConstants.MuonDecay (muonLifetimeSeconds muonLifetimeSeconds_bounds)
export PMFermionConstants.TauLeptonic (muOverE muOverE_bounds universality universality_bounds)
end PMFermionConstants.Values
