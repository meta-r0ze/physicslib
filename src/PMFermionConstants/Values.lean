import PMFermionConstants.RowTemplate
import PMFermionConstants.MuonDecay

/-! Public Tier Ladder exports: the canonical rows and their certified enclosures
(`RowTemplate`) and the muon lifetime (`MuonDecay`). `tools/e8p` reads only these. -/

namespace PMFermionConstants.Values
export PMFermionConstants.RowTemplate (LeptonRow leptonRowValue rowBounds row_bounds muon tau muon_value tau_value
  bOverS cOverS bOverC bOverS_value cOverS_value bOverC_value)
export PMFermionConstants.MuonDecay (muonLifetimeSeconds muonLifetimeSeconds_bounds)
end PMFermionConstants.Values
