import PMFermionConstants.RowTemplate
import PMFermionConstants.LightPair
import PMFermionConstants.TopReserve
/-! Public Tier Ladder exports: the canonical rows and their certified enclosures
(`RowTemplate`). `tools/e8p` reads only these. -/

namespace PMFermionConstants.Values
export PMFermionConstants.RowTemplate (LeptonRow leptonRowValue rowBounds row_bounds muon tau muon_value tau_value
  bOverS cOverS bOverC bOverS_value cOverS_value bOverC_value sOverU sOverU_value)
export PMFermionConstants.TopReserve (top top_value)
export PMFermionConstants.LightPair (sOverMud sOverMud_value uOverD uOverD_value sOverD sOverD_value)
end PMFermionConstants.Values
