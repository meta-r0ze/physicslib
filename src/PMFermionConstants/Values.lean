import PMFermionConstants.BoundaryCertificatesV2
import PMFermionConstants.BoundaryCertificates
import PMFermionConstants.BoundaryAssembly

/-! Public Tier Ladder exports; physical readings and recorded values are unchanged. -/

namespace PMFermionConstants.Values

/-! Parameterized boundary-account intervals only. Finite price/symmetry/loss
bounds and physical admissions are explicit; no default prediction is selected. -/
export PMFermionConstants.BoundaryCredits (boundaryIntervalLo boundaryIntervalHi)

/-! Locked pre-comparison enclosures and per-row premises. These are the only
new numeric value API for the official Tier Ladder comparison. -/
export PMFermionConstants.BoundaryConvention (tierLadderBounds tierLadderPremises)

end PMFermionConstants.Values

namespace PMFermionConstants.Values
export PMFermionConstants.BoundaryConventionV2
 (tierLadderBoundsV2 tierLadderPremisesV2 tierLadderChangesV2)
end PMFermionConstants.Values
