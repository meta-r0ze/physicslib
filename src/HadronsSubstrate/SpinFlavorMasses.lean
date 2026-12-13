import HadronsSubstrate.CompositeMasses
import ParticleConstants.Values
import Mathlib.Tactic

/-!
# Margin signs from the composite masses

The two mass comparisons split from the spin-flavor coefficients: the neutron lies above
`p + e`, and the charged pion above the muon.
-/

noncomputable section
namespace HadronsSubstrate.SpinFlavorMasses

/-- **The neutron lies above `p + e`** (`m_n − m_p − m_e > 0`, `m_e` units). -/
theorem neutron_margin_pos : 1 < CompositeMasses.neutron - CompositeMasses.proton := by
  have hn := CompositeMasses.neutron_value
  have hp := CompositeMasses.proton_value
  linarith [hn.1, hp.2]

/-- **The charged pion lies above the muon** (`m_π − m_μ > 0`, `m_e` units). -/
theorem pion_margin_pos :
    ParticleConstants.Values.muon < CompositeMasses.pionPlus := by
  have hπ := CompositeMasses.pionPlus_value
  have hμ := ParticleConstants.Values.muon_value
  linarith [hπ.1, hμ.2]

end HadronsSubstrate.SpinFlavorMasses
