import HadronConstants.CompositeMasses
import HadronConstants.MesonMasses
import HadronSubstrate.TollGovernor
import HadronConstants.HadronTemplate
import HadronConstants.MagneticShare
import HadronConstants.NucleonBase

/-!
# HadronSubstrate canonical values

Single import for the hadron-level values (masses, radius, emission weight) that
`HadronTransitions`, `PMAtoms` and `e8p` use. Decay constants and lifetimes are in
`HadronTransitions.Values`.

* Nucleons (`m_e` units): `proton`, `neutron` with `proton_value`, `neutron_value`;
  `protonRadius_value` (fm).
* Mesons: `pionPlus`, `pion0`, `kaon0`, `kaonPlus` with their `m_e` and MeV enclosures;
  (`α⁻¹` is one cell's six-pillar budget, `MesonMasses.geometricIndex_pillars`).
* Emission: `emissionWeight` (Toll), `governorPerSlot`.
* Λ template `lambda0_template_mev` (MeV, no rest); core moments `lambdaCore`, `omegaCore` (each part
  read at the whole's share, `MagneticShare`).
-/

open HadronSubstrate HadronAction
namespace HadronConstants.Values

export HadronConstants.CompositeMasses
  (proton neutron proton_value neutron_value protonRadius_value
    pion0 pionPlus kaon0 kaonPlus pion0_value pionPlus_value kaonPlus_value pion0_mev_value
    pionPlus_mev_value kaon0_mev_value kaonPlus_mev_value)
export HadronSubstrate.TollGovernor (emissionWeight emissionWeight_pos governorPerSlot)
export HadronConstants.HadronTemplate (lambda0_template_mev)
export HadronConstants.MagneticShare (lambdaCore omegaCore lambdaCore_bounds omegaCore_bounds)

end HadronConstants.Values
