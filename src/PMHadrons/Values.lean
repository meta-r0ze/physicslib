import PMHadrons.CompositeMasses
import PMHadrons.MesonMasses
import PMHadronConstants.TollGovernor
import PMHadrons.HadronForm
import PMHadrons.MagneticShare

/-!
# PMHadrons canonical values

Single import for the hadron-level values (masses, radius, emission weight) that
`PMHadronsDecay`, `PMAtoms` and `e8p` use. Decay constants and lifetimes are in
`PMHadronsDecay.Values`.

* Nucleons (`m_e` units): `proton`, `neutron` with `proton_value`, `neutron_value`;
  `protonRadius_value` (fm).
* Mesons: `pionPlus`, `pion0`, `kaon0`, `kaonPlus` with their `m_e` and MeV enclosures;
  (`α⁻¹` is one cell's six-pillar budget, `MesonMasses.geometricIndex_pillars`).
* Emission: `emissionWeight` (Toll), `governorPerSlot`.
* Λ template `lambda0_template_mev` (MeV, no rest); core moments `lambdaCore`, `omegaCore` (each part
  read at the whole's share, `MagneticShare`).
-/

namespace PMHadrons.Values

export PMHadrons.CompositeMasses
  (proton neutron proton_value neutron_value protonRadius_value
    pion0 pionPlus kaon0 kaonPlus pion0_value pionPlus_value kaonPlus_value pion0_mev_value
    pionPlus_mev_value kaon0_mev_value kaonPlus_mev_value)
export PMHadronConstants.TollGovernor (emissionWeight emissionWeight_pos governorPerSlot)
export PMHadrons.HadronForm (lambda0_template_mev)
export PMHadrons.MagneticShare (lambdaCore omegaCore lambdaCore_bounds omegaCore_bounds)

end PMHadrons.Values
