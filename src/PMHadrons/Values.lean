import PMHadrons.CompositeMasses
import PMHadrons.MesonMasses
import PMHadrons.TollGovernor

/-!
# PMHadrons canonical values

Single import for the hadron-level values (masses, radius, cell budget, emission weight) that
`PMHadronsDecay`, `PMAtoms` and `e8p` use. Decay constants and lifetimes are in
`PMHadronsDecay.Values`.

* Nucleons (`m_e` units): `proton`, `neutron` with `proton_value`, `neutron_value`;
  `protonRadius_value` (fm).
* Mesons: `pionPlus`, `pion0`, `kaon0`, `kaonPlus` with their `m_e` and MeV enclosures;
  `cellBudget` (one cell's six-pillar budget, `= α⁻¹`).
* Emission: `emissionWeight` (Toll), `governorPerSlot`.
-/

namespace PMHadrons.Values

export PMHadrons.CompositeMasses
  (proton neutron proton_value neutron_value protonRadius_value
    pion0 kaon0 kaonPlus pion0_value kaonPlus_value pion0_mev_value kaon0_mev_value
    kaonPlus_mev_value)
export PMHadrons.MesonMasses (pionPlus pionPlus_value pionPlus_mev_value cellBudget)
export PMHadrons.TollGovernor (emissionWeight emissionWeight_pos governorPerSlot)

end PMHadrons.Values
