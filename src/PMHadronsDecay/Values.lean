import PMHadrons.Values
import PMHadronsDecay.PionWidth
import PMHadronsDecay.KaonWidth
import PMHadronsDecay.KaonPionRatio
import PMHadronsDecay.MesonFiniteChannels
import PMHadronsDecay.NeutronPrediction
import PMHadronsDecay.DecayInstantiation
import PMHadronsDecay.NeutronContinuum
import PMHadronsDecay.NeutralPionWidth
import PMHadronsDecay.ChargedCurrentRate
import PMHadronsDecay.TauHadronic
import PMSubstrate.E8Margin

/-!
# PMHadronsDecay canonical values

Single import for the hadron decay values that `PMAtoms` and `e8p` use. Masses are in
`PMHadrons.Values`.

* Decay constants: `pionDecayConstantE8`, `kaonDecayConstantE8` (`v/1890`, `v/1593`) with their
  `m_e` and MeV bounds.
* Lifetimes: `neutronLifetimeContinuumCoulombSeconds` (the E8 neutron: continuum route with the
  Fermi factor's leading term, `923.37–923.39 s`), `neutronLifetimeContinuumSeconds` (no Coulomb),
  `neutronLifetimeUnifiedSeconds` (the `3³` spectral template, comparison),
  `pionMuLifetimeSeconds`, `kaonMuLifetimeSeconds` and `kaonPionRatioRadiative` (one charged-current
  normalization, `ChargedCurrentRate`), `neutralPionFiniteLifetimeSeconds`, with bounds;
  `pionLifetimeCorrectedSeconds` (the earlier `32/33` stage) and `kaonPionWidthRatio` (tree ratio).
* Tau hadronic width: `RtauUndressed`, `RtauDressed`, `BeUndressed`, `BeDressed`,
  `tauLifetimeUndressedSeconds`, `tauLifetimeDressedSeconds`, with their bounds and the
  strange-mass/dimension-two inputs (`TauHadronic`).
* Margin: `neutronMarginFactor` (`= E8Margin.phaseMargin = 41/43`).
-/

namespace PMHadronsDecay.Values

export PMHadronsDecay.PionWidth
  (pionDecayConstantE8 pionDecayConstantE8_bounds pionDecayConstantMeV_bounds pionLifetimeE8)
export PMHadronsDecay.KaonWidth
  (kaonDecayConstantE8 kaonDecayConstantE8_bounds kaonDecayConstantMeV_bounds kaonLifetimeE8)
export PMHadronsDecay.NeutralPionWidth (neutralPionLifetimeE8)
export PMSubstrate.E8Margin (pionCorrectedLifetime)
export PMHadronsDecay.KaonPionRatio (kaonPionWidthRatio kaonPionWidthRatio_bounds)
export PMHadronsDecay
  (neutronMarginFactor neutronMarginFactor_eq pionLifetimeCorrectedSeconds
    pionLifetimeCorrectedSeconds_bounds
    neutralPionFiniteLifetimeSeconds neutralPionFiniteLifetimeSeconds_bounds)
export PMHadronsDecay.NeutronContinuum
  (neutronLifetimeContinuumSeconds neutronLifetimeContinuumSeconds_bounds
    neutronLifetimeContinuumCoulombSeconds neutronLifetimeContinuumCoulombSeconds_bounds)
export PMHadronsDecay.DecayInstantiation
  (neutronLifetimeUnifiedSeconds neutronLifetimeUnifiedSeconds_bounds)
export PMHadronsDecay.ChargedCurrentRate
  (pionMuLifetimeSeconds pionMuLifetimeSeconds_bounds kaonMuLifetimeSeconds
    kaonMuLifetimeSeconds_bounds kaonPionRatioRadiative kaonPionRatioRadiative_bounds)
export PMHadronsDecay.TauHadronic
  (msMtau msMtau_lo msMtau_hi msOverMtauSq msOverMtauSq_lo msOverMtauSq_hi
    deltaMsCoeff deltaMsCubicMax deltaMs
    RtauUndressed RtauDressed RtauUndressed_bounds RtauDressed_bounds
    BeUndressed BeDressed be_undressed_bounds be_dressed_bounds
    tauLifetimeUndressedSeconds tauLifetimeDressedSeconds tauLifetime_bounds)

end PMHadronsDecay.Values
