import HadronConstants.Values
import HadronTransitions.PionWidth
import HadronTransitions.KaonWidth
import HadronTransitions.KaonPionRatio
import HadronTransitions.MesonFiniteChannels
import HadronTransitions.NeutronPrediction
import HadronTransitions.NeutronContinuum
import HadronTransitions.NeutralPionWidth
import HadronTransitions.ChargedCurrentRate
import HadronTransitions.TauHadronic
import HadronTransitions.PionCloud
import E8Substrate.E8Margin

/-!
# HadronTransitions canonical values

Single import for the hadron decay values that `PMAtoms` and `e8p` use. Masses are in
`HadronConstants.Values`.

* Decay constants: `pionDecayConstantE8`, `kaonDecayConstantE8` (`v/1890`, `v/1593`) with their
  `m_e` and MeV bounds.
* Lifetimes, all on one charged-current normalization (`ChargedCurrentRate`):
  `neutronLifetimeContinuumCompleteSeconds` (the canonical E8 neutron: continuum route with the
  full Fermi factor and electron outer radiative correction, `867.9–868.3 s`);
  `neutronLifetimeContinuumSeconds` (no Coulomb, `910.95–911.24 s`) and
  `neutronLifetimeContinuumCoulombSeconds` (leading Coulomb only, `881.41–881.68 s`) are
  labelled intermediates; `pionMuLifetimeSeconds`, `kaonMuLifetimeSeconds` and
  `kaonPionRatioRadiative`, `neutralPionFiniteLifetimeSeconds`, with bounds;
  `kaonPionWidthRatio` (tree ratio).
* Tau hadronic width: `RtauUndressed`, `RtauDressed`, `BeUndressed`, `BeDressed`,
  `tauLifetimeUndressedSeconds`, `tauLifetimeDressedSeconds`, with their bounds and the
  strange-mass/dimension-two inputs (`TauHadronic`).
* Margin: `neutronMarginFactor` (`= E8Margin.phaseMargin = 41/43`).
* Axial charge: `gA` (`1.2842–1.2844`, the carrier dressed by its pion cloud, `PionCloud`).
-/

open HadronSubstrate HadronAction HadronConstants
namespace HadronTransitions.Values

export HadronTransitions.PionWidth
  (pionDecayConstantE8 pionDecayConstantE8_bounds pionDecayConstantMeV_bounds pionLifetimeE8)
export HadronTransitions.KaonWidth
  (kaonDecayConstantE8 kaonDecayConstantE8_bounds kaonDecayConstantMeV_bounds kaonLifetimeE8)
export HadronTransitions.NeutralPionWidth (neutralPionLifetimeE8)
export HadronTransitions.KaonPionRatio (kaonPionWidthRatio kaonPionWidthRatio_bounds)
export HadronTransitions
  (neutronMarginFactor neutronMarginFactor_eq
    neutralPionFiniteLifetimeSeconds neutralPionFiniteLifetimeSeconds_bounds)
export HadronTransitions.NeutronContinuum
  (neutronLifetimeContinuumCompleteSeconds neutronLifetimeContinuumCompleteSeconds_bounds
    neutronLifetimeContinuumSeconds neutronLifetimeContinuumSeconds_bounds
    neutronLifetimeContinuumCoulombSeconds neutronLifetimeContinuumCoulombSeconds_bounds)
export HadronTransitions.ChargedCurrentRate
  (pionMuLifetimeSeconds pionMuLifetimeSeconds_bounds kaonMuLifetimeSeconds
    kaonMuLifetimeSeconds_bounds kaonPionRatioRadiative kaonPionRatioRadiative_bounds)
export HadronTransitions.TauHadronic
  (msMtau msMtau_lo msMtau_hi msOverMtauSq msOverMtauSq_lo msOverMtauSq_hi
    deltaMsCoeff deltaMsCubicMax deltaMs
    RtauUndressed RtauDressed RtauUndressed_bounds RtauDressed_bounds
    BeUndressed BeDressed be_undressed_bounds be_dressed_bounds
    tauLifetimeUndressedSeconds tauLifetimeDressedSeconds tauLifetime_bounds)
export HadronTransitions.PionCloud (gA gA_bounds)

end HadronTransitions.Values
