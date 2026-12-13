import HadronsSubstrate.Values
import HadronsTransitions.PionWidth
import HadronsTransitions.KaonWidth
import HadronsTransitions.KaonPionRatio
import HadronsTransitions.MesonFiniteChannels
import HadronsTransitions.NeutronPrediction
import HadronsTransitions.NeutronContinuum
import HadronsTransitions.NeutralPionWidth
import HadronsTransitions.ChargedCurrentRate
import HadronsTransitions.TauHadronic
import HadronsTransitions.PionCloud
import E8Substrate.E8Margin

/-!
# HadronsTransitions canonical values

Single import for the hadron decay values that `PMAtoms` and `e8p` use. Masses are in
`HadronsSubstrate.Values`.

* Decay constants: `pionDecayConstantE8`, `kaonDecayConstantE8` (`v/1890`, `v/1593`) with their
  `m_e` and MeV bounds.
* Lifetimes, all on one charged-current normalization (`ChargedCurrentRate`):
  `neutronLifetimeContinuumCoulombSeconds` (the E8 neutron: continuum route with the Fermi factor's
  leading term, `881.41–881.68 s`), `neutronLifetimeContinuumSeconds` (no Coulomb, `910.95–911.24 s`),
  `pionMuLifetimeSeconds`, `kaonMuLifetimeSeconds` and `kaonPionRatioRadiative`,
  `neutralPionFiniteLifetimeSeconds`, with bounds; `kaonPionWidthRatio` (tree ratio).
* Tau hadronic width: `RtauUndressed`, `RtauDressed`, `BeUndressed`, `BeDressed`,
  `tauLifetimeUndressedSeconds`, `tauLifetimeDressedSeconds`, with their bounds and the
  strange-mass/dimension-two inputs (`TauHadronic`).
* Margin: `neutronMarginFactor` (`= E8Margin.phaseMargin = 41/43`).
* Axial charge: `gA` (`1.2842–1.2844`, the carrier dressed by its pion cloud, `PionCloud`).
-/

namespace HadronsTransitions.Values

export HadronsTransitions.PionWidth
  (pionDecayConstantE8 pionDecayConstantE8_bounds pionDecayConstantMeV_bounds pionLifetimeE8)
export HadronsTransitions.KaonWidth
  (kaonDecayConstantE8 kaonDecayConstantE8_bounds kaonDecayConstantMeV_bounds kaonLifetimeE8)
export HadronsTransitions.NeutralPionWidth (neutralPionLifetimeE8)
export HadronsTransitions.KaonPionRatio (kaonPionWidthRatio kaonPionWidthRatio_bounds)
export HadronsTransitions
  (neutronMarginFactor neutronMarginFactor_eq
    neutralPionFiniteLifetimeSeconds neutralPionFiniteLifetimeSeconds_bounds)
export HadronsTransitions.NeutronContinuum
  (neutronLifetimeContinuumSeconds neutronLifetimeContinuumSeconds_bounds
    neutronLifetimeContinuumCoulombSeconds neutronLifetimeContinuumCoulombSeconds_bounds)
export HadronsTransitions.ChargedCurrentRate
  (pionMuLifetimeSeconds pionMuLifetimeSeconds_bounds kaonMuLifetimeSeconds
    kaonMuLifetimeSeconds_bounds kaonPionRatioRadiative kaonPionRatioRadiative_bounds)
export HadronsTransitions.TauHadronic
  (msMtau msMtau_lo msMtau_hi msOverMtauSq msOverMtauSq_lo msOverMtauSq_hi
    deltaMsCoeff deltaMsCubicMax deltaMs
    RtauUndressed RtauDressed RtauUndressed_bounds RtauDressed_bounds
    BeUndressed BeDressed be_undressed_bounds be_dressed_bounds
    tauLifetimeUndressedSeconds tauLifetimeDressedSeconds tauLifetime_bounds)
export HadronsTransitions.PionCloud (gA gA_bounds)

end HadronsTransitions.Values
