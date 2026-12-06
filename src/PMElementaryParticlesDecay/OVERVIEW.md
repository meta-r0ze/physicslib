# PMElementaryParticlesDecay — overview

## Machinery (masses as parameters)

| Topic | Modules |
| --- | --- |
| Contact width and the `192 pi^3` | `MuonRate`, `MassScaling`, `WeakMatching`, `SpinorRateBridge`, `MuonAmplitude` |
| Massive daughter | `MassiveWidth`, `MassiveDaughterSpectrum`, `MassiveExternalAmplitude`, `MassiveMuon`, `MassivePair`, `MassiveVolume` |
| Measure | `ElectronMeasure`, `PolarMeasure`, `PhaseSpace`, `PairTransport`, `PairIsotropy`, `PairShell`, `PairSphere`, `ContinuumPair`, `PairInvariantSpectrum`, `NullBoost` |
| Radiative and W | `MuonRadiativeLog`, `RadiativeIntegrals`, `WExchangeRate` |
| Survival and rate | `DecayLaw`, `MeanLife`, `RateModel`, `Widths`, `SectorStability` |
| Transitions and channels | `SubstrateTransition`, `CarrierTransitionOperator`, `ExternalStates`, `FinalStateBridge`, `TopTransition`, `InclusiveMixing`, `ChargedRowReadout` |
| Finite spectral channel | `BetaLattice`, `LatticeSpectral`, `LeptonLattice`, `SubstrateBridge`, `ScalingObligations` |

All modules are in `PMElementaryParticlesDecay.*`.

## Registry

`DecayPremises` lists every factor of the lepton widths with its pillar (EP conversion map) and
premise classes: G_F, masses, survival law, amplitude, measure and flux, massive phase, threshold,
charged-current restriction, lepton number, radiative series, running coupling, W propagator, tau
hadronic channel. `workList` is the open `model` premises.

## Widths

| Module | Result | Comparison |
| --- | --- | --- |
| `MuonDecay` | Muon width from registry factors only: E8 G_F, the canonical muon row, `192 pi^3` (`MuonRate.muon_rate`), the electron's phase factor (`MassiveWidth.phase`) | tree 2.18775-2.18776 us; with the radiative factor to two loops and the W propagator: 2.196980-2.196991 us against MuLan 2.1969811(22) us (scored) |
| `MuonTransition` | Muon decay as a `PMAction.Execution.CompositeTransition`: the muon composite (FC `RowRecord.muonComposite`, five coordinate lines) hands off to the electron and two neutrino light records at the physical tick (`muonTransition_holds`); an open channel leaves no Margin (`open_channel_no_margin`, `open_channel_not_persists`); the carry lands each product on one branch (`carry_lands_on_a_branch`), weighted by the squared transition operator (`handoffWeight`) | the carry from the charged-current operator and the channel cost are open |
| `RadiativeFactor` | The muon rate over the neutrino-pair mass y: tree weight F0(y) = 2(1-y)^2(1+2y), int F0 = 1; the one-loop weight is F0 - (alpha/2 pi) F1 | F1(y) rebuilt from the one-loop integrands (`tools/radiative_f1_from_integrands.py`, 5e-4); `F1_integral`: int F1 = pi^2 - 25/4 (Lean) |
| `TauLeptonic` | The same width at the tau row; ratios in which the leading radiative factor cancels | B_mu/B_e 0.9724-0.9727 (PDG 0.9762(28), -1.3 sigma); Gamma(tau -> e)/Gamma(mu -> e) 1.3455-1.3457e6 (measured 1.3486(38)e6, -0.8 sigma) |

## Exports

`Values`: `muonLifetimeSeconds`, `muOverE`, `universality` and their bounds. e8p keys
`muon_lifetime_s`, `tau_mu_over_e`, `tau_e_over_mu_width`.
