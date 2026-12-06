# PMElementaryParticlesDecay — overview

## Machinery (masses as parameters)

| Topic | Modules |
| --- | --- |
| Contact width and the `192 pi^3` | `MuonRate`, `MassScaling`, `WeakMatching`, `SpinorRateBridge`, `MuonAmplitude` |
| Massive daughter | `MassiveWidth`, `MassiveDaughterSpectrum`, `MassiveExternalAmplitude`, `MassiveMuon`, `MassivePair`, `MassiveVolume` |
| Measure | `ElectronMeasure`, `PolarMeasure`, `PhaseSpace`, `PairTransport`, `PairIsotropy`, `PairShell`, `PairSphere`, `ContinuumPair`, `PairInvariantSpectrum`, `NullBoost` |
| Radiative and W | `MuonRadiativeLog`, `RadiativeCorrection`, `RadiativeIntegrals`, `WExchangeRate` |
| Survival and rate | `DecayLaw`, `MeanLife`, `RateModel`, `Widths`, `SectorStability` |
| Transitions and channels | `SubstrateTransition`, `CarrierTransitionOperator`, `ExternalStates`, `FinalStateBridge`, `TopTransition`, `InclusiveMixing`, `ChargedRowReadout` |
| Finite spectral channel | `BetaLattice`, `LatticeSpectral`, `LeptonLattice`, `SubstrateBridge`, `ScalingObligations` |

These modules keep their `PMElementaryParticles.*` namespaces for now (TODO).

## Registry

`DecayPremises` lists every factor of the lepton widths with its pillar (EP conversion map) and
premise classes: G_F, masses, survival law, amplitude, measure and flux, massive phase, threshold,
charged-current restriction, lepton number, radiative series, running coupling, W propagator, tau
hadronic channel. `workList` is the open `model` premises.

## Widths

| Module | Result | Comparison |
| --- | --- | --- |
| `MuonDecay` | Muon width from registry factors only: E8 G_F, the canonical muon row, `192 pi^3` (`MuonRate.muon_rate`), the electron's phase factor (`MassiveWidth.phase`) | 2.18775-2.18776 us without a radiative factor, 0.42% below MuLan 2.1969811(22) us (not scored) |
| `RadiativeFactor` | The muon rate over the neutrino-pair mass y: tree weight F0(y) = 2(1-y)^2(1+2y), int F0 = 1; the one-loop weight is F0 - (alpha/2 pi) F1 (F1 open) | int F1 = pi^2 - 25/4 checked numerically (`tools/radiative_factorization_check.py`) |
| `TauLeptonic` | The same width at the tau row; ratios in which the leading radiative factor cancels | B_mu/B_e 0.9724-0.9727 (PDG 0.9762(28), -1.3 sigma); Gamma(tau -> e)/Gamma(mu -> e) 1.3455-1.3457e6 (measured 1.3486(38)e6, -0.8 sigma) |

## Exports

`Values`: `muonLifetimeSeconds`, `muOverE`, `universality` and their bounds. e8p keys
`muon_lifetime_s`, `tau_mu_over_e`, `tau_e_over_mu_width`.
