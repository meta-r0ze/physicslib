# PMElementaryParticlesDecay — overview

## Machinery (masses as parameters)

| Topic | Modules |
| --- | --- |
| Contact width and the `192 pi^3` | `MuonRate`, `MassScaling`, `WeakMatching`, `SpinorRateBridge`, `MuonAmplitude` |
| Massive daughter | `MassiveWidth`, `MassiveDaughterSpectrum`, `MassiveExternalAmplitude`, `MassiveMuon`, `MassivePair`, `MassiveVolume` |
| Measure | `ElectronMeasure`, `PolarMeasure`, `PhaseSpace`, `PairTransport`, `PairIsotropy`, `PairShell`, `PairSphere`, `ContinuumPair`, `PairInvariantSpectrum`, `NullBoost` |
| Radiative and W | `MuonRadiativeLog`, `RadiativeIntegrals`, `RadiativeFactor`, `WExchangeRate` |
| Survival and rate | `DecayLaw`, `MeanLife`, `RateModel`, `Widths`, `SectorStability` |
| Stability | `ElectronThreshold`: the electron record is `ThresholdStable` from the FC rows (`e = 1 < mu, tau`, key from `leptonRowOf`) and the E8 W mass; unread entries keep any nonnegative energy |
| Transitions and channels | `MuonTransition`, `ExternalStates`, `FinalStateBridge`, `InclusiveMixing`, `ChargedRowReadout` |
| Finite spectral channel | `BetaLattice`, `LatticeSpectral`, `LeptonLattice`, `SubstrateBridge`, `ScalingObligations` |

All modules are in `PMElementaryParticlesDecay.*`.

## Registry

`DecayPremises` lists every factor of the lepton widths with its slot in the six-pillar channel
(`PersistenceMechanics.Decay.DecayChannel`; the muon is `MuonDecay.muonChannel`, rate = full width) and
premise classes: G_F, masses, survival law, amplitude, measure and flux, massive phase, threshold,
charged-current restriction, lepton number, radiative series, running coupling, W propagator, tau
hadronic channel. `workList` is the open `model` premises.

## Widths

| Module | Result | Comparison |
| --- | --- | --- |
| `MuonDecay` | Muon width from registry factors only: E8 G_F, the canonical muon row, `192 pi^3` (`MuonRate.muon_rate`), the electron's phase factor (`MassiveWidth.phase`) | tree 2.18775-2.18776 us; with the radiative factor to two loops and the W propagator: 2.196980-2.196991 us against MuLan 2.1969811(22) us (scored) |
| `MuonTransition` | Muon decay as a `PMAction.Execution.CompositeTransition`: the muon composite (FC `RowRecord.muonComposite`, five coordinate lines) hands off to the electron and two neutrino light records at the physical tick (`muonTransition_holds`); an open channel leaves no Margin (`open_channel_no_margin`, `open_channel_not_persists`); the carry lands each product on one branch (`carry_lands_on_a_branch`), weighted by the squared transition operator (`handoffWeight`) | the carry from the charged-current operator and the channel cost are open |
| `RadiativeFactor` | The muon rate over the neutrino-pair mass y: tree weight F0(y) = 2(1-y)^2(1+2y), int F0 = 1; the one-loop weight is F0 - (alpha/2 pi) F1 | `F1_integral`: int F1 = pi^2 - 25/4 for the closed-form candidate (Lean). Identification with the inclusive diagrams remains `model`; numerical samples are not a certified limit |
| `TopWidth` | Two-body `t -> q W`: V-A trace with the massive polarization sum (`polarization_contraction`; at rest the three spatial polarizations, `polSum_rest`), rest-frame kinematics, `width = G m^3/(8 pi sqrt2) (1-x)^2 (1+2x)` (`width_two_body`); E8 top `vevRatio/(32 pi sqrt2) (1-g^2/2)^2 (1+g^2)` (`top_width_value`); massless daughter, mixing summed by unitarity | about 3000 electron masses (1.5 GeV); `top_width_bound` gives FC `TopReading.TopWidthBound` |
| `TauLeptonic` | Common-parent factors cancel in the two tau daughter channels; the inter-parent ratio includes matched two-lepton running at common one-loop order and the first-order W factor | B_mu/B_e 0.9724-0.9727 (PDG 0.9762(28), -1.3 sigma); Gamma(tau -> e)/Gamma(mu -> e) 1.3458-1.3461e6 (pull -0.737 to -0.657); threshold matching and daughter-independent application named |

## Radiative-factor proof status

| Piece | Proved | Open |
| --- | --- | --- |
| Closed-form F1 | `RadiativeFactor.F1_integral` | Equality to the regulated inclusive diagram sum |
| Regulated muon self-energy | `RadiativeIntegrals.muonSelfEnergyDenominator_pos`, `muonSelfEnergyKernel_eq`, `muonSelfEnergyKernel_continuousOn`, `muonSelfEnergyKernel_intervalIntegrable`; `muonSelfEnergy_local_integral` = 1 | Full integral evaluation and combination with the vertex and real photon |
| Vertex, electron self-energy, real photon | `RadiativeDiagrams` defines the trace kernels and regulated rates; `vertexDenominator_pos`, `electron_half_log`; existing `softAngular_average` | Kernel/measure/UV identification, endpoint convergence, inclusive log cancellation and regulator limit |
| W propagator | `WPropagator.coefficient`, `integrated_first_order`: 3/5 from the W-recoil moment; exact `squared_remainder` | Integrated truncation, massive-daughter and longitudinal corrections |
| Two loops | `Quadrature` (left/right-sum brackets for monotone pieces at any step), `RadiativeDispersion`: integral functional, spectral bound 0 <= rho <= 3/2, conditional convergence and running-scheme conversion | Actual massive-rate envelope and certified coefficient; photonic and muon-loop constants remain supplied |
| Tau radiative/W update | `TauLeptonic.universality_bounds`, `common_parent_cancels` | Threshold running and daughter-dependent corrections named |

The F1 identification is included in `DecayPremises.workList` as `model`.
The tau inter-parent ratio now includes common one-loop running and the first-order W correction.
The muon lifetime is unchanged: its enclosure contains the MuLan central value; e8p
reports the enclosure midpoint at +2.00 sigma, so an inside-one-sigma claim does not follow.
The new symbolic diagram and dispersive integrals do not replace the scored H2 input.

## Exports

`Values`: `muonLifetimeSeconds`, `muOverE`, `universality` and their bounds. e8p keys
`muon_lifetime_s`, `tau_mu_over_e`, `tau_e_over_mu_width`.
