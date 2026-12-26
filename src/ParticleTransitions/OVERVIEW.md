# ParticleTransitions — overview

## Machinery (masses as parameters)

| Topic | Modules |
| --- | --- |
| Contact width and the `192 pi^3` | `MuonRate`, `MassScaling`, `WeakMatching`, `SpinorRateBridge`, `MuonAmplitude` |
| Massive daughter | `MassiveWidth`, `MassiveDaughterSpectrum`, `MassiveExternalAmplitude`, `MassiveMuon`, `MassivePair`, `MassiveVolume` |
| Measure | `ElectronMeasure`, `PolarMeasure`, `PhaseSpace`, `PairTransport`, `PairIsotropy`, `PairShell`, `PairSphere`, `ContinuumPair`, `PairInvariantSpectrum`, `NullBoost` |
| Radiative and W | `MuonRadiativeLog`, `RadiativeIntegrals`, `RadiativeFactor`, `WExchangeRate` |
| Survival and rate | `DecayLaw`, `MeanLife`, `RateModel`, `Widths`, `SectorStability` |
| Stability | `ElectronThreshold`: the electron record is `ThresholdStable` from the ParticleConstants rows (`e = 1 < mu, tau`, key from `leptonRowOf`) and the E8 W mass; unread entries keep any nonnegative energy |
| Transitions and channels | `MuonTransition`, `ExternalStates`, `FinalStateBridge`, `InclusiveMixing`, `ChargedRowReadout` |
| Finite spectral channel | `BetaLattice`, `LatticeSpectral`, `LeptonLattice`, `SubstrateBridge`, `ScalingObligations` |

All modules are in `ParticleTransitions.*`.

## Registry

`DecayPremises` lists every factor of the lepton widths with its slot in the six-pillar channel
(`PersistenceMechanics.Decay.DecayChannel`; the muon is `MuonDecay.muonChannel`, rate = full width) and
premise classes: G_F, masses, survival law, amplitude, measure and flux, massive phase, threshold,
charged-current restriction, lepton number, radiative series, running coupling, W propagator, tau
hadronic channel. `workList` is the open `model` premises.

## Widths

| Module | Result | Comparison |
| --- | --- | --- |
| `MuonDecay` | Muon width from registry factors only: E8 G_F, the canonical muon row, `192 pi^3` (`MuonRate.muon_rate`), the electron's phase factor (`MassiveWidth.phase`) | tree 2.18775-2.18776 us; with the arXiv:2607.02657 corrections added to the phase factor through three loops (`Δq⁽¹⁾ = −4233.75 ppm`, `Δq⁽²⁾ = +36.56 ppm` including electron mass `−0.434 ppm` and tau loop `−0.0032 ppm`, `X₃ = −18.3(1.6)`, muon loop `+0.027 ppm`; hadronic allowance model-only; orders 4-6 bounded; coupling `α_e(m_μ)`) and the W factor: central 2.1969728-2.1969821 us (midpoint 2.1969775 us), hadronic-inclusive true 2.1969731-2.1969828 us (midpoint 2.1969780 us), against MuLan 2.1969803(22) us and the paper/PDG 2.1969811(22) us (scored) |
| `MuonTransition` | Muon decay as a `E8Action.Execution.CompositeTransition`: the muon composite (ParticleConstants `RowRecord.muonComposite`, five coordinate lines) hands off to the electron and two neutrino light records at the physical tick (`muonTransition_holds`); an open channel leaves no Margin (`open_channel_no_margin`, `open_channel_not_persists`); the carry lands each product on one branch (`carry_lands_on_a_branch`), weighted by the squared transition operator (`handoffWeight`) | the carry from the charged-current operator and the channel cost are open |
| `Quadrature` | Left and right sums on a uniform grid bracket the integral of a monotone piece at any step `h` (`antitone_bracket`, `monotone_bracket`); the bracket width is `h(f(a) − f(a+hN))` | maths kit for the open one-dimensional integrals; no consumer yet |
| `RadiativeFactor` | The muon rate over the neutrino-pair mass y: tree weight F0(y) = 2(1-y)^2(1+2y), int F0 = 1; the one-loop weight is F0 - (alpha/2 pi) F1 | `F1_integral`: int F1 = pi^2 - 25/4 for the closed-form candidate (Lean). Identification with the inclusive diagrams remains `model`; numerical samples are not a certified limit |
| `TopWidth` | Two-body `t -> q W`: V-A trace with the massive polarization sum (`polarization_contraction`; at rest the three spatial polarizations, `polSum_rest`), rest-frame kinematics, `width = G m^3/(8 pi sqrt2) (1-x)^2 (1+2x)` (`width_two_body`); E8 top `vevRatio/(32 pi sqrt2) (1-g^2/2)^2 (1+g^2)` (`top_width_value`); massless daughter, mixing summed by unitarity | about 3000 electron masses (1.5 GeV); `top_width_bound` gives ParticleConstants `TopReading.TopWidthBound` |
| `TauLeptonic` | Common-parent factors cancel in the two tau daughter channels; the inter-parent ratio uses matched two-lepton running, the loop series through three loops and the first-order W factor. Each daughter has its own W factor (`w_mu_daughter`, `w_e_daughter`, from `WPropagator.w_interval`) and its own one-loop massive-daughter shift `Δ_d`; `muOverE_true` bounds the ratio for all values in those intervals; the central value sets orders 4-6 to zero, while `muOverE_true`/`universality_true` take free `c4-c6` with `\|c_n\| <= 1000` and a `1e-12` tail through the shared `LoopSeries.loopTail_bound`; `ratio_bounds` carries the common two- and three-loop terms | B_mu/B_e 0.9725-0.9730 (`muOverECorrected`; PDG 0.9762(28), about -1.2 sigma); contact ratio `muOverE` 0.9724-0.9727; Gamma(tau -> e)/Gamma(mu -> e) 1.3458-1.3461e6 (pull -0.737 to -0.658) |

## Substrate-to-continuum bridge

Every factor of the lepton widths is a substrate quantity; the bridge shows it equals the
continuum quantity the formula uses, or bounds the difference.

| Step | Result | Lean |
| --- | --- | --- |
| B1 State counting | The torus modes give `d³p/(2π)³`; phase-space sums of continuous integrands converge | E8Action `StateCounting.boxDensity_tendsto`, `phaseSpace_tendsto`, `phaseSpace_uniform` |
| B2 Normalization | The flux and the daughters' `1/(2E)` undo the `2E` spinor normalization | `RecordNormalization.rate_in_records` |
| B3 Kernel bases | The external spinors are the native wall eigenmodes; the spin sum does not depend on the basis | E8Action `NativeExternal.kernel_iff_eigen`, `SpinorCompleteness.completeness` |
| B4 Vertex | Combination identities for the substrate's propagator values; the shift costs `O(a²)`; the combined kernel over the zone is `π²/(2Δ)` up to `O(a² ln(1/(a²Δ)))`; the UV log cancels by the loop Ward identity | E8Action `ShiftedKernel.feynman_three`, `shifted_gap`, `ShiftedZone.zone_shifted`, `MassiveKernel.zone_massive`, `LoopWard.loop_ward` |
| B4 Real emission | Above a photon cut the energies are uniformly the continuum's; below it the share is `O(δ²)`; every energy is the D₄ symbol's pole in time; the inclusive rate converges | E8Action `RealEmission.substrate_rate_tendsto`, `SoftRegion.soft_share_le`, `joint_limit`, `D4Dispersion` |
| U1 Inclusive rate | Virtual and real emission are pieces of one finite norm: no photon-mass regulator | E8Action `InclusiveRate.optical` |
| B5 W factor | The squared propagator beyond first order is at most `12 (m/M_W)⁴`; for any normalized spectrum the transverse factor lies in `[1 + 2ε m₁, 1 + 2ε m₁ + 12ε²]`; with the massive-electron moment and the longitudinal term (mathematics values) the true factor lies in `(1.00000105, 1.0000011)` and the lifetime enclosure holds | `WPropagator.remainder_bounds`, `transverse_bounds`; `MuonDecay.w_application`, `muonLifetime_true` |
| B6, B7 Two loops | Reisz's power-counting theorem (cited mathematics) with its conditions proved for the D₄ propagator and the fermion line; subdivergences subtracted by the exact Ward identity; values are mathematics | E8Action `ZoneReduction.reisz_conditions`; ParticleSubstrate `RootFermion.fixed_no_doubler`, `RootPropagator`, `RootVertex.fixed_ward_gap` |
| B8 Running | Decoupling on the substrate; the threshold leaves only a constant, the scheme conversion | E8Action `Decoupling` |
| B9 Enclosure | The lifetime enclosure rests on derived factors and mathematics, except the open model items (TODO) | `MuonDecay.muonLifetimeSeconds_bounds` |

The fermion line is the aligned-root line (ParticleSubstrate `WilsonRoots.hamiltonian` at
`FixedWalk.fixedRates`). The continuum one-loop inclusive integral equals F1 (`F1_integral`:
`π² − 25/4`); that value and the two-loop values are mathematics (`DecayPremises`).
The central muon lifetime enclosure midpoint is `2.1969775 us`; the hadronic-inclusive true
midpoint is `2.1969780 us`, about `-1.1` sigma against MuLan and `-1.4` sigma against the
paper/PDG average. Because `τ ∝ G_F⁻²`, the true midpoint implies
`(τ_E8/τ_meas)^{1/2} - 1 = -0.72 ppm` (interval `-1.82` to `+0.39 ppm`), within the paper's
`5.1 ppm` G_F uncertainty. The enclosure width is set by the E8 G_F and muon-row bounds.

## Exports

`Values`: `muonLifetimeSeconds`, `muOverE`, `muOverECorrected`, `universality` and their bounds. e8p keys
`muon_lifetime_s`, `tau_mu_over_e`, `tau_e_over_mu_width`.
