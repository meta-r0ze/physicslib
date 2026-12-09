# PMElementaryParticlesDecay — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## The bridge track (reviewed 2026-12-08)

**What it is.** Every Decay `model` premise but three (neutrino energies, charged-current-only, tau
hadronic) is one question: the substrate computes a quantity, and the decay formula uses the
continuum's. The bridge shows they are equal, or bounds the difference. It has four layers; most
of the machinery already exists, in PMAction.

| Layer | In place | Missing |
|---|---|---|
| 1. Kinematics | dispersion `p² + m²` (PMAction `SpatialContinuum.light_tendsto`); torus momenta `2πc/(n+1)` and completeness (`RealSpaceFourier`); D4 reciprocal-cell weight (`D4MomentumMeasure.inverse_torus_volume`); `ℝ³` measure and polar decomposition (`PolarMeasure`, `PairShell`, `ContinuumPair`) | **state counting**: the torus sum `(1/V) Σ_p f(p)` tends to `∫ d³p/(2π)³ f(p)` (a Riemann-sum limit; nothing like it exists); **normalization**: a record has unit norm (`ModeRecord`), the amplitude uses `2E` spinors (`AmplitudeTrace.norm`), so each external state carries `1/(2E)` and the parent `1/(2m)` |
| 2. Vertices and states | Ward identities with bounded gaps (`SpinorVertex.ward_gap`, `propagator_ward`, `FiniteVertex`); contact limit and `G_F` (`ContactMatching`, `WeakMatching`); spin sums from any complete kernel basis (`AmplitudeTrace`, `SpinorCompleteness.completeness`); products are on-shell mode records (`ExternalStates.mode_record_on_ray`) | **kernel bases from the wall modes**: the decay products' wall-mode spinors are an `AmplitudeTrace.Basis` |
| 3. One loop | 4D log measure (`LoopMeasure`); leading log on the D4 substrate with cutoff bound (`LeadingLog`); finite `1/k⁶` parts with bounds (`FiniteKernel.zone_finite`); polarization remainder (`PolarizationRemainder`); regulated continuum diagrams (`RadiativeDiagrams`); `∫ F1 = π² − 25/4` (`RadiativeFactor`) | **inclusive IR cancellation on the substrate**: the torus gives an IR cutoff `2π/L` and the spacing a UV cutoff, so the photon mass can be replaced by the substrate's own regulators; the virtual and real logs must cancel in the inclusive rate, and the limit must be `F1` |
| 4. Higher order and enclosures | electron-loop dispersion with spectral bounds (`RadiativeDispersion`); first propagator moment `3/5` (`WPropagator`); log certificates (FC `LeptonScreening.log_between`) | certified integral and tail enclosures (two-loop electron loop 3.22034, W remainder, tau thresholds); the photonic two-loop part |

**Missing subsystems.** (a) Substrate state counting (layer 1), shared with every phase-space
integral in the tower (Hadrons decays, the polarization tensor). (b) The record-to-spinor
normalization map (layers 1 and 2). (c) Inclusive IR cancellation with the substrate's own
regulators (layer 3): PM-native, it replaces the photon-mass regulator. (d) A certified-quadrature
kit (layer 4): interval bounds for one-dimensional integrals and tails, generalizing the
`log_between` certificates.

**Done (2026-12-08):** B1 state counting (`PMAction.StateCounting.boxDensity_tendsto`: the torus
modes give `d³p/(2π)³`); B2 normalization (`RecordNormalization.rate_in_records`: the flux and the
daughters' `1/(2E)` undo the `2E` spinor normalization); B3 kernel bases (`NativeExternal.kernel_iff_eigen`:
the external spinors are the native wall eigenmodes; an orthonormal eigenbasis is standard linear
algebra, and the spin sum does not depend on it); B5 W truncation (`WPropagator.remainder_bounds`:
at most `12 (m/M_W)⁴`, about `3.5e-11`). B4 (a, b) the vertex on the substrate: the
combination identities hold for the substrate's propagator values (`ShiftedKernel.feynman_three`),
the shift costs `O(a²)` (`shifted_gap`), the combined kernel over the whole zone is `π²/(2Δ)` up to
`O(a² ln(1/(a²Δ)))` (`ShiftedZone.zone_shifted`, `MassiveKernel.zone_massive`), and the UV log
cancels by the loop Ward identity (`LoopWard.loop_ward`). U1 the inclusive rate is one forward
quantity: virtual and real emission are pieces of one finite norm, so the photon-mass regulator and
the Bloch-Nordsieck cancellation are not needed (PMAction `InclusiveRate.optical`). U2 phase-space
sums of continuous integrands converge (`StateCounting.phaseSpace_tendsto`). B4 (i, ii) real emission and the joint limit: above a photon cut the substrate's energies are uniformly the continuum's and the mode sums converge with the spacing tied to the torus (`RealEmission.substrate_rate_tendsto`, `StateCounting.phaseSpace_uniform`); below it the share is `O(δ²)` at every torus (`SoftRegion.soft_share_le`, from the lattice sum `inv_sum_le` and the photon floor `photon_speed`); every energy is the D₄ symbol's pole in the time direction (PMAction `D4Dispersion`); together the inclusive rate converges (`SoftRegion.joint_limit`). The tree amplitude's bounds (Lipschitz, eikonal, recoil) are mathematics. The value of the
continuum inclusive integral (`= F1`, integral `π² − 25/4`) is mathematics (`DecayPremises`).

**Open, in order** (B6 to B9 use B4's integrand):
1. **B6 The electron loop.** (a) Tails by explicit majorants (the monotone brackets are
   `Quadrature.antitone_bracket`, `monotone_bracket`); (b) the dispersive form is a theorem on the
   substrate (PMAction `SpectralForm.dispersive_rate`: weights `|⟪bᵢ, v⟫|² ≥ 0`); left: the
   substrate weights tend to `RadiativeDispersion.spectralDensity` (a pair phase-space limit, B1); (c) each pole's rate on the substrate tends to the continuum's with the pole's mass
   moving (PMAction `VertexParam.vertex_tendsto_param`, `RealEmission` with the photon floor at the
   mass); left: the substrate integrand (Dirac traces on D₄) and the tail, then the value 3.22034 is
   mathematics.
2. **B7 Photonic two loop**, from B4's integrand. Do not tune. The outer loop is `vertex_tendsto`
   with the inner loop in the numerator; the inner loop at a moving momentum is PMAction
   `VertexParam.vertex_tendsto_param`. Left: the inner loop's growth bound `c (1 + |k|)` uniform in
   the spacing, the substrate two-loop integrand (Dirac traces on D₄), then its value is
   mathematics (3.55877, van Ritbergen–Stuart).
3. **B8 Tau thresholds.** Decoupling is proved on the substrate (PMAction `Decoupling`: with the D₄
   kernel a lepton runs with the log above its mass, `lattice_light_runs`, and not below,
   `lattice_heavy_frozen`). Left: the muon's threshold piece
   (`massive_shell` from `m_μ`, in place of the continuous match at `μ`) and the massive-daughter
   corrections.
4. **B9 Muon lifetime enclosure.** In place with `H2 = 6.743` supplied
   (`MuonDecay.muonLifetimeSeconds_bounds`, 2.196980–2.196991 us). Every other factor is derived
   or mathematics. `H2 (alpha_r/pi)^2` is about `3.7e-5` of the rate, far above MuLan's `1e-6`, so
   B9 closes only with B6 (c) and B7.

Related outside Decay: PMAction's polarization continuum matching (uses B1 and B6), PMConstants'
W/Z remainder (about +0.009 in `Delta r`: vertex, box and Higgs terms, the same machinery at one
loop) and hadronic `Delta alpha` (B6 with a hadron spectral function from Hadrons).

## Channels and transitions

- **Catalogue states to records** for the rows beyond the leptons (FC `RowRecord`). The quarks are
  records only inside composites (PMHadrons `EventPassages`); the t is read on its own (FC
  `TopReserve`, `TopReading`).
- **External states.** On shell is done (`ExternalStates.mode_record_on_ray`: the products are mode
  records). The kernel bases are bridge task B3. A
  generation-changing current's Map is `G ^ n` (PMHadrons `EventPassages`; PMFlavor `ConductionRule.readout`).
- **Nearest cheaper final** (`SectorStability.NearestGap`): a least gap for the mu and tau records.
  Blocked on the neutrino energies: `ElectronThreshold.catalogueEnergy` leaves unread entries
  (neutrinos) at any nonnegative energy, and there is no E8 neutrino mass row (FC `MassHop`). With
  massless neutrinos the label-level least gap is a many-electron final (mu: `m_mu - 205 m_e`), a
  label artifact; the physical nearest final is the charged-current three-body.
- **Charged-current-only rule and neutrino thresholds.** Q/B/L alone allow the radiative final
  (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`); consume PMFlavor's
  radiative suppression result.
- **Tau hadronic channels.** Need the colour record and strong dressing.
