# PMAtoms — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

- **Nuclear spin.** Compute the directional pion term on a coupled nuclear wave, keep the charged and neutral ranges separate and derive any short-range contribution. Determine whether the triplet binds and the singlet does not. Test the resulting symmetry energy in `IsospinLedger`.

- Derive whole Toll and Margin counts and the shared-link residual from the nucleus and atom configurations (`LevelBudget.footprint`).

**Open.** The bulk: with both isospin terms present the stable-line masses are `≈ 110 m_e`
heavy on average, because `certifiedMass`'s bulk terms (and the alpha-cluster binding) already
carry the average symmetry cost along the line. A full-chart ledger needs the bulk re-derived
with the isospin terms present; the occupancy ledger's symmetric filling energy has no E8 link
potential to pair with (`IsospinLedger` docstring). Until then the valley (which `(Z, N)` are
stable, `NuclearRegime`/`PersistenceSelection`) is a comparison, not a result.

- Derive the universal alpha width. The current E8 width is frontier-local: the `(43/8)Z/√Q−84`
  cost leaves U-235 as the outlier, and the `cKf` absolute scale is about `10¹⁵` too long. The
  missing input is a Q-dependent preformation or a regime-dependent barrier coefficient. Compare
  in `OVERVIEW.md` §Comparison.
- Derive the odd-A alpha hindrance scale. The two-level mixing `σχ/(χ·gap+1)` fixes U-235 and
  Pu-239, but the Nilsson level scheme and the scale are candidates.
- Derive the fragment overlap for α/fission hindrance, using the composite configuration required
  by `HadronTransitions.Emission`. Compare the odd-A α cases in `OVERVIEW.md` §Comparison.
- Derive the fragment-resolved fission barrier and collective inertia. The one-shot yield scale
  `Δ²/(D+σ)` is a candidate, not a universal law; the superheavy No/Rf entries need a nonlinear
  barrier.
- Derive `β·c0` for the finite spectral beta fraction. The fraction is not a lifetime.
- Derive a channel rule for the `41/43` phase margin, and test the E8 tick on a second
  clock-sensitive decay.
- Replace the amplitude ledger with species-specific spinors.
- Derive the charge coefficient from the uncalibrated lattice Green function. The mirror data
  give `k ≈ 1.30 m_e`; the present `c·3/5 = 0.754` is too small, and `c = πD/(2σ) = 1.257` is
  within 3.5%.
- Re-derive or remove the typed `σ/ν` asymmetry. The `A ≥ 11` mirror data do not support it; a
  two-parameter fit gives it a negative coefficient.
- Derive the residual offset left after whole alpha closures: `≈ −5 m_e` for `A < 70` and
  `≈ −12 m_e` for Sn–Pb. Candidates: the linear isospin suppression of alphas, and the
  identified weights. Derive, do not fit.
- **Hydrogen from the lattice.** Derive the continuum radial kinetic operator and normalized point potential from the charged records and lattice kernel, including the origin condition. Bound the lattice error. Treat orbital angular momentum, spin and proton recoil separately.
- Derive screening and the electron fill order used by the atomic configurations.
- Keep continuum comparisons until each E8 replacement has a numerical counterpart. Mark
  candidate modules experimental and keep the measured residuals in `OVERVIEW.md` §Comparison.
- The alpha attempt is the parallel-channel rule (`AlphaClockComparison.alphaAttempt_parallel`); the nested convention is serial gating. Open: derive that the `⌊min(Z,N)/2⌋` alpha channels share no gate.


## Six-pillar necessity: execution bridges still open

Each row closes in one of three layers (E8Action OVERVIEW, "Execution"): a record (the object's own execution as a six-pillar `PillarNecessity.Model`,
`PersistenceMechanics.Execution.AdmittedExecution`, `ModeRecord`), an interface between a composite and its
parts (Paper III's three nested rules: overhead within capacity, encoding relative to a reference,
transfer within reserve), or a transition (`PersistenceMechanics.Execution.TransitionExecution`). The audit
found no complete instance in the modules below. These are missing mechanisms to derive, not
additional premises or changes to numerical values.

Layers: `DecayInstantiation` is transitions (`TransitionExecution`; Decay `MuonTransition` is the first instance); `ShellSystem`, `System` and `SystemTower` are composites (interface: the nucleus–electron binding's overhead, encoding and transfer). The composites are in place (2026-12-10): `NucleusInterface.nucleus` (A nucleon records) and `AtomInterface.atom` (the nucleus record and Z electrons; hydrogen is Z = 1). OVERVIEW, "The nucleus and the atom as three nested systems", names their subsystems (N1–N3, A1–A3) and places the existing terms. Open, one at a time:

- **Nucleus overhead and capacity (N1), from the pillars (2026-12-11).** The binding is the
  composite's overhead, paid from the parts' slack plus the interface's own capacity
  (`CompositeExecution.Persists`). Data, binding phase per nucleon `B/(AΔ)`: 0.05 (d), 0.13 (H-3),
  0.32 (He-4), 0.35 (C-12), 0.39 (Ca-40), 0.40 rad per tick (Fe–Ni), 0.35 (U-238); far inside one
  line, so every nucleus is in the contact regime. The peak at Fe–Ni is not a bulk saturation: it
  is the balance of surface and charge costs. The bulk (infinite-matter) binding, read from the
  standard volume coefficient as a hint, is about 0.72 rad per nucleon.
  Candidate source tested: the nucleon's unfilled line. A nucleon holds 14 whole lines against
  overhead `Δ` (`NucleonInterface.nucleon_binding_capacity`), spare `14π − Δ = 0.982` rad per tick;
  minus its quark demands (ParticleConstants `upRow = D`, `downRow = 4π − D`; `θ = m/Δ`): proton 0.597, neutron
  0.491, mean 0.544. That is below the bulk 0.72, so the unfilled line alone cannot pay the bulk
  binding. Open: the source of the rest (a bound nucleon's lines may change; the interface's own
  capacity; the two parts of a link), then the surface deficit (`NuclearPacking3D` open links) and
  the charge decline (N3). The old link weights and `3/5` sphere factor (`TwoLedger`) are not used.
- **Nucleus boundary (N3).** Derive the charge coefficient as the field's cost through a matched boundary (`matched_admissible`, `FluxShells.persisting_source_no_floor`); see the charge-coefficient item above.
- **Helium's two electrons (A1, A3).** The shared shell: the second electron's binding with the first electron's screening, through `atom` at `Z = 2`.
- **The general `ShellSystem`** as `atom` with the shell subsystem (A1) instantiated.

| System | Existing object | Open mechanism |
| --- | --- | --- |
| `DecayInstantiation` | `betaDecayChannel`, `alphaDecayChannel`, `fissionDecayChannel`: rate-preserving template assignments. Toll holds the attempt flux `1/Delta` here; the canonical Toll is `c0` (`DecayChannel`), so the flux belongs with Capacity. | Map: overlap/hindrance factors are not a corrected drifting record. Margin: yield weights are not distance to a non-viable set. Capacity, Protocol, Toll and Governor also require execution mechanisms, not their named scalar slots. |
| `ShellSystem` | `orbital_capacity`, `protocol_deterministic`, shell/emission/background identities. | Margin: background coefficient is not a robust viable distance. Map: shell boundary is not reference-relative record correction. Ordered orbitals do not give Protocol reading; resource, duration-floor and feedback evolutions remain open. |
| `System` | Unified level, mass, charge and binding dispatch. | Map and Margin: no record/reference dynamics or admitted viable set. The static sum type supplies no reserve, replica, duration-floor or feedback execution. |
| `SystemTower` | `LevelBudget`, footprints and additive binding-budget identities. | Capacity: no reserve/intake/demand trajectory. Supplied binding amounts do not establish Margin, corrected-record Map, Protocol reading, duration-floor Toll or feedback Governor. |

## The test of a held record

- **The test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. In `NucleusInterface`, `AtomInterface` and `HydrogenInterface` a record is an argument and is not built. Build it, or say what is missing.

## Remaining library split

**Before AtomAction:** how close two nucleons can get and how many neighbours one can have. This is "Two nucleons that overlap" in the [HadronTransfer TODO](../HadronTransfer/TODO.md). Moving modules does not answer it.

Each row names the intended primary owner. Split mixed modules at that boundary before moving them. [AtomSubstrate](../AtomSubstrate/OVERVIEW.md) supplies the counts.

| PMAtoms module | Destination | What still needs separating or justifying |
| --- | --- | --- |
| `AlphaClockComparison` | AtomTransitions | Resolve or retain the alpha channel, mixing and clock assumptions. |
| `AlphaConfiguration` | AtomTransitions | Resolve or retain the alpha channel, mixing and clock assumptions. |
| `AlphaFinite` | AtomTransitions | Resolve or retain the alpha channel, mixing and clock assumptions. |
| `AlphaHindrance` | AtomTransitions | Resolve or retain the alpha channel, mixing and clock assumptions. |
| `AlphaPersistence` | AtomTransitions | Resolve or retain the alpha channel, mixing and clock assumptions. |
| `AtomInterface` | AtomAction | Composite updates require supplied parts, binding and reserve. |
| `Aufbau` | AtomAction | Period structure uses the supplied filling order. |
| `BetaDecay` | AtomTransitions | Separate conserved counts from mass thresholds and rates. |
| `CertifiedEnclosure` | AtomConstants | Bounds require the complete numerical ledger. |
| `CertifiedNumerics` | AtomConstants | Bounds require the complete numerical ledger. |
| `ClockHierarchy` | AtomTransitions | Attempt clocks and hazards require a time reading. |
| `CollectiveE8` | AtomTransitions | Collective rates use a supplied barrier or attempt scale. |
| `CollectiveFinite` | AtomTransitions | Collective rates use a supplied barrier or attempt scale. |
| `CollectiveRate` | AtomTransitions | Collective rates use a supplied barrier or attempt scale. |
| `CollectiveRegime` | AtomConstants | Regime choices enter static mass comparisons. |
| `CollectiveWaveBridge` | AtomTransitions | Connect outgoing modes to channel measures and rates. |
| `DecayInstantiation` | AtomTransitions | Decay cohorts need a payload, admissibility and selection rule. |
| `E8AtomValues` | AtomConstants | Reassemble exports after the component ledgers move. Split rate exports out. |
| `ElectronCloud` | AtomConstants | Read energies and lengths from the held wave and fill model. |
| `FermiFunction` | AtomTransfer | Outgoing electron transfer uses a Coulomb wave. |
| `FissionAsymmetry` | AtomTransitions | Fragment selection and yields depend on barriers or shell preferences. |
| `FissionFinite` | AtomTransitions | Fragment selection and yields depend on barriers or shell preferences. |
| `FissionFissility` | AtomTransitions | Fragment selection and yields depend on barriers or shell preferences. |
| `FissionSurface` | AtomTransitions | Fragment selection and yields depend on barriers or shell preferences. |
| `FissionYield` | AtomTransitions | Fragment selection and yields depend on barriers or shell preferences. |
| `FragmentOverlap` | AtomTransfer | Fragment coupling needs the overlap model. |
| `HeldHydrogen` | AtomAction | State the continuum pull and separate the priced spectrum. |
| `HundRule` | AtomConstants | Closures and multiplicities depend on spacing or occupation choices. |
| `Hydrogen` | AtomConstants | Read energies and lengths from the held wave and fill model. |
| `HydrogenInterface` | AtomAction | Composite updates require supplied parts, binding and reserve. |
| `Hyperfine` | AtomConstants | Contact splitting needs the spin coupling. |
| `Invariants` | AtomConstants | Identify which weights are supplied and which follow from operations. |
| `IsospinLedger` | AtomConstants | Binding assumes pair weights or an occupation rule. |
| `LatticeCharge` | AtomConstants | Charge prices require a geometry, kernel and normalization. |
| `LatticeCharge3` | AtomConstants | Charge prices require a geometry, kernel and normalization. |
| `LatticeCharge3Energy` | AtomConstants | Charge prices require a geometry, kernel and normalization. |
| `LatticeGreen` | AtomTransfer | Specify the boundary for propagation of the pull. |
| `LinkModes` | AtomAction | The overlap operator is a model for occupied links. |
| `LinkWeights` | AtomConstants | Identify which weights are supplied and which follow from operations. |
| `ListCohorts` | AtomTransitions | Decay cohorts need a payload, admissibility and selection rule. |
| `NuclearBinding` | AtomConstants | Binding assumes pair weights or an occupation rule. |
| `NuclearCharge` | AtomConstants | Charge prices require a geometry, kernel and normalization. |
| `NuclearCoordination` | AtomAction | Justify or isolate the chosen link geometry and coordination. |
| `NuclearDecay` | AtomTransitions | Separate conserved counts from mass thresholds and rates. |
| `NuclearDeformation` | AtomConstants | Regime choices enter static mass comparisons. |
| `NuclearExitWaveBridge` | AtomTransitions | Connect outgoing modes to channel measures and rates. |
| `NuclearFolding` | AtomConstants | Charge prices require a geometry, kernel and normalization. |
| `NuclearGraph` | AtomAction | Separate the proposed degree bound from weighted sums for AtomConstants. |
| `NuclearLedger` | AtomConstants | Mass dispatch depends on binding and domain choices. |
| `NuclearLine` | AtomAction | Justify or isolate the chosen link geometry and coordination. |
| `NuclearMass` | AtomConstants | Mass dispatch depends on binding and domain choices. |
| `NuclearOccupancy` | AtomAction | Occupancy and restoration depend on a chosen shell ladder. |
| `NuclearPacking3D` | AtomAction | Justify or isolate the chosen link geometry and coordination. |
| `NuclearRateUnit` | AtomTransitions | Attempt clocks and hazards require a time reading. |
| `NuclearRegime` | AtomConstants | Regime choices enter static mass comparisons. |
| `NuclearSelection` | AtomAction | Selection takes a cost and an allowed set. |
| `NuclearShells` | AtomConstants | Closures and multiplicities depend on spacing or occupation choices. |
| `Nucleus` | AtomAction | Selection takes a cost and an allowed set. |
| `NucleusInterface` | AtomAction | Composite updates require supplied parts, binding and reserve. |
| `PeriodicTable` | AtomAction | Period structure uses the supplied filling order. |
| `PersistenceComplex` | AtomAction | Justify or isolate the chosen link geometry and coordination. |
| `PersistenceRate` | AtomTransitions | Attempt clocks and hazards require a time reading. |
| `PersistenceSelection` | AtomAction | Selection takes a cost and an allowed set. |
| `ProtocolCandidates` | AtomTransitions | Decay cohorts need a payload, admissibility and selection rule. |
| `ShellGaps` | AtomConstants | Closures and multiplicities depend on spacing or occupation choices. |
| `ShellMass` | AtomConstants | Mass dispatch depends on binding and domain choices. |
| `ShellSystem` | AtomAction | Occupancy and restoration depend on a chosen shell ladder. |
| `SingleParticle` | AtomAction | Separate orbital ordering from the proposed energy operator. |
| `SpectralDecoherenceInstances` | AtomTransitions | Connect outgoing modes to channel measures and rates. |
| `SpectralMeasure` | AtomTransitions | Connect outgoing modes to channel measures and rates. |
| `SpectralWaveBridge` | AtomTransitions | Connect outgoing modes to channel measures and rates. |
| `System` | AtomConstants | Reassemble exports after the component ledgers move. Split rate exports out. |
| `SystemTower` | AtomAction | Separate the level budgets from mass dispatch. |
| `TransitionSelection` | AtomTransitions | Decay cohorts need a payload, admissibility and selection rule. |
| `TwoLedger` | AtomConstants | Identify which weights are supplied and which follow from operations. |
| `Values` | AtomConstants | Reassemble exports after the component ledgers move. Split rate exports out. |
