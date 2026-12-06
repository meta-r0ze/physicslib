# PMAction — open work

## Major

- **Admission (shared with PMKAutomaton and PMElementaryParticles).** Four items ask the same thing:
  tie an abstract operator to an admitted, occupied, persisting configuration. Survey and a shared
  definition: see Admission below.
  - Native admission: instantiate the root-kernel envelope with physical invariant features, the
    clock/reference symmetry representation and a required occupied configuration
    (`GeneratorConstraints.Data`, `Admissible`; downstream `GeneratorConstraintBoundary`).
  - Wall and wire inputs: derive the detuning, carrier transfers and paid flag schedule that enter
    `DetunedWire.detunedWireOperator` and `TollAmplitude.weightedFlagCost` for a specific persistent
    configuration. Establish the physical generator/mode identification with `WallExchange.H2`:
    `WallRest.directed_generator` proves the conditional scaled Hamiltonian identity, but downstream KA
    `WallBridge.directed_not_root_seed` proves the existing odd root-seed obstruction. Derive the
    beta-event execution and calibration before reading its attempt probability as classical turn
    workload.
  - Amplitude spectrum link: relate the downstream Wilson-root additive Hamiltonian to an admitted
    finite ordered tick and occupied sector. Supply its Economy/flavour-to-wall/address intertwiner and
    downstream charge readout before using the cyclic zero mode as a physical reference or particle
    identification.
  - Occupied program accounting: derive the recurring visits, physical resources and local valuations
    for `CommonResponse.bookedCapacity` from an admitted generic execution.
- **Complex amplitude.** Derive the complex amplitude structure from substrate persistence instead of
  entering it as a modelling premise; the finite gauge measure has site-reflection positivity. Blocker:
  no selection principle fixes the complex structure, and the MassGap branch covers only the
  distinction substrate, not a continuum relativistic gauge theory (see
  [MassGap/README.md](MassGap/README.md)). The Lorentzian signature is the Substrate premise
  `SignaturePostulate` (PMSubstrate TODO); Action inherits it.

## Minor

- **Cutoff remainder, outer zone.** `FiniteKernel.shell_finite` bounds the finite one-loop kernel in
  the ball `a^2|k|^2 <= 6`. Open: the continuum tail `|k| > M` (`pi^2 a^2/6` at the edge) and the
  lattice's outer zone `a^2|k|^2 > 6` (a lower bound on `LeadingLog.symbol` away from the origin: the
  photon kernel has no doublers; on the zone `Sum_r (1 - cos r.x) = 2 (12 + Sum c_i^2 - (Sum c_i)^2)`
  with `c_i = cos x_i`, zero only at the origin). Both are `O(a^2)`.
- **Polarization continuum matching.** Compare the normalized primitive-period response tensor
  (`PrimitivePolarization`) with the continuum shell through its transverse large-volume and regulator
  limits. Sharpen the lattice remainder bound enough to compare it with
  `tools/lattice_polarization_check.py` at fixed spacing.
- **Further field limits.** Establish joint-limit and operator-domain control for the integrated gauge
  Hessian, mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.
- **Carrier spectrum and radius certificate.** Certify the lowest positive level of the full
  216-dimensional operator and the spin-up rms radius in Lean. The existing exact subspace and radius
  calculations are in `tools/carrier_mode_exact.py` and `tools/carrier_rms_certificate.py`.

## Admission (survey 2026-12-06)

About 30 items in ten TODOs ask for an "admitted", "occupied" or "executed" object. They are one
missing piece: no system in the tower has a complete instance of
`PersistenceMechanics.PillarNecessity.Model` built from its own substrate execution, with `Persists`
proved (the PersistenceMechanics TODO already records this for `DecayChannel`). Each item is a
field of that instance for one object.

| Object | Items (library) | Model fields they supply |
| --- | --- | --- |
| Vacuum cell | phase-account footprints and cell ledgers (Substrate); `CommonResponse.bookedCapacity` (Action); scalar-interface reserve and service rates (Constants) | Capacity (intake, demand), Toll floor |
| Fermion mode | on-site coin and occupied mode, `TypedModes`, carrier/spin/address intertwiner, rest-mode preparation, maintained reflector, covariant vacuum (KAutomaton); native admission, wall and wire inputs, Wilson-root Hamiltonian link (Action); sixteen-channel content, mode admission, scalar Higgs mode (EP) | trace (tick update on lattice states), Protocol (two-wall exchange), Governor (unitary norm), Map (held reference) |
| Colour record | colour-record evolution and isolated-colour failure (KAutomaton); isolated colour non-singlets (EP); "colour record has no owned boundary" (FC) | Map and Margin: no viable set for an isolated non-singlet |
| Currents and decays | Q/B/L at vertices (EP); external states and currents (Decay); charged-current contract (Flavor); typed-sector admission for decay (KAutomaton); `DecayChannel` (PersistenceMechanics) | the transition between two admitted instances |
| Composites | occupied proton and neutron cones (Hadrons); `System` (Atoms) | an instance whose components are admitted instances |

Plan:
1. One interface, here in PMAction (the lowest library with substrate dynamics): an admitted
   execution is a lattice state type, a tick update, an occupied initial state and a projection to
   `PillarNecessity.State` whose trace meets the `Model` step equations; it owes `Persists`.
   Done: `PMAction.AdmittedExecution` with `six_pillars`, `trace_viable` (module `PMAction.AdmittedExecution`).
2. A first complete instance, chosen as the simplest persisting object: the reference-generation
   charged record at rest (`MassHop.rest_on_time_steps`: a pure time step, every branch closing
   within the tick, no long branch). Field readings and their sources:

   | Field | Reading | Source | Status |
   | --- | --- | --- | --- |
   | state, tick, start | the record's packet under one link firing per tick; start on a rest packet | `MassHop.packets`, `isTimeStep`; `PMAction.MassCurrency.energy_events` | in place |
   | Toll: `tollFloor` | one tick: the update is discrete | the tick count | forced |
   | Governor: `gain`, `feedback` | the amplitude norm; the update is unitary, so gain 1 | `UnitaryPillars.feedback_governor`, `gain_exactly_one`; the update's factors are unitary (`PMAction.Admission.direction_admitted`, `coin_admitted`) | forced |
   | Capacity: `intake`, `demand` | the rest eigenphase per tick, demanded and supplied by the update | `RestExecution.mode_phase_advance`, `OccupancyCost.massEvents` | in place |
   | Map: `reference`, `drift`, `mapGain` | the held reference phase; drift the phase per tick; restored every refresh | `OccupancyCost` unit; `RegulatoryLabels.restores_iff` (TierPersistence) | in place as readings |
   | Margin: `position`, `viable`, `radius` | displacement from the rest site in link units; viable the open half-link cell | `RestExecution.nearest_site` | in place |
   | Protocol: `first`, `second`, `exchange`, drives | the two walls (chiral components) of the wall block; drives their phases per tick (the detuning); exchange the wall coupling | `NativeExternal.wall_block`; wall exchange | open: this is "wall and wire inputs" above |

   In place (`PMAction.RestExecution`): Toll, Governor, Map, Margin (`nearest_site`) and Capacity
   (the update advances its eigenmode by its eigenphase per tick, `mode_phase_advance`, so intake =
   demand = theta; the electron's theta is 1/Delta, `electron_phase`) read; Protocol as the input
   `WallInputs`. `restExecution_persists`, `restExecution_six_pillars`. Open: the wall exchange
   ("wall and wire inputs" above).
   Wall exchange, numerical look (2026-12-06, two-wall `DomainWallSpectrum.H` at k = 0, beta
   off-diagonal, Gamma = diag(1,1,-1,-1)): with no detuning the zero modes sit on one wall each,
   wall 1 Gamma = +1, wall 2 Gamma = -1, both at energy 0. With detuning delta the light modes
   (+-0.083 at delta = 0.3) are equal mixtures of the two walls with locked relative phase. So at
   rest the two walls have equal drives and the exchange is the detuning (the mass): the rest record
   lies outside `PillarNecessity`'s class (it needs unequal drives), Protocol is present but not
   forced. Moving (k != 0) the walls' chiral drives are opposite (K(k) on opposite chirality), so a
   moving massive record needs the exchange. In Lean (`PMAction.WallDrives`): `rest_zero_modes` (one
   zero mode per wall at rest, equal energy), `opposite_drives` (a momentum term anticommuting with
   beta has opposite expectations on a vector and its beta partner), `partner_chirality`. `PMAction.MovingRecord`:
   the record is the unitary two-wall generator `[[eps, m], [m, -eps]]` with drives `+-<u, K u>` and
   exchange the light mass `m = delta^2/y` (`WallSeesaw`); moving without the exchange the walls wind
   apart (`moving_without_exchange_winds`), at rest nothing winds (`rest_without_exchange_locked`),
   with the exchange every eigenmode is coherent (`moving_with_exchange_coherent`). So the Protocol
   source is the mass, and Protocol is forced exactly in motion. Open: carry this into the scalar
   `PillarNecessity.Model` (`WallInputs` from `eps` and `m`; the scalar model's exchange is a
   dissipative average, the substrate's is unitary, so the bridge is `UnitaryPillars`, not a
   number), and the light-mass identification (`WallSeesaw`: leading order in `delta/y`). Then the substrate
   state (packet and wall amplitudes) in place of the tick count, and the lepton identification
   (rest packet, `MassHop.rest_on_time_steps`) in PMFermionConstants.
3. Then the other rows, each as an instance or a transition between instances. Most items above
   become one field each.
