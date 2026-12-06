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
missing piece: a complete instance of `PersistenceMechanics.PillarNecessity.Model` built from the
object's own substrate execution, with `Persists` proved. Shapes: `AdmittedExecution`,
`CompositeExecution`, `TransitionExecution`; record instances: `ModeRecord` (`RestProtocol.restRecord`,
`MovingRecord.lightRecord`). Each item below is a field of an instance for one object.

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
   | Capacity: `intake`, `demand` | the rest eigenphase per tick, demanded and supplied by the update | `ModeRecord.modeUpdate_mode`, `OccupancyCost.massEvents` | in place |
   | Map: `reference`, `drift`, `mapGain` | the held reference phase; drift the phase per tick; restored every refresh | `OccupancyCost` unit; `RegulatoryLabels.restores_iff` (TierPersistence) | in place as readings |
   | Margin: `position`, `viable`, `radius` | displacement from the rest site in link units; viable the open half-link cell | `RestExecution.nearest_site` | in place |
   | Protocol: `UnitaryProtocol` (drives `a`, `b`, coupling `J`, flow) | the two walls (chiral components) of the wall block; drives their phases (the detuning); coupling the wall exchange | `NativeExternal.wall_block`; moving: `MovingRecord.movingProtocol`; rest: `RestProtocol.actualRestProtocol` | in place |

   In place (`PMAction.RestExecution`): Toll, Governor, Map, Margin (`nearest_site`) and Capacity
   (the update advances its eigenmode by its eigenphase per tick, `ModeRecord.modeUpdate_mode`; the electron's theta is 1/Delta, `electron_phase`) read; Protocol as a coherent
   `UnitaryProtocol` input. `restExecution_persists`, `restExecution_six_pillars`.
   KA (above this library): `SectorPillarsCPG` reads Capacity (line intake `pi * Delta` per refresh
   against the principal rest phase) and `SectorToll` reads Toll (`discrete_toll`); `RestExecution`
   uses the same Capacity reading. The rest Hamiltonian's wall facts and the split-update Governor
   live in `RestProtocol`. New here: the `AdmittedExecution` interface (trace equal to the
   reading), the instance, Margin (`nearest_site`), and motion (`WallDrives`, `MovingRecord`: opposite
   chiral drives, exchange the light mass `m`, a singular value of
   `ReferenceWallFactorization`'s light block). Protocol is a slot in
   `PillarNecessity.Model E P` (`ProtocolReading`); a unitary execution uses
   `UnitaryPillars.UnitaryProtocol` (coherent forces `J != 0`); the moving record is one
   (`MovingRecord.movingProtocol`, coherent iff `m != 0`). Rest: `RestProtocol` (scalar pair inside
   `ReferenceDetuning.Hw d 0`; `rest_record_persists`, `rest_record_six_pillars`). Substrate state:
   `RestProtocol.restRecord` (clock and occupied amplitude; feedback the conserved norm). The tick is
   the full update `exp(-i tau Hw d 0)` (`ModeRecord.modeUpdate_mode`: on the mode, phase `E tau`). `Hw d 0` has
   spectrum `+-sqrt(d^2+1)` and `0`, so `restMode` is the gapped branch. The light record is
   `MovingRecord.lightRecord`: the light block `[[epsilon, m], [m, -epsilon]]` in motion (at rest both
   drives are `0` and Protocol is not forced; accepted: the light record's Protocol is the moving
   case), eigenphase `sqrt(epsilon^2 + m^2) tau`, six pillars (`lightRecord_six_pillars`). Light mass per
   generation: `m_g` is a singular value of the wire `M = diag kappa_R (delta + cyc kappa_O)`
   (`DetunedWire`, `ReferenceWallFactorization`). At the economy-selected flip `delta^3 = -prod kappa_O`
   one singular value is exactly zero (`OtherWallStationary.light_zero_mode`,
   `ExactZeroMode.exact_zero_mode`), and `MovingRecord.null_mode_decoheres` shows that generation's
   moving record cannot keep its Protocol: persistence forces the lightest mass (`m_e`, `m_u`, `m_d`)
   to come from outside the wire (the protocol register, KA `GluedRegister`). Tests (2026-12-06):
   `economy_selects` ranges over every (flip, state) pair, including the massless null mode, so
   Economy there is not restricted to persisting options; but the null mode is stationary, and a
   stationary mode persists like the reference background (Protocol is forced only in motion), so
   the restriction removes it only as a moving particle. A one-leg lift `eps` on the resonance
   (`ResonanceLift.shifted`) gives `m1/m3` linear in `eps`; with `s` fitted to `m2/m3` the `eps`
   each protocol needs is e `4.9/43`, d `19.1/43`, u `0.62/43` (`tools/resonance_lift_scan.py`):
   one event (`1/43`) for every protocol fails. The needed ratios (u : e : d about 1 : 8 : 31) match no
   register count (reference-stabilizer label orbits 1, 3 / 4 / 4, `tools/register_candidates_check.py`)
   and rest on fitted `s`, `k = alpha/2` and scale-dependent quark ratios. Role of the null mode:
   `economy_selects` uses it as the other wall's stationary background (the option that fixes the
   flip), while `ExactZeroMode` and the readout scan use it as the lightest particle. It cannot be
   both: as a background each protocol keeps only two massive wire modes; as the lightest particle it
   must move and so needs a mass (`null_mode_decoheres`). Next: redo the flip selection with Economy
   over persisting options (the flip, or a one-leg lift, sits at the smallest offset that gives the
   lightest moving mode a mass), so the lift is that protocol's mass floor. Done in Lean:
   `PersistingSelection` (`no_persisting_minimum`: over persisting options the energy price has no
   minimum on a continuum, every option is undercut nearer the resonance; `floor_selects`: with a
   positive price floor the floor options are selected). So selection needs a floor, and the
   lightest moving mass is it. Open: the floor's value per protocol; the
   two heavier singular values need `k/K` (`tools/protocol_readout_scan.py`); the tick duration then
   follows from one identification, `m_e tau = 1/Delta` (`RestExecution.electron_phase`), not a fit.
   Composites: `PMAction.CompositeExecution` (parts plus a binding Protocol; `pillars`,
   `unbound_not_persists`). Transitions: `PMAction.TransitionExecution` (before, handoff tick, carry,
   free products; `history_viable`, `not_persists_of_missing`). Each application owes which pillar
   `before` lacks, the carry from its own update, and what the carry conserves.
3. Then the other rows, each as an instance or a transition between instances. Most items above
   become one field each.
