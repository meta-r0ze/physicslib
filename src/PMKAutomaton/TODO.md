# PMKAutomaton — open work

Admission is two items, kept in the PMAction TODO ("Admission"): **(a) preparation** (which mode the
substrate occupies) and **(b) the bridge** from the walk's operator to the top-down record (FC
`RowRecord`: a row gives a record with a derived tick and line count). The KA items under each are
listed there and here.

## Admission (a): preparation

- Derived up to the carry (PMAction TODO, Admission (a); `PMAction.RayPersistence`): one eigenspace
  and one energy per persisting record, zero modes are the vacuum background, a moving record needs a
  nonzero light mass, the occupied nonzero eigenspace is the one the creating transition's carry
  lands. What remains here is (b): the coin (`FixedWalk.fixed_unique`), the reflector
  (`WallRestPhase`), the covariant split (`RestReversal.wall_phase`) and `TypedModes` as the
  operators whose spectra these records sit in.

## Admission (b): bridge to the record

- The intertwiners that carry the walk's labels onto a record: carrier/spin/address and the
  conservation contract (`GenerationIndex.no_unique_root_survivor`, `no_full_survivor`), the
  coordinate/address intertwiner for the generation chart (decide whether
  `GenerationOrientation.single_crossing_unequal` is an actual transport), the scalar-dependent
  fermion operator, its charge covariance and mode intertwiner (`LinkCrossing` stops at the common
  wall space), `TypedModes`' light operator to the EP catalogue.
- The orientation transport and factor-order law (`FixedWalk.same_order_masses_can_differ`): needed
  for the bridge only; masses are FC's rows.
- The primitive tick/slot and root-factor execution map for `SubstrateSchedule` (the tick's duration
  is derived, `PMSubstrate.ClockScale.recordTick`; sector rates and bills stay in PMFermionConstants).

## Sector pillars

- Capacity: the demand side is in place for the record at rest: the actual update `exp(-i tau Hw d 0)` advances the occupied mode by `E tau` per tick (PMAction `ModeRecord.modeUpdate_mode`, `restRecord`). The tick is `1/Delta` electron time units (`ModeRecord.tick_forced`), so the electron is one event and `LineCount.event_unit_fork` takes its line branch: a mass above `pi Delta` spans at least `ceil(m/(pi Delta))` lines (`electron_unit_line_count`, `ModeRecord.single_line_iff`). Open: additivity and occupation of independent lines (`LineCount.sector_needs_lines`).
- Protocol: coherence on the actual rest Hamiltonian is in place: the first wall's `beta = +1` state and reference site 0 form a scalar pair coupled by the hop, coherent iff the hop is present (PMAction `RestProtocol.restProtocol_coherent`, `restProtocol_needs_hop`, eigenmode `restMode`). Open: the instrument turning coherent wall exchange into counted events (the preparation is Admission (a)).
- Toll: derive the primitive-to-tick registration and the mandatory leg services before using alpha per leg as a price (a record's own visit is one registration, PMAction `ModeRecord.recordBooking_toll`).
- Map: `ColourMap.vacuum_reference_not_persistent`: read through the vacuum's reference (`L`, zero colour response) an isolated drifting colour record has no signal. Open: admit the colour-record evolution (drift) and that colour is read only through the reference; viable tolerance.
- Survival: typed sector survival (`SectorPillars.RealizesGeneric`) waits on the catalogue-to-record map (FC `RowRecord`; PMAction TODO); derive an isolated-colour failure (EP TODO, confinement). Keep the residual fixed (`OccupancyCost.countable_costs_at_residual`).

## Node-machine roadmap

- Relate workload x width >= Delta to an admitted amplitude execution; derive the physical width and price marker maintenance (`RestWorkload.width_average`, `NoGo.mirror43_not_robust`).
- Match receiver fields and requests to an amplitude readout and record contract (`RingReceiver.tick`, `Measurement.born`, `CoherentComparisonRepair.uncompute`); prove registration tolerance.
- Identify register ownership and the complete node execution behind packet-bank accounts (`Components.joint_lift_iff`, `Interface`).
- Typed-sector admission for decay and renewal: the decay shape is PMAction `CompositeTransition` (Decay `MuonTransition`); open: its reference/current contract and event price.
