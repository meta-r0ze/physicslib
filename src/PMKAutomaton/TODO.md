# PMKAutomaton — open work

The admission items below are fields of one shared instance; see the PMAction TODO, Admission.

## Generations

- Supply the occupied carrier/spin/address intertwiner and the physical conservation contract (`GenerationIndex.no_unique_root_survivor`, `no_full_survivor`).

## Fermion admission

- Admit the interacting on-site coin and the occupied mode. `FixedWalk.fixed_unique` fixes rates and m0 only under reversal, unit speed and leading light isotropy.
- Derive the physical orientation transport and factor-order law (`FixedWalk.same_order_masses_can_differ`).
- Define the scalar-dependent fermion operator, its charge covariance and the mode intertwiner (`LinkCrossing` stops at the common wall space).
- Admit `TypedModes` as the occupied carrier/spin/address sector and connect its light operator to the physical coin and the EP catalogue.

## Execution geometry

- Derive the primitive tick/slot and root-factor execution map for `SubstrateSchedule`; keep sector rates and joint sector/reference bills in PMFermionConstants.
- Admit the coordinate/address intertwiner for the canonical generation chart; decide whether `GenerationOrientation.single_crossing_unequal` is an actual transport before using it as an event.

## Sector pillars

- Capacity: the demand side is in place for the record at rest: the actual update `exp(-i tau Hw d 0)` advances the occupied mode by `E tau` per tick (PMAction `ModeRecord.modeUpdate_mode`, `restRecord`). The tick is `1/Delta` electron time units (`ModeRecord.tick_forced`), so the electron is one event and `LineCount.event_unit_fork` takes its line branch: a mass above `pi Delta` spans at least `ceil(m/(pi Delta))` lines (`electron_unit_line_count`, `ModeRecord.single_line_iff`). Open: additivity and occupation of independent lines (`LineCount.sector_needs_lines`).
- Protocol: coherence on the actual rest Hamiltonian is in place: the first wall's `beta = +1` state and reference site 0 form a scalar pair coupled by the hop, coherent iff the hop is present (PMAction `RestProtocol.restProtocol_coherent`, `restProtocol_needs_hop`, eigenmode `restMode`). Open: the preparation selecting the occupied rest mode and the instrument turning coherent wall exchange into counted events. Keep the single-wall zero modes.
- Toll: derive the primitive-to-tick registration and the mandatory leg services before using alpha per leg as a price.
- Map: `ColourMap.vacuum_reference_not_persistent`: read through the vacuum's reference (`L`, zero colour response) an isolated drifting colour record has no signal. Open: admit the colour-record evolution (drift) and that colour is read only through the reference; viable tolerance.
- Survival: admit typed sector survival (`SectorPillars.RealizesGeneric`); derive an isolated-colour failure. Keep the residual fixed (`OccupancyCost.countable_costs_at_residual`).

## Node-machine roadmap

- Relate workload x width >= Delta to an admitted amplitude execution; derive the physical width and price marker maintenance (`RestWorkload.width_average`, `NoGo.mirror43_not_robust`).
- Derive the maintained reflector and its occupied mode (`WallRestPhase.one_spectrum`, `two_wall_spectrum`).
- Derive a kinetic/crossing split, occupied mode and vacuum in the covariant family (`RestReversal.wall_phase`).
- Match receiver fields and requests to an amplitude readout and record contract (`RingReceiver.tick`, `Measurement.born`, `CoherentComparisonRepair.uncompute`); prove registration tolerance.
- Identify register ownership and the complete node execution behind packet-bank accounts (`Components.joint_lift_iff`, `Interface`).
- Derive typed-sector admission, its reference/current contract and event price for decay and renewal.
