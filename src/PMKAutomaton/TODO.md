# PMKAutomaton — open work

Masses are FC's rows and the record's preparation is derived (PMAction OVERVIEW). KA's open work is
the labels a record carries (bridge (b), shared with PMAction and EP) and the node machine.

## Bridge (b): the walk's labels onto a record

In place (`RecordLabels`): a record lifted as `A ⊗ 1` keeps its phase and conserves charge and
species (`record_labels`); the record at rest sits on `TypedModes`' `Sites` with a generation and an
internal label (`rest_record_labels`), has a conserved spin with `S_z = +1/2` (`rest_spin`), and
every right species in every generation is such a labelled record (`catalogue_records`). Open below.

- **Address intertwiner** and its conservation contract
  (`GenerationIndex.no_unique_root_survivor`, `no_full_survivor`): the generation a record carries is
  kept by its own update (`rest_record_labels`); which root/glue steps change it is PMFlavor's Map.
- **Generation-chart intertwiner.** Decide whether `GenerationOrientation.single_crossing_unequal` is
  an actual transport.
- **Scalar-dependent fermion operator.** Candidate: `RecordLabels.massLink` (a `beta`-graded wall
  swap; on the moving pair it is exactly the light mass, `moving_on_sites`). Open: its charge
  covariance against `PMConstants.SectorLinks` and its strength from the scalar (`LinkCrossing` stops
  at the common wall space).
- **Left-handed labels.** The moving record is on `Sites` (`RecordLabels.moving_on_sites`), with the
  mass coupling `massLink` a chirality flip between the walls. Open: the wall-dependent `Q/L` labels
  (they change under a wall hop: the chirality mixing of the mass term) and the mass coupling's
  charge covariance (below, `LinkCrossing`).
- **The operators the records sit in:** the coin (`FixedWalk.fixed_unique`), the reflector
  (`WallRestPhase`), the covariant split (`RestReversal.wall_phase`).
- **Orientation transport and factor-order law** (`FixedWalk.same_order_masses_can_differ`); for the
  labels only, not the masses.
- **`SubstrateSchedule` execution map.** The primitive tick/slot and root-factor map (the tick's
  duration is derived, `PMSubstrate.ClockScale.recordTick`; sector rates stay in FC).

## Sector pillars

- **Capacity: line additivity.** Additivity and occupation of independent lines
  (`LineCount.sector_needs_lines`, `hadd`). The muon and tau composites need it (FC `RowRecord`).
- **Protocol: counted events.** The instrument turning coherent wall exchange
  (`PMAction.RestProtocol.restProtocol_coherent`) into counted events.
- **Toll: per-leg price.** The primitive-to-tick registration and the mandatory leg services, before
  alpha per leg is used as a price.
- **Map: colour evolution.** Admit the colour record's drift and that colour is read only through the
  reference (`ColourMap.vacuum_reference_not_persistent`); its viable tolerance.
- **Survival: isolated colour.** An isolated-colour failure for typed sector survival
  (`SectorPillars.RealizesGeneric`; EP TODO, confinement). Keep the residual fixed
  (`OccupancyCost.countable_costs_at_residual`).

## Node machine

- **Workload and width.** Relate workload × width ≥ Δ to an admitted amplitude execution; derive the
  physical width and price marker maintenance (`RestWorkload.width_average`, `NoGo.mirror43_not_robust`).
- **Receiver contract.** Match receiver fields and requests to an amplitude readout and record
  contract (`RingReceiver.tick`, `Measurement.born`, `CoherentComparisonRepair.uncompute`); prove
  registration tolerance.
- **Register ownership.** The complete node execution behind packet-bank accounts
  (`Components.joint_lift_iff`, `Interface`).
- **Typed-sector decay contract.** The reference/current contract and event price of a typed-sector
  decay (the shape is PMAction `CompositeTransition`; the channel is a
  `PersistenceMechanics.Decay.DecayChannel`).
