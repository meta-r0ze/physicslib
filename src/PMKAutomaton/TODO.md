# PMKAutomaton — open work

Masses are FC's rows and the record's preparation is derived (PMAction OVERVIEW). KA's open work is
the labels a record carries (bridge (b), shared with PMAction and EP) and the node machine.

## Bridge (b): the walk's labels onto a record

In place (`RecordLabels`): a record lifted as `A ⊗ 1` keeps its phase and conserves charge and
species (`record_labels`); the record at rest sits on `TypedModes`' `Sites` with a generation and an
internal label (`rest_record_labels`), has a conserved spin with `S_z = +1/2` (`rest_spin`), and
every right species in every generation is such a labelled record (`catalogue_records`). Open below.

- **Address intertwiner** and its conservation contract
  (`GenerationIndex.no_unique_root_survivor`, `no_full_survivor`). Every on-site operator keeps the
  generation (`RecordLabels.onSites_keeps_generation`; the single wall crossing is decided: it is the
  mass coupling and reverses orientation, not a transport). Open: the glue steps that change it,
  which are PMFlavor's Map.
- **The scalar's strength in the coupling.** `RecordLabels.massLink` is the light pair's mass coupling
  (`moving_on_sites`); on the light pair the walls are the D4 sectors (PM-2 reading), so it carries
  the link's hypercharge and keeps electric charge (`hop_hypercharge`, `hop_electric`). Its strength is
  the row (FC). Open: the coupling as `phi` times the inter-sector hop on full `Sites` (not only the
  light pair), with the scalar's transport (PMConstants, link transport form).
- **Left-handed labels on full `Sites`.** On the light pair wall 1 reads the left types and wall 2 the
  right types (`RecordLabels.light_wall_type`). Open: the same off the light pair, where wall,
  chirality and sector are distinct labels (`LinkCrossing`).
- **Covariant split.** The records sit in the Wilson-root Hamiltonian (`RecordLabels.rest_record_from_wilson`;
  the reflector is the boundary binding, `WallRestPhase.StreamBinding`). The graded reversal acts
  on a record as wall exchange with time reversal (`RecordLabels.reversal_update`,
  `reversed_record_phase`). Open: the wall family's rest phase rate (`RestReversal.wall_phase`,
  `rateTotal`) as the record's energy `E`.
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
