# PMKAutomaton — open work

Masses are FC's rows and the record's preparation is derived (PMAction OVERVIEW). KA's open work is
the labels a record carries (bridge (b), shared with PMAction and EP) and the node machine.

## What Flavor needs (2026-12-08)

PMFlavor is the charged-current event on this node network: its weights are path conductances
from the node pieces (`α = 1/Z`, the half-turn aperture `π`, unit boundaries), read by the passage
count (PMFlavor `ConductionRule.readout`, PMHadrons `EventPassages`). Its open items are KA's:

| Flavor item | KA item (below) | What Flavor already knows |
|---|---|---|
| Order inside one event (`EventTransfer.forward_corner`, split `w`) | `SubstrateSchedule` (factor order) | Data select `w = 0`: the refresh's own (class-0) change first. `w = ½` (exponential) is `+4σ`/`−19σ` on \|Vub\|/\|Vtd\| |
| The phase `Φ` and CP orientation | `SubstrateSchedule` (factor order), orientation classes (`FixedWalk`) | One phase, the cycle holonomy; `Φ = δ` at leading order; `δ = 68.2°` (or the right-triangle `67.7°`) fits |
| Frames, PMNS row/column map | Address intertwiner (key-to-family) | Frames alone do not give the CKM; identity wire in both sectors gives \|V\| near 1 |
| The current's Map (record overlap `K`) | Map pillar (colour evolution) | Map is `G ^ n` (`EventPassages`); \|Vcb\| reads the capacity and map pillars (`(π + χ)/(Z − Dπ)` is `Z_p(1)/Z_p(T − D)`), so each transfer type may pay a subset of the six pillars |
| Admission and completion | Receiver contract, Register ownership | Completion is unitary; forward composition is one |
| Transfer workload | Workload and width | Balance alone fixes no amount |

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
- **`SubstrateSchedule` execution map.** The primitive tick/slot and root-factor map (the tick's
  duration is derived, `PMSubstrate.ClockScale.recordTick`; sector rates stay in FC). This is the
  factor order (scorecard): Flavor needs the order of the changes inside one event, and the data
  select the refresh's own change first.

## Sector pillars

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
