# PMKAutomaton — open work

Masses are FC's rows and the record's preparation is derived (PMAction OVERVIEW). KA's open work is
the labels a record carries (bridge (b), shared with PMAction and EP) and the node machine.

## Work order (reviewed 2026-12-08)

1. **Protocol: counted events.** Turns coherent exchange into registered events. Flavor's order
   inside one event is done from Toll's count alone (`PersistenceMechanics.RouteCount`, PMFlavor
   `EventTransfer.counted_event_corner`: a backward change is a conjugate event, so one event has
   only forward routes, `w = 0`). The instrument is `PersistenceMechanics.TickRegistration`: a
   tick's events are its distinct (type, landing) steps other than the refresh, so a coherent
   exchange that returns to the refresh registers nothing (`return_free`) and a tick's internal
   factors with one outcome are one event (`one_outcome_one_event`). Applied to the
   record: `PMAction.Execution.ModeRecord.mode_tick_registers_nothing` (a locked eigenmode lands on its
   own ray each tick, `mode_lands_on_its_ray`), so `RestProtocol`'s coherent exchange is no counted
   transition.
2. **The cycle phase (`SubstrateSchedule`).** Item 1 settled the order inside one event; what is
   left for Flavor is the phase `Φ` of the label cycle and its CP orientation. Zoom-out
   (2026-12-08): the three amplitudes are path conductances, real and positive, so `Φ` cannot come
   from them; it has to come from the carriers' own phases on the cycle (one vector change, two
   spinor changes through the node). Under forward composition a right unitarity triangle is
   `cos Φ = κ₁/(κ₀κ₂)`, i.e. `|Vub|² + |Vtd|² = |Vus Vcb|²` (the two corners split the two-step
   amplitude as cos and sin; `δ = 67.73°`); the supplied `arctan(σ/χ)` gives `α = 89.54°`. The data
   (±3°) do not choose, and the PMNS triangle has no right angle (all 18 angles checked), so it is
   not a cross-sector rule. Blocked on the object `SubstrateSchedule` names as missing: one admitted
   joint execution of reference and sector on the fixed refresh. The orientation (sign) follows
   the wall the current acts on (PMFlavor `GenerationCurrent`).
3. **Map: colour evolution.** The two readings `ColourMap` uses now have support: (b) colour is
   read only through a partner (`ColourMap.lone_colour_no_readout`: gauge invariance leaves no
   readout of a lone colour vector; `pair_readout_invariant`), and (a) an uncorrected colour
   orientation drifts (`PersistenceMechanics.UncorrectedWander.robust_set_is_univ`: a record robust
   to every small uncorrected move on a connected group reads no label of it). The chain is one
   theorem: `ColourMap.lone_colour_not_persistent` (no partner, no gauge-invariant readout, no
   Map). Open: admit the drift itself as a `ReferenceRecord` (the drift premise is
   `UncorrectedWander`'s, for an irrational step). The confinement result itself is
   EP `ColourConfinement.isolated_colour_records`. (The charged current's Map is Flavor's, not
   this pillar: `G ^ n`, PMHadrons `EventPassages`.)
4. **Toll: per-leg price, primitive registration.** The per-leg price is `α` (a through event of
   probability `α`, `HandoffAdmittance.handoff_from_conductance`, entering the expected count as
   itself, `PersistenceMechanics.EventCount`). How legs combine is selected by Flavor's data: the
   two-leg path is the series (Kron) admittance `1/(2Z + π)` (PMFlavor `readout_quark_13`, -1.1
   sigma), not `2α` or `α²` (`SectorToll` docs). Registration is
   `PersistenceMechanics.TickRegistration` (internal factors with one outcome are one event).
5. **Node machine** (workload and width, receiver contract, register ownership, typed-sector decay
   contract): last; each needs 1 to 4.

Resolved in this review: the address intertwiner's tie (readouts 2 and 3) is the wall-name exchange
(`GenerationIndex` docs), fixed by naming the reference background's wall (PMFlavor
`TransferGraph.refWall`); the glue steps that change the generation are PMFlavor
`GenerationCurrent` (one single-wall carrier plus one glue move, a directed cycle per wall); the
family order is FC `MassHop.ladder_order`.

## What Flavor needs (2026-12-08)

PMFlavor is the charged-current event on this node network: its weights are path conductances
from the node pieces (`α = 1/Z`, the half-turn aperture `π`, unit boundaries), read by the passage
count (PMFlavor `ConductionRule.readout`, PMHadrons `EventPassages`). Its open items are KA's:

| Flavor item | KA item (below) | What Flavor already knows |
|---|---|---|
| The phase `Φ` and CP orientation | item 2 | One phase, the cycle holonomy; `Φ = δ` at leading order; `δ = 68.2°` (or the right-triangle `67.7°`) fits |
| Admission and completion | Receiver contract, Register ownership | Completion is unitary; forward composition is one |
| Transfer workload | Workload and width | Balance alone fixes no amount |

## Bridge (b): the walk's labels onto a record

In place (`RecordLabels`): a record lifted as `A ⊗ 1` keeps its phase and conserves charge and
species (`record_labels`); the record at rest sits on `TypedModes`' `Sites` with a generation and an
internal label (`rest_record_labels`), has a conserved spin with `S_z = +1/2` (`rest_spin`), and
every right species in every generation is such a labelled record (`catalogue_records`). Open below.

- **`SubstrateSchedule` execution map.** The primitive tick/slot and root-factor map (the tick's
  duration is derived, `PMSubstrate.ClockScale.recordTick`; sector rates stay in FC). This is the
  factor order (scorecard): Flavor needs the order of the changes inside one event, and the data
  select the refresh's own change first.

## Sector pillars

- **Map: colour evolution.** Work order item 3.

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
