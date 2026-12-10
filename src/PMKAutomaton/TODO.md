# PMKAutomaton — open work

Masses are FC's rows and the record's preparation is derived (PMAction OVERVIEW). KA's open work is
the labels a record carries (bridge (b), shared with PMAction and EP) and the node machine.

## Work order (reviewed 2026-12-08)

1. **The cycle phase (`SubstrateSchedule`).** Assign transport and phase to an admitted label
   event. `GenerationCurrent` supplies affine carrier and glue translations, not rotation paths.
   `tools/cycle_carrier_phase.py` checks all minimal-carrier realizations against all 240 E8
   roots. Endpoint angles do not define phases. Fixed half-turn and walk-gap borrowing tests
   give no candidate; free walk-mode indices can give different sums but select nothing.
   `HalfTurnAperture` is a measure, and `WallRestPhase` is a spectral statement. Neither
   identifies a node event's rotation, spin eigenstate, lift or duration. The internal glue
   class is distinct from `AlignedSpinLift`'s spacetime spin factor. Derive the cycle holonomy
   from the joint reference-sector execution, for example its transport/coin phases or a
   lifted path holonomy. `LinkFlux.flux_cyclic` carries a phase but leaves it free. Wall exchange
   conjugates it; its magnitude is not selected. CKM's supplied phase is unchanged.
   **The joint execution, first layer (2026-12-10, `tools/refresh_maximin_schedule.py`).** The
   phase and the node-adjacency premise (PMFlavor TODO, "The node crossings' one premise") need the
   same object, the event's steps placed on the refresh. Maximin (PMSubstrate `PersistenceMaximin`:
   by Closure any slot can be the reference, so the law in force maximizes the worst case) fixes the
   schedule up to rotation and naming: the idle slots fall as evenly as possible (ten active runs of
   3, one of 2; the only such pattern among 4,032,015), and each of the four service streams
   (2 sectors × 2 directions, 8 each) waits 5 or 6 slots, which leaves exactly one assignment, the
   round robin `.ab.cda.bcd.abc.dab.cda.bcd.abc.dab.cda.bcd`. The carrier order inside a stream is not
   physical (Closure prices no label). Left: (a) state this in Lean (`SubstrateSchedule`: the
   maximin refresh); (b) which (sector, direction) each letter is, three cyclic orders up to rotation
   and reflection; (c) the reference booking (which services the reference owns); (d) place one
   charged-current event's three changes on this schedule and read adjacency (does the class-2 hop
   start in a reference slot?) and the transport phase.
2. **Map: colour evolution.** The two readings `ColourMap` uses now have support: (b) colour is
   read only through a partner (`ColourMap.lone_colour_no_readout`: gauge invariance leaves no
   readout of a lone colour vector; `pair_readout_invariant`), and (a) an uncorrected colour
   orientation drifts (`PersistenceMechanics.UncorrectedWander.robust_set_is_univ`: a record robust
   to every small uncorrected move on a connected group reads no label of it). The chain is one
   theorem: `ColourMap.lone_colour_not_persistent` (no partner, no gauge-invariant readout, no
   Map). Open: admit the drift itself as a `ReferenceRecord` (the drift premise is
   `UncorrectedWander`'s, for an irrational step). The confinement result itself is
   EP `ColourConfinement.isolated_colour_records`. (The charged current's Map is Flavor's, not
   this pillar: `G ^ n`, PMHadrons `EventPassages`.)
3. **Node machine** (workload and width, receiver contract, register ownership, typed-sector decay
   contract): last.

## What Flavor needs (2026-12-08)

PMFlavor is the charged-current event on this node network: its weights are path conductances
from the node pieces (`α = 1/Z`, the half-turn aperture `π`, unit boundaries), read by the passage
count (PMFlavor `ConductionRule.readout`, PMHadrons `EventPassages`). Its open items are KA's:

| Flavor item | KA item (below) | What Flavor already knows |
|---|---|---|
| The phase `Φ` and CP orientation | item 1 | One cycle holonomy; wall exchange conjugates it. Carrier translations do not select it |
| Admission and completion | Receiver contract, Register ownership | Completion is unitary; forward composition is one |
| Transfer workload | Workload and width | Balance alone fixes no amount |

## Bridge (b): the walk's labels onto a record

- **`SubstrateSchedule` execution map.** The primitive tick/slot and root-factor map (the tick's
  duration is derived, `PMSubstrate.ClockScale.recordTick`; sector rates stay in FC). This is the
  physical primitive execution. `RouteCount` and Flavor's `counted_event_corner` settle the
  forward composition within their event model; they do not construct the carrier/slot map.

## Node machine

- **Adjacency execution.** Construct an admitted joint carrier/wall/slot execution whose class-2 hop starts with the reference maintenance primitive and whose class-1 hop has one node entry and one exit.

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
