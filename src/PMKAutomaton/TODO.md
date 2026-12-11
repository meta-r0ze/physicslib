# PMKAutomaton — open work

Masses are FC's rows and the record's preparation is derived (PMAction OVERVIEW). KA's open work is
the labels a record carries (bridge (b), shared with PMAction and EP) and the node machine.

## Work order (reviewed 2026-12-10)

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
   conjugates it; its magnitude is not selected here. Flavor now derives the CKM phase's size as the
   removal corner (`EventTransfer.removal_corner`, `CKM.δ`); its sign is the wall-naming convention
   (PMFlavor TODO), so CKM no longer waits on this item.
   **The joint execution, first layer (`MaximinRefresh`).** The balanced service witness, its
   run lengths, stream gaps and structural idle uniqueness are proved. Stream uniqueness remains
   the tool's exhaustive check. Turning probability maximin into this latency objective is a
   reading, not `PersistenceMaximin.maximin_iff` itself. The tool checks all 24 stream namings:
   eight attain a four-slot worst wait, in two tied families (sector-alternating or
   direction-alternating). Left: assign the reference's ownership and primitive cadence, then
   place the charged-current changes and their transport. `adjacency_annotations` proves that
   ownership changes even the temporal adjacency test. The tool checks both stream families and
   every retained one-stream booking; the class-one/class-two event slots and phases are undefined.
   A service schedule alone supplies no carrier operation or phase. The motion test is Flavor
   `NodeHopPhase`: the internal spinor reference-axis component is not a spacetime clock step.
   Supply the node-event operator and its carrier/spacetime/clock intertwiner first. Flavor's
   mixed-loop theorem leaves four node phases after vector cancellation; the uniform six-leg
   phase ansatz is a different input. Neither is selected by the walk. No prescribed native
   spinor operation or static-marker orbit supplies period 21. A projected node cycle would need
   its own successor and clock map; a full state advancing the 43-clock cannot return at tick 21.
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
   contract). Now ahead of item 1's remaining steps (2026-12-10): the balanced refresh is proved
   (`MaximinRefresh`), and every fact item 1 still lacks is a node-machine contract: which service,
   port and bank each primitive uses (stream naming), the reference's read contract and quota
   (booking), the map from a generation change to services and node entry/exit (adjacency), and the
   primitive-to-walk clock with its transport mode (phase). Do the receiver contract and register
   ownership first; they decide item 1.

## What Flavor needs (2026-12-10)

PMFlavor is the charged-current event on this node network: its weights are path conductances
from the node pieces (`α = 1/Z`, the half-turn aperture `π`, unit boundaries), read by the passage
count (PMFlavor `ConductionRule.readout`, PMHadrons `EventPassages`). Its open items are KA's.
Flavor no longer needs a transfer workload: its moduli are path conductances, not a work minimum
(`PMFlavor.TransferWorkLaw` stays as the negative result). Workload × width (K1) is KA's own item.

| Flavor item | KA item (below) | What Flavor already knows |
|---|---|---|
| (settled) the CKM phase | — | The size is the removal corner (`EventTransfer.removal_corner`); the sign is the wall-naming convention (wall exchange conjugates the holonomy and swaps each event with its conjugate) |
| Admission | Receiver contract, Register ownership | The event is an admitted transition with Born branch weights (`FlavorTransition`). Open: each label state's record as its EP catalogue mode; the companion update (`InCycleEvent.selected_encode`); RingReceiver field identification (KA K2) |
| Place of class 1 in the event order | K3 event transport | Completion is the ordered product; class 0 before class 2 is forward composition |

## Stream binding: what a part holds (one item for three libraries, 2026-12-10)

- **Which orientation a part runs as a stream, and what holding it costs.** One object, named three
  ways: FC's closing time orientation that runs a boundary stream (`LightPair.runStreams`, a
  definition over any bijection; `BoundaryHolonomyOwnsPath`, a cited reading), PMAction's pair that
  holds its spin orientation on the colour states exchange allows (`PairSubRecord`, reading (b)),
  and PMConstants' direction-register occupation used as a phase budget. Here it is
  `WallRestPhase.StreamBinding`: a coherent binding reverses every port each refresh (the
  orientation is not held; PMHadrons `HadronForm.closed_cover_returns`), no marker returns every port
  (it can be held). A spin-half part's cover is its closing time orientation run as one stream.
  Derive the map from a part to its stream and the cost of holding it; that discharges
  `BoundaryHolonomyOwnsPath` and `runStreams` (FC), PMAction's readings (a)–(b), and PMConstants'
  register realization. Not the CKM phase: the covering holonomy is a sign (PMFlavor TODO).

## Bridge (b): the walk's labels onto a record

- **`SubstrateSchedule` execution map.** The primitive tick/slot and root-factor map (the tick's
  duration is derived, `PMSubstrate.ClockScale.recordTick`; sector rates stay in FC). This is the
  physical primitive execution. `RouteCount` and Flavor's `counted_event_corner` settle the
  forward composition within their event model; they do not construct the carrier/slot map.

## Node machine

The node is a composite (`NodeInterface`); close one subsystem at a time, K3 adjacency first
(Flavor's node paths need it).

### K1 Service partition (Capacity Partitioning)

- **Reference booking.** Supply the primitive reference maintenance/read contract mapping its vector-class carrier and stationary Sites wall to D4 class services, ownership and a per-refresh quota; every quota zero through eight still fits one supplied stream (`MaximinRefresh.every_quota_fits`).

- **Stream naming.** Supply the service-to-port/bank/wall map and primitive input/output deadline that selects between the tied sector-alternating and direction-alternating stream orders.

- **Workload and width.** Relate workload × width ≥ Δ to an admitted amplitude execution; derive the
  physical width and price marker maintenance (`RestWorkload.width_average`, `NoGo.mirror43_not_robust`).
- **Register ownership.** The complete node execution behind packet-bank accounts
  (`Components.joint_lift_iff`, `Interface`).

### K2 Record (Reversible Encoding)

- **Receiver contract.** Amplitude readout is derived (`NodeRecord.branch_is_born`,
  `branch_weights_sum`). Open: identify `RingReceiver`'s ports and requests with the pointer
  register; prove registration tolerance.

### K3 Node boundary (Impedance Matching)

- **Event transport.** Supply the event-to-service/operator intertwiner, the primitive-to-walk clock and the selected transport mode/lift before computing a cycle phase; elapsed service slots alone do not select a phase.

- **Typed-sector decay contract.** The reference/current contract and event price of a typed-sector
  decay (the shape is PMAction `CompositeTransition`; the channel is a
  `PersistenceMechanics.Decay.DecayChannel`).
