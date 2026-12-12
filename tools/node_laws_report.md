# KA: stationary reference and H-independent laws

Baseline `8f5a1b3`, physicslib main. Read AGENTS, SCOPE, KA maps and node_execution_report,
PMAction Main result / WeakField / DiscreteCausal / ResponseLaw and VacuumCell first.
Cheap seeded random-unitary and actual-slot tests precede Lean changes. No H_node, occupied
mode, theta, measured input or fitted price is selected.

## PMAction result → node analogue → status

| PMAction result | Node analogue | Status |
| --- | --- | --- |
| StationaryNecessity / VacuumCell | `NodeLaws.reference`, `reference_persists`, `reference_service_iff` | Proved stationary budget; bare reference w=0, one line. Repair w on n lines persists iff w<=n*pi. Physical repair primitive inventory/price remains open. |
| Canonical CompositeExecution | `CompositeExecution.WithStationaryParts`, `stationary_pillars`, `total_demand_le_capacity`; `NodeLaws.withReference_persists` | Smallest attachment sibling reuses the canonical host's whole, binding and Interface; no second interface/rule definition. Stationary parts owe Capacity/Toll, not positive-drift Map/Protocol. |
| Main.hermitian_action_response | `NodeLaws.hermitian_response` | Controlled quadratic kinetic response for every finite Hermitian three-class H and normalized state, on Main's stated radius. No H selection. Full transport/comparison unitarity and coherent uncomputation remain Main's canonical theorem. |
| CommonResponse / NodeRecord | `response`, `reference_response`, `born_rows`, `born_columns`, `born_reference_column`, `zero_leg_class` | Exact displacement/interference identity for every admitted unitary; fixed reference has zero displacement; Born weights nonnegative and doubly stochastic. Zero-leg class is a path statement, not zero total response. |
| WeakField capacity algebra | `bookedLoad`, `availableSlots`, `residualClock`, `ledger` | Reuses available/clockSpeed at (Delta,32); available=11, residual slot fraction=11/43. This is schedule capacity, not a proved propagation speed or physical metric. |
| DiscreteCausal | `serviceTime`, `service_gaps`, `service_successor`, `service_next_cycle` with ordinary Nat order | Forward order of actual active opportunities on the lifted root clock. Spatial SplitUpdate Reach is a different stencil; no fake three-axis causal transport identification. |
| ResponseLaw | `ringAxes`, `ring_lap_const`, `ring_source_neutral` | Reuses the canonical Laplacian on the symmetric temporal successor ring. Uniform temporal load gives zero Laplacian; total source is zero. No spatial field interpretation or source distribution is selected. |
| OperationalBilling | `NodeAction.action_eq_work` | Existing realized-inventory billing proof, now parameterized by arriving work rather than an arbitrary whole record used only to project its demand. The retired action_eq_demand is removed. Inventory/price/phase-debt coupling and bounds remain explicit. |

## Stationary part, work and ownership

The previous pass's positive-ModeRecord obstruction was too narrow as a construction gate.
`VacuumCell` already supplies the stationary record. `NodeLaws.reference` is exactly its
canonical model(1,0), and `referenceService` reads the same model(n,w). No additional stationary
model, duration floor or persistence definition is introduced in KA. Its clock floor is the
physical `ClockScale.recordTick`; its capacity is n*pi per root tick. Repair work w is owed
against those n lines, not against a fabricated positive reference eigenphase. The bare held
zero mode and an externally loaded stationary service account are distinct readings.

The generic attachment holds a canonical CompositeExecution host plus finite stationary
accounts. Persistence requires host persistence and each stationary account's existing
StationaryNecessity persistence. The total-demand theorem adds demands and disjoint intakes
once. This is deliberately conservative: it does not allow an overloaded host to borrow a
stationary line's slack, or relabel the host's reference index. Those richer sharing/encoding
maps remain application inputs. It avoids breaking the drifting-record API and does not
create a competing whole, binding or Interface. The host's active parts still have their six
necessities; stationary parts have only the two appropriate necessities.

`withReference host` attaches one proved stationary account to any supplied host without
choosing its H. Its added line is a **disjoint resource account**. If the reference is already
funded by a host service, use that service's demand/ownership instead of adding its capacity
again. For the actual schedule, a reference subset of the 32 services reallocates existing
work; it is not a 33rd service. Counting slots does not convert the phase duty w into a primitive
quota or calibrated cost. Nonnegative physical work is still an application requirement;
VacuumCell's generic theorem itself allows any real w satisfying the upper bound.

### Part or binding medium?

`NodeBoundary.reference_support_wall` / `couples_iff` identify the wall on which the nonzero
Sites reference has support and to which it couples. They do not assert whether that reference
is owned as a separately accounted part or as the shared binding medium. Both readings survive:
a stationary part with separately owned lines, or a shared reference already charged to the
binding/service account. No existing theorem excludes either ownership map. This is a physical
ownership/encoding question, not an obstruction to the response or geometry laws.

The attachment's reference part does not automatically replace the host Interface.ref. A
physical reference-to-label metadata map still has to be supplied for that stronger claim.
Three service labels plus one separately owned stationary account are four accounts; this does
not prove the physical node has four independent records. Minimal physical subsystem count
remains open because shared ownership is also consistent.

## Response law and admitted U

For any three-class U in the unitary group and normalized v:

    stateFlag U v = (1-Re <v,Uv>)/2 = nsq(v-Uv)/4.

For any r with U r=r, stateFlag U r=0. For any Hermitian H, Main additionally gives the
fourth-order-controlled expansion of nsq(v-U(t)v) around t² nsq(Hv), transport unitarity,
unitary comparison and exact uncomputation. The node specializes the bound and exact identity;
the canonical Main theorem retains the complete package. Arbitrary unitary U is not silently
identified with a particular physical H or with a selected branch of its logarithm.

NodeRecord's Born weights are nonnegative with every row and column summing to one. For a
reference aligned with a chosen basis vector, `born_reference_column` proves that fixing
that vector fixes its probability-one column; row normalization/nonnegativity also exclude other entries in that row. For a general
superposed reference, cancellation matters: fixing r does not force each individual branch
weight to vanish. The Python tests use an explicit basis reference only as a satisfiable
family, not as a physical class assignment.

`NodeBoundary.legs_values` fixes legs(0)=0, legs(2)=1, legs(1)=2. It does not force U to be
identity on class 0 or make its total response zero. The node's stationary reference need not
be class-basis vector 0. The Sites wall space of `couples_iff` and the Fin 3 transfer space of
NodeRecord are different types. A physical lift between them is still needed to turn wall
support into additional matrix zeroes. We therefore do not invent a block-diagonal restriction
that would eliminate allowed transfers. The unitary response laws hold for every U satisfying
any additional physical wall/reference admission, without needing that lift to prove them.

## Ledger and causal order from the schedule

The actual idle set is floor(43*k/11), k<11. The complement has 32 active slots; the explicit
slot list is MaximinRefresh.slot. Available capacity is 43-32=11 slots per period, and the
WeakField clockSpeed algebra gives (43-32)/43=11/43. A reference booking inside the active set
must not be added to load twice. Additional admitted idle work changes the residual ledger;
that new load is not currently derived.

This ratio is **residual availability**, not the node refresh frequency (1/43 per root tick),
not the stationary model's n*pi phase intake, and not an operational-action equality. Reusing
WeakField's two general arithmetic definitions is exact; its metric/potential interpretations
are not inferred for a temporal refresh queue.

Absolute service time is Delta*cycle + slot(op). Consecutive active opportunities are one or
two root ticks apart; each successor is later, and the same service in the next cycle is later.
Nat <= supplies reflexivity/transitivity and avoids a cyclic “causal order” that goes backward
in time at wrap. The adjacent slot ring can also be symmetrized for ResponseLaw's Laplacian;
that symmetric adjacency must not be confused with the directed temporal order.

This fixes **opportunity order**, not event transport. MaximinRefresh still permits stream
namings and reference bookings without class-event-to-service identities. Class 1 entry/exit
can only be placed after that map and its causal contract are given. The schedule therefore
does not fix Flavor's ordered class product. K3 class-1 order remains open, without delaying
these H-independent temporal and capacity results.

## TODO disposition and NodeAction

Closed at this scope: stationary reference admission; its exact repair capacity condition;
unitary comparison/kinetic response independent of H; actual schedule load/residual arithmetic;
forward order of active opportunities; temporal ring source neutrality. These are moved to the
OVERVIEW, not retained as open TODO bullets.

Still open: physical service/reference ownership and metadata lift, primitive word inventory,
calibrated prices, workload/width relation, pointer tolerance, physical class-event placement,
spatial transport and cycle holonomy, decay coupling, colour drift and stream binding. The
joint *physical implementation* remains open, but choosing a generator is no longer a
prerequisite or head task for these laws.

NodeAction's action_eq_work exposes actual arriving work. Its existing bijection, clock and
charge equations, local unwrapped debt recurrence, cycle links and bounds derive the operational
action per tick. For stationary service the arriving phase duty is w; persistence gives only
w<=n*pi, not its calibrated operation bill. For unitary transfers the response identity gives
readout/displacement, not a primitive price or debt bound. ReserveSelection bounds debt only
with the fixed-work cheaper-alternative premise, selected intake price and conserved-reserve
identification. No H selection is required to state or apply these conditional results.

For a nucleon, the transferable pieces are stationary reference accounting, universal unitary
response, and deriving geometry/order from its actual held-region/service adjacency. Its
physical inventory, ownership, readout/lift and source law remain necessary; a selected
microscopic H is not required to begin those H-independent constructions.

## Validation

- Cheap tests ran before Lean edits and pass for 100 seeded reference-fixing unitaries and
  the actual 43-slot schedule.
- Individual `lake env lean -o ...` checks pass for StationaryParts, NodeLaws and NodeAction.
  NodeLaws reports two unused-simp-argument warnings in the basis-reference proof; no proof
  errors or disabled checks are present.
- `lake env lean tools/check_node_laws.lean` passes: 18 selected stationary/response/Born/
  ledger/order/billing declarations use only propext, Classical.choice and Quot.sound;
  the imported environment contains no prohibited later library.
- Source reachability checks find 8 project modules in StationaryParts' closure, 292 in
  NodeLaws' and 296 in NodeAction's, with no prohibited later import. Both new modules are
  exported by their owning roots. This is not a whole-root kernel/dependency audit.
- Source prohibition and `git diff --check` checks pass. No full build was run.
