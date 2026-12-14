# KA node operational action: owned-operation bridge and the missing physical execution

Baseline: `26c2bbf962024ea65236f68105560f503f91c870`, branch `main`. Review date: 2026-12-12.
Guidance read: AGENTS.md, SCOPE.md, KA README/OVERVIEW/TODO and the affected PersistenceMechanics maps. Dependency direction follows src/AuditDependencies.lean.

The global billing equality can now be derived from an explicit local execution contract, rather than taken as one global equation. **The physical KA node does not yet discharge that contract.** Its service schedule does not identify its complete primitive inventory, calibrated charges, baseline refresh work, or an unwrapped phase/work balance law. No absolute node operational action, one-line saturation, or class-1 event position is selected in this change.

A sharper issue is now exposed: registered changes exclude the already-paid refresh. A coherent mode can carry positive phase and register no extra ray event. Therefore the full bill cannot be obtained by counting only those registered changes. The node instance explicitly includes a baseline inventory as well as registered extras.

## (a) Generic bridge

New module: `PersistenceMechanics.OperationalBilling`. The canonical expression remains `OperationalClock.demand c K f`: **operational action per tick** when the clock unit is one tick. No second definition of demand or service balance is introduced.

`Cycle Op Account period` assigns each listed operation:

- one tick `slot : Op -> Fin period`;
- exactly one account `owner : Op -> Account`;
- a nonnegative calibrated charge `price : Op -> Real`.

`accountOps` and `accountWork` partition the inventory. `unique_owner`, `accounts_disjoint`, `accounts_total` and `workAt_total` prove that the listed operations are charged once across owners and once across the period. `append` combines tagged inventories; the tags alone do not prove physical non-overlap.

The physical bridge, `realized_action_eq_phase`, additionally takes:

1. A **bijection** between the accounting inventory and the actual complete primitive inventory. This is the explicit completeness/non-overlap contract; actual baseline, reference, registration, interface and whole work must all occur in that physical inventory.
2. Equations identifying each accounting slot and charge with that actual primitive's slot and charge on a **common clock**.
3. An independently calibrated uniform primitive charge `c` for the uniform c*K*f form. Heterogeneous accounts instead use `parent_action_eq_phase` with a calibrated price per owner and the canonical `parentDemand`.
4. A work-debt state `q` with the local recurrence

```
q[n,t+1] = q[n,t] + phaseDemand - actualPricedWorkAt(t)
```

5. Links between the end of one period and the start of the next, and bounded nonnegative debt at every period boundary. The period is positive.

`Service.persistent_cycle_service` then forces

```
sum actual primitive charges = period * phaseDemand
OperationalClock.demand c (card Op) (1/period) = phaseDemand
```

No global `hbill` is an input. The substantive remaining physics is still the **local coupling**: an actual node state must receive unwrapped coherent phase demand as work in this currency and discharge those calibrated operations. Declaring a ledger with that recurrence is not a derivation from the node update. Bounded principal phase modulo 2pi is insufficient; an accumulating mismatch cannot be hidden in phase wrapping.

The six pillars do not by themselves supply the bounded debt. Capacity gives a budget inequality; it does not require a bounded resource reserve. In `RestExecution.trace`, a persistent record with theta<pi accumulates reserve `t*(pi-theta)`, while its norm feedback stays bounded. A bounded Governor observable therefore cannot simply be renamed the phase/work debt. The application must identify the actual debt state and derive its balance and bound from its execution/readout.

The bijection and slot/charge equations prevent a proof about a merely convenient label census from being described as completeness of a physical execution. They do not construct that execution. The caller must derive the actual primitive type, word, prices and debt state from its update/readout. Physical owner eligibility also remains an application obligation; an owner function guarantees a unique label for each listed operation, not that the label is causally correct.

`retiming_total` proves that the same priced inventory has the same total bill under a different slot annotation. It does not assert that every such retiming is physically implementable. A scalar bill needs an additional operator/causality model to determine order.

## (b) Node instance: what is derived and what remains named

New module: `ParticleAction.NodeAction`, exported by the ParticleAction root. It imports no ParticleFlavor or later library.

| Quantity / contract | Node result | Status |
|---|---|---|
| f | `refreshFrequency = 1/Delta`; `refresh_frequency` gives f*Delta=1. `refresh_duration` reuses ClockScale.recordTick_period. | Exact normalization for one refresh per Delta substrate ticks. Identifying primitive/walk operations with that clock is still open. This is 1/43 per tick, not 1/43 per electron time unit; a refresh lasts one electron time unit. |
| Extra registered K | `RegisteredOp` contains time-tagged per-tick TickRegistration events. `registered_count` gives their sum of cardinalities; `registered_count_le_steps` bounds it by the supplied word lengths. | Derived from supplied words and refresh readings. The actual node words/readout must still be constructed. Repeated attempts merge only within a tick; equal events at different ticks remain distinct. |
| Full K | `NodeOp Base refresh word` is baseline operations plus registered extras. `node_count` gives `card Base + sum registeredCard`. | Baseline work is explicit rather than silently zero. Its actual content, physical disjointness from the extras and complete ownership remain open. |
| Service census | Service has 32 opportunities; `serviceCycle` and `service_partition` allocate a reference subset and its complement with total 32. | Derived bookkeeping. It is not a proof that K=32 or that service, reference, record, interface and whole primitives are exhausted. |
| c | Uniform price is a parameter of the action bridge; account-specific calibrated prices are supported generically. `leg_action` reuses the expected leg-service pricing expression. | No actual complete node primitive price is selected. A duration floor, through-event probability and substrate-filter weight have different meanings and units. |
| Operational action equals demand | `NodeAction.action_eq_demand` derives c*K*f = node.whole.model.demand using the realized-inventory bridge. | Conditional on the complete physical inventory, matching clock/charges, calibrated price and bounded local work-debt execution. Its actual whole demand also needs identification with the occupied walk's phase. |
| Line bound / saturation | `unit_service_not_saturated` proves the unit-price 32-service annotation is below pi. `service_saturation_iff` states the price saturation would require. | No physical node line count or saturation theorem. Selecting that price to match pi would supply the desired bill, not derive it. |

The physical inventory bijection is especially important for baseline work. `TickRegistration.return_free` excludes returns to the refresh. `ModeRecord.modeUpdate_mode` and `mode_tick_registers_nothing` show positive eigenphase can coexist with no extra registered ray change. An empty extra-event count is therefore not a full zero operational action. The baseline may be paid by existing part/reference/whole work, but its owner and price have to be derived before it is added or reused.

There is also a concrete nonlinear price already in the tree. `ModeRecord.recordBooking_toll`, `mode_flag_value` and `flag_eq_sin_sq` give a unit-norm phase-record instrument's unit-toll expected flag count `sin^2(theta/2)` per visit. At theta=pi/2 it is 1/2, not pi/2. Both are computed in the test as mathematical phase examples, not chosen node modes. This refutes identifying **that candidate instrument's unit-toll cost alone** with coherent phase. It does not refute a complete node action containing other derived work. Choosing c=theta/sin^2(theta/2) would merely manufacture the desired equality; this change does not do that.

Expected trial counts and successful-event counts must also use consistent charges. A calibrated mandatory leg trial has expected unit-toll charge alpha. If K already counts probability-weighted successful through events, multiplying it by alpha again double counts the probability. The physical event/readout contract must decide which inventory is being priced.

## Cheap tests before Lean

`python3 tools/node_action_tests.py --json` checks the fixed idle/stream pattern and structural alternatives. All inputs are substrate counts, exact fractions or elementary mathematical phase examples; there are no measured constants, fitted coefficients or searched exponents.

| Test | Result | Implication |
|---|---|---|
| Balanced refresh | 43 slots, 32 active, 11 idle; active runs 2 then ten 3s; stream gaps 5/6. Eight stream namings remain best, split between worst-gap families (3,4) and (4,3). | The service witness does not fix physical stream names. |
| Registration on the same active slots | Returning steps: 32 raw steps, 0 extra events. One nonreturn per active slot: 32/32. Repeated equivalent attempts: 64/32. Two distinct types per active slot: 64/64. | Opportunities, raw factors and registered operations are different counts. No universal K<=32 follows without a primitive admission bound. These are annotations, not claimed physical node executions. |
| Reference quota 0 through 8 | Reference plus remaining service count is always 32; counting the already-booked reference again would give 32+quota. | Ownership must partition existing work. Uniform service-only total action cannot choose a quota. A real additional reference read/repair is a separate operation only if physically derived. |
| Unit c, hypothetical K=32 | Action 32/43 = 0.744186, 0.236882 of pi. | Does not saturate a line. Duration >=1 tick does not establish c=1 in phase currency. |
| Calibrated alpha charge, hypothetical 32 mandatory leg trials | Action 0.00543059, 0.00172861 of pi. | Calibration concerns the through trial. The service-to-leg primitive map remains absent. |
| Substrate tollTerm charge, hypothetical K=32 | Action 0.00000882022, 0.00000280756 of pi. | A substrate event fraction is not automatically the node operation's price. |
| Force saturation at K=32 | Requires c=pi*43/32 = 4.221515. | A value selected from the target equality; not used as a physical price. |
| Optional class-to-leg service reading | Depending on the two omitted-class labels, the same 32 service opportunities would sum to 16, 24, 32, 40 or 48 legs. | Even this stronger service-to-class-transfer assumption does not fix K. It is a test of a proposed identification, not admission of those transfers. |
| Bounded local debt example | With unit work at the 32 active slots and phase arrivals 32/43, an exact periodic debt has bound 42/43 after an offset. Increasing the phase by 1/43 produces debt drift +1 each refresh. | Demonstrates the bridge's balance mechanism, not the physical node's phase selection. |
| Class-1 placement | Class 0 at slot 2 and class 2 at slot 5 can coexist with class 1 annotated at slot 1 or slot 6, with the same census bill. | Keeping class 0 before class 2 still does not fix class 1 using the bill alone. These resource annotations need physical operator/causality admission. |
| K2 branch phase | U=I and U=-I have the same Born branch weights, with different update phases. `branch_phase_invariant` proves the unit-modulus version. | Branch weights alone do not fix absolute node phase; a physical held reference/vacuum update is required. |

The optional leg bill per refresh gives 0, alpha/43 and 2alpha/43 for class 0, class 2 and class 1 respectively, **only under mandatory calibrated leg-service admission**. Zero node legs does not make the entire class-0 transfer free: motion, record, baseline and interface work have not vanished.

## Why Economy and maximin do not yet close the bill

Maximin's current latency objective does not price a primitive. With a common uniform charge, changing only owner labels or event timing leaves the total census bill unchanged. Selecting a reference quota would require its actual mandatory work/read deadline and response, or an operator whose phase/viability depends on the choice. The scalar equality does not provide those objects.

`RestWorkload.width_average` bounds classical reversal workload times a supplied window width. It neither proves that these reversals are the registered operations of the node amplitude update nor prices marker/reference maintenance, motion and records. `E8Action.SectorBudget.streaming_not_turn_bill` already makes the related distinction: a moving massless comparator can have nonzero phase while its turn-only bill is zero. No width or line occupation is inferred from the balanced opportunity census.

A physical node could be one line or several; the current census does not decide. All three candidate annotations above fit below one line, while an arbitrary rescaling of the uncalibrated primitive price can exceed pi on the same schedule. This is a freedom of the incomplete accounting model, not a family of admitted physical nodes.

## (c) Consequences for K1, K2, K3 and Flavor

**K1:** The exact partition rule and baseline omission are now explicit. A reference subset of existing active services cannot be charged again as an additional quota. Full K is baseline plus actual registrations, not a count of service labels. None of workload-times-width, physical register ownership, the reference quota or stream naming is closed. They now have a precise target: the complete primitive bijection, causal owner map, clock/charge equations and actual work-debt state.

**K2:** Born branch normalization remains valid; unit-modulus phase invariance proves it cannot select the phase used in billing. The pointer/port/request identification, registration tolerance and physical read/repair/erasure prices remain open. A scalar ray readout and a phase-flag readout must not be silently treated as the same registration instrument.

**K3:** Crossing counts remain the supplied geometry-derived 0/1/2-leg facts. They do not serialize crossings into registered one-tick transitions or identify a primitive with a walk factor. The primitive-to-walk-to-substrate clock and the class-event/operator intertwiner remain missing. Once that joint update is constructed, its phase dependence could constrain ordering; the current bill cannot replace it.

**Flavor's “place of class 1”:** Not settled. Fixed counts/prices have an order-independent operational action. The missing output is an actual service/operator/clock map with causal entry/exit order relative to classes 0 and 2. No downstream Flavor result or measured path form is imported to choose that map. KA continues to supply, rather than consume, these primitives.

## (d) Changes and remaining work maps

- Added `PersistenceMechanics/OperationalBilling.lean` and exported it from the generic root. It reuses the existing service-balance proof and canonical demand/parentDemand.
- Added `ParticleAction/NodeAction.lean` and exported it from the ParticleAction root. It exposes the clock normalization, time-tagged registration counts, baseline-plus-extras inventory, service ownership partition, conditional physical billing bridge, unsaturated service example, optional leg-price identity and Born-phase invariance.
- Updated OperationalClock documentation to call c*K*f the operational action per tick while retaining its generic Lean name `demand`.
- Updated KA and PersistenceMechanics README/OVERVIEW/TODO. KA TODO now contains open obligations ordered around K1 execution/ownership/prices, K2 receiver/readout, K3 transport/ordering, then the remaining colour/stream/label work. Completed arithmetic and the known schedule are kept in the overview and report rather than listed as unfinished tasks.
- Recorded the explicit common-clock/physical-inventory/local-debt premise in SCOPE. No physical frontier is labelled closed.
- Added the cheap structural test and a targeted Lean diagnostic with a positive-price nonempty bridge witness, baseline/extra distinction, forbidden-import check and axiom prints.

No existing masses, phases, rates, carrier ratios or Flavor values are changed. No retired physical price is kept as a competing new definition, and no measured constant enters src. New inventories and action formulas remain conditional where physical admission is absent.

The result is a usable generic theorem and an honest node specialization. **The missing X is the admitted joint node update/readout producing a complete baseline-plus-extra primitive inventory, calibrated charges, common clock and bounded unwrapped phase/work debt.** Without that object, claiming a derived absolute c, K or bill would supply the equality in another form.

## Source map and validation scope

Principal sources: OperationalClock; Service.persistent_cycle_service; TickRegistration; E8Action.Execution.ModeRecord; PersistenceMechanics.CoherentAction; E8Action.SectorBudget; ParticleAction NodeInterface, NodeBoundary, NodeRecord, MaximinRefresh; ParticleSubstrate SectorToll, SubstrateSchedule, RestWorkload. The report distinguishes their definitions, conditional theorems and missing physical identifications.

Reproduce with `python3 tools/node_action_tests.py --json` and `lake env lean tools/check_node_action.lean` once the two new module artifacts are current. Only targeted individual-module checks are used. A full build or whole-tree audit is not claimed; the diagnostic checks the actual NodeAction import closure for prohibited later libraries.

### Checks actually completed

Both new modules passed individual `lake env lean` checks and were compiled individually with `lake env lean -o ...` for the dependent diagnostic. `lake env lean tools/check_node_action.lean` passed: its nonempty positive-price witness discharges the generic local hypotheses, the locked-return example distinguishes extra registrations from baseline work, and the actual import environment contains no forbidden later library. The eight printed theorem dependencies use only `propext`, `Classical.choice` and `Quot.sound`.

The Python structural tests and syntax parse passed. A separate source-graph check finds 284 project modules in NodeAction's import closure, no forbidden later library, and both new root exports present. `git diff --check` passed. Existing E8Action sector formulas, ParticleFlavor sources and hadron mass definitions are unchanged. No full build, full AuditStrict or full AuditDependencies run is claimed.
