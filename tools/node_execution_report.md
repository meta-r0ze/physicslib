# KA node construction: the missing dynamical identification

Baseline: physicslib main `534c9fe`. Guidance: AGENTS.md, SCOPE.md, KA README/OVERVIEW/TODO,
node_action_report.md, hadron_action_report.md and AuditDependencies.lean. Source tracing covers
NodeInterface, NodeAction, NodeBoundary, NodeRecord, NodeCarriers, MaximinRefresh,
SectorPillarsCPG and their relevant E8Action execution/reference definitions. This is a targeted
structural review, not a recheck of every transitive theorem.

## Result

**A physical `NodeExecution.node` cannot yet be derived from the cited KA objects.** The first
missing input is the service-to-dynamics identification, before the operational-action bill:
for each class, a state, occupied mode, generator, update and physical receiver/reference
reading on the common clock. No mode is selected by its number of boundary legs or by a service
quota. Consequently no concrete whole phase theta, interface overhead or whole line count is
currently forced. This pass leaves the construction head item open and splits its obligations;
it does not introduce an arbitrarily chosen composite under the physical node's name.

There is a specific obstruction to the suggested reference-as-ModeRecord shortcut.
`ChiralityConvention.physicalBackground_kernel` proves the maintained background is a zero mode
of `ConcreteFermion.hamiltonian 0 0`. `ModeRecord.stationary_fixed` makes its update exactly
constant even at `ClockScale.recordTick`. But `modeRecord` requires `0 < E*tau`, and its underlying
`RestExecution.model` has positive drift. At E=0 this admission is false. The canonical source
already states this distinction in ModeRecord's “A stationary record does not drift” section:
stationary references lie outside this six-pillar necessity model class. Capacity and Toll
remain relevant; positive-drift Map and coupled Protocol are not forced by that stationary
trajectory. It would be incorrect to attach a positive energy solely to obtain six pillars.

The reference-part index is itself an input in NodeInterface; no service class is
identified here with that stationary background merely from its label.

This does **not** prove the maintained reference needs several lines or that the node cannot
have three parts. A stationary reference may instead be a state factor shared with the service
execution, and its active repair may be a distinct positive-work process. The missing task is
to derive that coupled repair/update and its owner. Splitting it into an extra subsystem also
requires proving that it is itself a persisting record. The minimal physical subsystem count
is unresolved; three transfer labels do not prove three independent persistent records.

## Why the existing constraints do not select the modes

- `NodeBoundary.legs_values` gives 0,1,2 legs for classes **0,2,1**, respectively. These are
  path crossing counts, not energies or eigenmode selectors. Class 0 having zero legs does
  not give it zero total maintenance action.
- `MaximinRefresh` books active service opportunities and balanced run/gap properties. Its
  stream-to-port/bank/wall identification remains an input. Allocating a service does not
  identify the Hamiltonian or occupied state executing there.
- `SectorPillarsCPG.lineIntake` is the per-refresh capacity ceiling pi Delta. Dividing by
  Delta gives pi per tick; an inequality theta<=pi cannot select theta.
- `NodeRecord` gives normalized Born branch weights for a supplied unitary U, not an
  occupied eigenvector or its reference phase. `NodeAction.branch_phase_invariant` proves
  those weights unchanged by a unit scalar phase. Thus even knowing them exactly does not
  identify the absolute phase required by the bill.
- Norm preservation supplies a candidate Governor observable, not a Map drift, spatial
  viable neighbourhood, registration tolerance, whole Protocol or finite work-debt bound.

The cheap countermodel uses H=diag(0,E1,E2) with two different positive pairs (1,2) and (3,5),
on tau=1/43. Both preserve the same reference e0 and have identical Born matrices, while their
other eigenphases differ. A fixed path annotation and schedule can accompany either. This is
an information-loss diagnostic for these proposed readings, **not** a construction satisfying
every KA law or a new proposed physical spectrum. The exact maintained-reference and Born
invariance statements are checked separately against Lean's actual declarations.

## Whole and part pillar table

There is no chosen class mode. The following applies **separately to class 0, class 1,
class 2, and the whole**, not as four proved instances. It records the exact reusable
ModeRecord objects and the physical obligations for each.

| Pillar | Reusable Lean object | Class 0 | Class 1 | Class 2 | Whole |
| --- | --- | --- | --- | --- | --- |
| Capacity | `RestExecution.model.intake=pi`, demand=`E*tau`; `ModeRecord.modeRecord_six_pillars` under mode/coherence/band hypotheses | Open E0,v0,H0 | Open E1,v1,H1 | Open E2,v2,H2 | Open collective theta and readout; cannot infer intake pi |
| Margin | `viable=Ioo(-1/2,1/2)`, radius 1/2, position read as own site | Cited site reading; physical service placement open | Same | Same | Collective viable neighbourhood open; registration tolerance not identified |
| Map | `reference=0`, `recordBound=pi`, gain 1, drift=`E*tau`, `record_step` | Open occupied drift | Same | Same; stationary reference cannot supply positive drift | Physical collective record and restoration open |
| Protocol | Supplied coherent `UnitaryProtocol`; eigenmode construction | Open class wall-pair identification | Same | Same; stationary reference alone supplies no such coupling | Joint reference/service coupling open |
| Toll | Model `tollFloor=1` in tick units; `ClockScale.recordTick` physical duration | Clock proved; service realization open | Same | Same | Clock proved; joint execution open |
| Governor | `modeRead` feedback=`nsq psi/nsq v`; `nsq_phase`; gain=1 | Conditional on selected nonzero mode | Same | Same | Unitary walk is cited candidate; collective read/update identification open |

All six necessities are proved for *admitted coherent positive modes* by the existing
E8Action theorem. No entry above claims a KA service instance has discharged its hypotheses.
The table's Margin is spatial site stability, not the missing K2 detector tolerance. Its Map
reference field is a scalar correction target, not automatically the physical wall background.
A maintained reference and its restoration must be connected through an actual readout/update.

## Three interface rules

| Rule | In-Lean object/result | Missing node admission / status |
| --- | --- | --- |
| K1 Capacity Partitioning | `CompositeExecution.slack`, `total_demand_le_capacity`, `NodeInterface.node_capacity_needed`; Maximin service slots | Actual class demands, overhead, nonnegative interface resources and unique physical work ownership: open |
| K2 Reversible Encoding | `NodeInterface.classLabel`, relative differences/reference; `NodeRecord.branch_is_born` and weights sum one | Class label encoding is proved conditionally; physical joint metadata, pointer ports, receiver update and tolerance remain open |
| K3 Impedance Matching | `Interface.incident/reserve/source/load`, generic admissibility; NodeBoundary wall support/legs, conditional network admittances | Actual source/load/incident flux and reserve on the same execution: open. Counting crossings does not construct this Interface |

`NodeBoundary`'s physical interior reading says what the reference couples to; it does not
provide numerical Interface overhead/capacity or discharge its transfer predicate. Selecting
zero overhead and zero incident flux solely to prove persistence would leave out the node's
required maintenance and transfer, rather than derive them.

## NodeAction and capacity: what a concrete instance still needs

There is no derived theta to substitute for `node.whole.model.demand`. The correct next
specialization of `NodeAction.action_eq_demand` must construct the actual whole read model and
prove demand=theta from its occupied collective update. For a genuine ModeRecord this would
be E*tau by construction, but choosing E or a free eigenmode is the unresolved step. A root
walk being unitary does not select its occupied eigenmode; a periodic walk may require a
cycle/Floquet mode and an unwrapped phase reading, not an arbitrary one-tick generator.
No second generic billing theorem or conditional wrapper is added here.

After constructing it, the bill still needs the complete baseline-plus-extra inventory
bijection, actual slots/charges, calibrated c, common clock, local phase/service debt recurrence,
cycle links and a two-sided debt bound. `ReserveSelection` can supply the upper bound only
when intake is the selected price at fixed work, cheaper persistent alternatives exist at
every strict surplus, and its conserved reserve is identified with that debt. Neither a
unitary Governor nor a finite pointer register discharges those premises.

`node_capacity_needed` states only overhead-3*pi <= capacity, under persistence and one-line
part bounds. The sharper interface admission is overhead <= capacity + sum(intake-demand).
Without the three demands and actual overhead, neither can be evaluated for the physical node.
The whole is a separate supplied field: this capacity inequality does not include or bound
its demand. A one-line ModeRecord would occupy theta/pi of its line; on a derived additive
multi-line reading the necessary line count would be ceil(theta/pi). Both require a physical
theta and the line/additivity admission. The service count 32 and class count 3 give neither.
Operational-action equality to occupied phase could hold strictly below reserved capacity.

## TODO walk, top to bottom

| Existing item | Outcome of construction attempt |
| --- | --- |
| Joint execution head item | Open: derive the class-service/physical-generator map and joint readout; account for stationary reference versus active repair |
| K1 inventory | Open: service slots are opportunities, not primitive words or a complete baseline |
| K1 reference booking | Sharpened: stationary reference trajectory cannot be assigned positive ModeRecord drift; active repair and shared ownership need derivation |
| K1 stream naming | Open: no physical port/bank/wall map derived |
| K1 workload/width | Open: no occupied service amplitude or reference maintenance law derived |
| K1 primitive pricing/debt | Open: no c, conserved phase-debt coupling or surplus selection derived |
| K1 whole/capacity/lines | Open: class counts and line intake do not select a whole phase or line count |
| K2 receiver/tolerance | Open: spatial cell Margin and scalar Map are not yet physical pointer tolerance/reference repair |
| K2 primitive/output identification | Open: Born probabilities lose phase and do not identify typed physical steps |
| K3 transport/clock | Open: calibrated root duration exists, but operator/service clock intertwiner does not |
| K3 class-1 order | Open: no joint causal update; counts and scalar bills do not select slots |
| K3 typed-sector decay | Open: channel/whole transition and physical price still required |
| Walk labels/cycle phase | Open: no primitive root-factor schedule, occupied cycle mode or holonomy/readout map derived |
| Colour Map | Open: actual drift execution still needed; stationary wall reference is not that drift |
| Stream binding | Open: part-to-stream map, boundary ownership and paid holding work still needed |

No item is marked complete merely by renaming the generic composite parameter.

## What the nucleon needs from the same construction

The transferable step is an actual map from physical collective substrate states to the
six-pillar state, commuting with the joint update. For the nucleon it must include the joint
spin/colour state, held-region and reference restoration, drift/tolerance, binding, boundary
flux and owned part/interface/whole work. Reusing a scalar rest record with a chosen phase
would prove persistence of that chosen record, not its identity with the nucleon. The node
case now isolates the same prerequisite more sharply: stationary reference state, active
maintenance and the whole's held coordinate cannot be conflated.

## Changes and validation

Changes are diagnostic tools and KA README/OVERVIEW/TODO updates. NodeAction and physical
mass/phase definitions remain unchanged because no new PM argument selects their inputs.
No NodeExecution.node, new arbitrary model family, duplicate action definition or retired
implementation is introduced. The report itself is the named-missing-premise result allowed
by the task.

Cheap test: `python3 tools/node_execution_tests.py` (run before Lean).
Lean diagnostic: `lake env lean tools/check_node_execution.lean`, checking the actual maintained
background fixed on the calibrated tick, failure of positive phase at zero energy, relevant
standard theorem axioms and absence of later libraries in its imported environment.
No full build or whole-tree audit is claimed.

Final checks: the Python countermodels and targeted Lean diagnostic both pass. The three
printed source theorems use only propext, Classical.choice and Quot.sound; the imported
environment contains no prohibited later library. `git diff --check` passes. There are no
src Lean changes, and no full build was run.
