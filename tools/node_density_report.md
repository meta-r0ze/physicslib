# Node density grain and the local assembly obstruction

Starting revision: 0a979efb. No generator, measured constants, stream order or phase price
is selected. Scope: InducedWhole/StationaryParts and ParticleAction's node modules and their
existing project imports. Other concurrent Flavor changes are outside this change.

## Result and obstruction

DensityGrain proves density_update, density_lumpable, density_iterate, column_update,
column_lumpable, born_from_columns and trace_preserved. For every unitary on an admitted
amplitude carrier, rho = vv† descends by U rho U†. Indexed column projectors descend under
left passages, and their diagonals recover NodeRecord's Born weights. Uniqueness is on the
observed image by InducedWhole.lumpable_iff_unique_update; readout_iterate transports traces.
These statements do not require choosing H. Zero vectors are included algebraically;
interpreting a density as a normalized ray needs nonzero normalized content.

There is a dimensional/locality premise before applying this to the requested node.
Three independent scalar class amplitudes admit only separate phases, giving a diagonal
three-class update. Three independent vector/qutrit services have a larger joint state.
Selecting each service's class component does not intertwine arbitrary local unitaries.
The cheap test gives equal selected initial density matrices and unequal next ones after
an entirely local swap. Thus that selected three-class grain has no autonomous whole under
those local rules. Covariance of an already supplied three-class U does not prove an assembly
from independent services. A mixing U that reads all three amplitudes cannot silently become
three componentwise local rules.

Explicit counterexample: service 0 is respectively (1,1,0)/sqrt(2) or
(1,-1,0)/sqrt(2), while services 1 and 2 are their own basis vectors. Selecting component i
from service i gives (1/sqrt(2),1,1) in both cases. Swapping coordinates 0 and 1 locally in
service 0 gives first component +1/sqrt(2) versus -1/sqrt(2); the off-diagonal rho[0,1]
therefore differs. The attached reference is unchanged. If physical node admission excludes
that local rule, its exclusion and assembly intertwiner must be derived; this example does
not claim that every physically admissible node fails closure.

NodeDensity.node therefore implements the restricted scalar-service ofCoarse path, parametric
in admitted local executions, amplitude maps, phases and exact reference fixation. raw_step
and local_lumpable are proved from those componentwise rules; node_linked proves WholeLinked.
This is a family of concrete quotient constructions, NOT a completed arbitrary mixing-node
physical model. The Interface, binding, physical read model and trace realization remain inputs.
The missing premise for the requested unrestricted instance is a physical invariant carrier
and equivariant service-to-collective assembly.
There is also a family-level restriction: updates confined to different independent part
coordinates commute. If an onto q intertwines each such update S_i with a whole passage T_i,
then T_i T_j q = q S_i S_j = q S_j S_i = T_j T_i q, so T_i and T_j commute on the observed
image. Thus noncommuting one-reference passages cannot all be assigned to different isolated
service coordinates through one fixed lumpable readout. This is an algebraic obstruction,
not a new Lean theorem here. A physical transport/shared-carrier or binding execution and its
local ownership contract would have to supply the missing coupling; a coarse controller
cannot supply it. Keeping the full joint local state is always
closed; its image density is another sufficient refinement when a joint linear carrier has
been admitted. Neither selects a three-class carrier or its smallest physical dimension.

## Grain and smallest refinement

Born matrices alone fail closure: the same reference-fixing H and ZH in the 0a979efb
counterexample have equal Born readings, but a following H distinguishes them. The test
repeats this exact construction. Indexed column projectors retain the interference information
needed for every left passage; independent right-column phases remain irrelevant.

For a fixed reference r and the entire OneClassNode(U,r) family, full rho is larger than
needed for future Born observations. NodeDensity.referenceGrain retains the population at r
and the complement's 2x2 density. reference_amplitude, complement_update and
referenceGrain_lumpable prove closure. Cross-block coherences are unobservable by this family.
For the full fixed-r U(2) family this is minimal up to encoding: basis and real/imaginary
superposition probes reconstruct every complement-density entry, while the reference
population is already observed. A smaller admitted subset can have a still smaller grain.
The scalar diagonal specialization already closes on Born populations.
Cumulative records starting at identity under a single fixed-r family already have each
column in one block; there the smaller grain is only a re-encoding of reachable column
projectors. Reference-changing passages can restore cross-block information; they require
the handoff admission rather than a claim that one fixed-r family permits all probes.

For unrestricted unitary future probes, Born tomography recovers all rho entries (basis,
real and imaginary two-coordinate probes), so rho is the smallest refinement retaining all
those observations, up to encoding. The same reasoning applies columnwise to cumulative
records. These tomography minimality arguments are mathematical readings here, not new Lean
minimality theorems. The checked futureReadout/future_minimal theorems characterize the
coarsest refinement for a specified fixed update; arbitrary families require all finite
admitted words, rather than assuming one update generates them. The physical family remains
open, so no universal claim that rho is the minimal node record is made.

## Stationary reference and ownership

StationaryRealization adds actual substrate, start, tick, reserveRead and reads_trace to the
existing stationary account. frozen uses a local clock plus an unchanged payload; it does not
invent Map or Protocol for a zero mode. WithStationaryParts.JointState/jointTick join the host
and each stationary realization componentwise. NodeDensity.referenceRealization carries e_r
with a frozen amplitude; reference_tick_fixed proves exact fixation. fixed_reference gives
OneClassNode for the scalar phase family when phase r = 1. attach_reference_linked proves
that the extended joint system still maps onto the host's derived whole. No part reads the
coarse coordinate or another part's state.

This realizes the canonical VacuumCell(1,0) resource trajectory, not an inferred repair
program. A loaded n-line reference still owes w <= n*pi by NodeLaws.reference_service_iff.
The present payload is external stationary metadata; sharing host resources or identifying
it with NodeBoundary's Sites wall still needs the physical ownership/encoding map.

NodeAction.density_work_by_owner specializes classifiedCycle/coarse_work_by_local_owner:
whole work = the sum of original-owner prices for actual occurrences whose before/after
rho differ. It is a reporting subtotal, not an additional paid actor. Both-changing operations
are counted once; coarse-preserving operations remain in the complementary account. Primitive
occurrences, intermediate states, prices, clock and their actual execution/ownership are still
supplied. NodeAction.action_eq_work remains the calibrated inventory/debt bridge. The whole's
substrate, induced update, start, linked trace and classification split are derived; equality
of its supplied Model.demand to that local subtotal is still a physical read-model admission.
There was no remaining NodeAction theorem charging an independent whole to retire.

Density forgets a common phase: exp(i theta) v and v have the same rho. A primitive that
only advances that phase is coarse-preserving, even if its part account owes positive
refresh/Toll work. Therefore a ray whole's coarse-changing subtotal cannot automatically be
identified with ModeRecord's absolute eigenphase demand. Intermediate occurrences may move
rho and return within a tick, so the classification uses actual primitive before/after states,
not just tick endpoints. An absolute-phase comparison would require a relative reference/
metadata reading sensitive to it and a corresponding local-work identification. It must not
be restored as an extra whole bill.

## Order

passageRecord folds chronological passages by left multiplication; append_passage proves
the next update is U times the preceding cumulative product. The index in columnRays labels
input columns, not historical time. The record can distinguish the three forward-compatible
reference orders (2,1,0), (2,0,1), (1,2,0), and the random one-class test does. It cannot
always do so: identity/commuting/cancelling passages coincide. The restricted scalar local
node has commuting diagonal updates and supplies no order selection. Physical handoff,
entry/exit slots and reference-to-service mapping remain necessary; no order is fitted.

## Whole pillar and interface transfer

| Item | Object/status | Remaining identification |
| --- | --- | --- |
| Capacity | Open | Physical intake, reserve and local-work Model.demand; no line saturation follows |
| Margin | Open | Robust viable neighbourhood and registration tolerance |
| Map | Open | Physical reference/target, normalized record content and drift |
| Protocol | Open | Drives and drift of the coarse read model |
| Toll | Inherited tick, conditional | Positive supplied clock must be the model tick; no primitive price inferred |
| Governor | DensityGrain.trace_preserved | Unitary norm/trace is bounded; identify it with model feedback, not work debt |
| K1 Capacity Partitioning | classified partition and density_work_by_owner proved | Complete physical inventory, capacities and prices |
| K2 Reversible Encoding | Density quotient and cumulative column-projector closure proved | Physical metadata storage/recovery; quotient alone is not reversible encoding |
| K3 Impedance Matching | Existing NodeBoundary laws retained | Physical service ports/wall map, interface budget and handoff clock |

No claim of CompositeExecution.Persists or all six pillars is inferred from covariance.
A positive inherited tick and bounded trace are transfer candidates, not proofs of arbitrary
supplied Model fields. The node factory's model, binding and Interface remain explicit inputs.

## Nucleon and nucleus

Both need their own locally invariant joint carrier, admitted local rules and equivariant
coarse assembly before this density construction applies. They also owe reference/interface
metadata, the physical coarse read model, local occurrence inventories/prices/clock, and its
work-demand identification. A selected whole mass/phase or sum of part bills cannot substitute
for those maps. No measured masses or existing mass readings changed.

## Checks

Cheap tests precede Lean changes: tools/node_density_tests.py passed (seeded random covariance,
global-phase invariance, Born nonclosure, local scalar closure, independent-qutrit assembly
failure, smaller fixed-reference grain, independent-service commutativity and all three
cumulative orders).

Targeted `lake env lean` checks passed for StationaryParts, DensityGrain, NodeDensity and
NodeAction, writing only their requested module artifacts. NodeLaws was also checked to
regenerate a dependency artifact removed during concurrent repository work. No full build
was used. tools/check_node_density.lean audits the new declarations and the
node import closure. The audit passed: 64 new declarations use only propext,
Classical.choice and Quot.sound; the node imports no later particle libraries. The audit
uses owning-module declaration tables rather than traversing all imported constant bodies.
It checks loaded declarations, not a fresh rebuild of concurrent unrelated E8/Flavor edits.
