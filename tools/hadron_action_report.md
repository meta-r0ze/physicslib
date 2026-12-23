# Surplus selection and the nucleon whole

Source reviewed: physicslib `main`, starting at `34c72784501e162e5a683ed3e4e435ba6e2e28d7`.
This pass reads AGENTS, SCOPE, tools/ai_lint, the HadronSubstrate and HadronConstants
README/OVERVIEW/TODO maps, and tools/node_action_report.md before changing proofs.
The generic dependencies inspected include PillarNecessity, FloorSelection, Selection,
WorkSelection, LawSelection, MinimumMargin, CapacityPartitioning and OperationalBilling.
The physical case is the nucleon; the Delta row is its existing spin-increment check.
No new pi0 execution or KA pillar table is attempted: the physical premise in Part A
and the nucleon execution remain open. No mass definition or value changes.

## Part A: what selection can actually establish

**There is a conditional selection theorem, but no existing PM definition supplies its
physical surplus-removal premise for these applications.** The missing premise has two parts:
which supplied quantity is priced, and which cheaper *persistent* alternatives exist
at fixed necessary work. The resource reserve must then be identified with the billing
bridge's unwrapped debt; the six pillar names do not make this identification.

`PillarNecessity.Capacity` is `demand <= intake`. `Viable` requires reserve >= 0;
`Model.reserve_step` is exactly `r(t+1) = r(t) - demand + intake`. There is no upper
reserve bound. `RestExecution.trace` is an actual counterexample within the admitted
model class: `r(t)=t*(pi-theta)` persists for `0<theta<=pi`, while feedback remains 1.
For theta<pi reserve grows indefinitely. Governor controls another state field.

The existing selection results have narrower conclusions:

| Candidate | Actual result | Why it does not bound this surplus |
| --- | --- | --- |
| `Selection.selection`, `selection_principle` | Higher supplied asymptotic cost rates lose relative survival weight | An asymptotic ranking is not exact finite-time minimization, a candidate family, or a reserve bound. Positive finite weights also need not vanish exactly. |
| `FloorSelection.Selected` (Economy) | A persisting option minimizes the supplied price over supplied persisting options | It neither identifies price with intake nor proves that surplus can be removed. Minimizing spent action under an upper budget need not fill that budget. |
| `WorkSelection.maximum_rate` | Maximal throughput for fixed work in its fluid feasible family | `Feasible` already assumes bounded service queues. Saturating its normalized throughput budget does not derive that hypothesis or identify coherent phase with the supplied workload. |
| `LawSelection` | Uniform normalized event probabilities minimize specified return costs | Normalization is an input on probabilities, not a conserved store bound. |
| `MinimumMargin.cheapest_saturates` | Cheapest correction gain saturates the supplied disturbance-response tolerance | This concerns record-error response, not resource reserve or phase debt. |
| Finite register | A finite set of states | A bounded physical reserve readout, exact conservation and absence of overflow/spill still have to be supplied. Finite cardinality alone gives no reserve currency or recurrence. |
| `PillarNecessity.Governor` | Capped feedback or gain <= 1 | The recurrence bounds feedback, not reserve; no feedback/reserve coupling is defined. |

### Proved generic step

The new canonical floor consequence is
`FloorSelection.selected_eq_floor_of_surplus_undercut`:

- all persisting options have price >= F;
- whenever a persisting option has price > F, some persisting option is cheaper;
- o satisfies the existing `FloorSelection.Selected` predicate;
- therefore price(o)=F.

The strict-surplus undercut hypothesis is **new and explicit**, not a consequence attributed
to Economy. It is weaker than supplying a particular alternative exactly at F, but selection
existence is still a hypothesis. Discrete supplies can select a minimum above F: for demand
1.5 and admissible supplies 1,2,3 the minimum persistent supply is 2. Conversely a continuum
with an unattained floor may have no selected option at all.

`PersistenceMechanics.ReserveSelection` applies this to a family of actual
`PillarNecessity.Model`s with one fixed required demand:

1. `selected_intake_eq_demand`: `Selected Persists intake` plus persistent strict-surplus
   undercutting implies intake=demand. The floor is derived by `capacity_necessary`.
2. `selected_reserve_bounded`: the exact reserve recurrence then gives
   `0 <= reserve(n) <= reserve(0)` (indeed it is constant). This reuses the canonical
   `CapacityPartitioning.constant_drift_formula`.
3. `operational_action_eq_phase`: if this selected reserve is the billing cycle's debt
   at cycle boundaries, the clock is common, primitive prices are calibrated and the local
   phase-arrival/priced-service recurrence and cycle links hold, the existing
   `OperationalBilling` theorem gives `OperationalClock.demand c K f = phase`.
   Inventory completeness and physical ownership still require the existing realized-inventory
   contract when applying the result to actual operations.
4. `finite_reserve_balances`: alternatively, actual persistence plus an upper bound on
   this exact conserved reserve forces intake=demand, reusing canonical zero drift. This is
   a conditional finite-store result, not a derivation from the Capacity pillar.

A capped store with discarded input obeys `r'=r+intake-demand-discard`, so boundedness
only forces mean intake = mean demand + mean discard. The cheap test has intake 2,
demand 1, capacity 3 and 97 discarded units after 100 ticks. Such a store cannot be silently
substituted into the exact no-discard model theorem.

Budget saturation and billing equality are different claims. It is consistent to have
`cKf = phase < budget`: unused reserved capacity need not be supplied, occupied or paid.
The line headroom below therefore does not disprove a future operational-action/phase
identity. An upper budget inequality alone supplies neither a minimum required paid workload
nor the physical phase reading of that workload. Selecting a least feasible supply can
remove excess *delivered intake* while leaving unused *available capacity*.

The signs matter. Resource reserve accumulates *supply minus work*. Billing debt accumulates
*phase arrivals minus paid operations*. Both have a lower bound, but neither lower bound gives
an upper bound on the other. `hreserve` and the local billing recurrence in the new theorem
are separate physical premises. Selecting intake is also not justified by selection of spent
action unless the application proves that these are the same price on its candidate family.

Thus Part A closes the **conditional mathematics**, while the sought selection mechanism
remains open: derive the fixed-work alternative family, selected price, and conserved
debt/readout identification (or an actual finite no-spill store). No existing theorem was
found that discharges them for a node or a hadron.

## Part B: the nucleon whole

All six slots exist in an arbitrary admitted `w.model`. `NucleonInterface.nucleon` accepts
`w`; `nucleon_persists` assumes `w.Persists`. `CompositeExecution.whole_pillars` consequently
proves six necessities of the supplied whole. The generic constructor remains available for transitions.
The later catalogue instance `slotNucleon` supplies the missing rest-clock link
(`slot_linked`, `slot_pillars`). See HadronAction OVERVIEW for the operation
inventory and the remaining service assumptions. The following separates the
in-Lean conditional structure from cited physical readings and open realizations.

| Whole pillar | Lean object / conditional result | Cited reading and missing nucleon realization | Status |
| --- | --- | --- | --- |
| Capacity | `w.model.intake`, `demand`, `reserve_step`; `Capacity` via `whole_pillars` | Cone/ledger as occupied demand; fourteen lines as a ceiling. Actual intake, reserve and its phase-debt identification are missing. | In-Lean conditionally; physical reading open |
| Margin | `viable`, `radius`, `trace.position`; `Margin` via `whole_pillars` | `ClosedHold` supplies a specified displacement support and tier cutoff, not the whole's robust viable neighbourhood. A mass gap alone is not this Margin. | In-Lean conditionally; whole realization open |
| Map | `reference`, `recordBound`, `mapGain`, `drift`, `record_step` | A joint held orientation is a candidate collective record. Encoding levels and `alignedPairs` give no whole restoration law, drift or tolerance. | In-Lean conditionally; cited orientation reading open |
| Protocol | `w.model.protocol`; coherence in `w.Persists` | `binding : Q` has its own separately supplied coherence. It does not construct or identify the whole Protocol. | In-Lean conditionally; physical coupling open |
| Toll | `w.model.tollFloor`, `AllowedDurations`; positive floor via `whole_pillars` | `ClockScale.recordTick` gives 1/Delta electron-time units for the calibrated record reading. A cell event fraction is neither this duration floor nor a calibrated operation price. | In-Lean conditional floor and clock theorem; whole transition/price open |
| Governor | `gain`, `capped`, `feedbackBound`, `feedback_step` | `ImpedanceTerms.governor_baseline` is a uniform specified credit. No nucleon feedback observable or recurrence identifies it with Governor or caps reserve. | In-Lean conditionally; whole feedback open |

The whole need not be a one-line record. On the mass/phase reading the nucleon phase is
about 42.7 per tick, greater than pi; a principal-phase one-line model cannot carry this
unwrapped demand. Fourteen is a conditional minimum aggregate capacity count, not fourteen
constructed persistent line records. Finite spin metadata does not change that fact.

### The three interface rules

| Rule | Existing object and checked consequence | Missing physical admission | Status |
| --- | --- | --- | --- |
| Capacity partitioning | `interface.overhead`, `capacity`, `slack`; `total_demand_le_capacity`; `nucleon_phase_partition` books part demand plus additional interface demand = Delta | This is the cone's Delta per-tick account, not the final ledger's approximately 42.7. Part modes, nonnegative physical interface resources, whole work and signed credits need one execution. | In-Lean conditional allocation; ledger/whole identification open |
| Reversible encoding | `label`, `ref`, `differences`, `reads_up_to_shift`; nucleon ZMod 3 labels and invariant three-part total | Physical joint colour/spin state and retained metadata, restoration operations and price. A reversible static label map does not schedule them. | In-Lean label encoding; joint record realization open |
| Impedance matching | `incident`, `reserve`, `source`, `load`; `transfer_admissible`; `no_flux_admissible` at incident 0 | Actual boundary flux/readout and funded work yielding the proton/neutron boundary coefficients. Zero incident admissibility imposes no boundary displacement law or emission price. | In-Lean zero-incident case; dynamical boundary reading open |

### Operational action and line check

Clock normalization supplies a root tick of duration 1/Delta. **If** a specified operation
inventory refreshes once per Delta ticks on that same clock, f=1/Delta per tick. Neither
that clock theorem nor a static held-region count proves that every held level executes
one paid operation per refresh. The nucleon constructor still accepts arbitrary positive tau.

K remains open. `ReversibleEncoding.levels_needed` / `held_states_need_levels` lower-bound
metadata cardinality; `capacity_of_levels` bounds a specified reservation;
`occupied_le_reserved` bounds a supplied occupation by it. `ClosedHold.closed_hold_card`
counts Delta^2=1849 held spacetime events under its support identification. No bijection
identifies these with a complete inventory of paid primitive operations. `alignedPairs`
is a quantum projector sum; it is not a classical census of independent pair records.

c remains open. `TollGovernor.emissionWeight = tollTerm` is a finite event fraction. To
use it as a phase price one must specify trial versus successful-event counting, the
primitive paid operation and the conversion to the common phase currency. Applying the
fraction again to already successful/weighted counts would double-weight it.

The following are **candidate-reading diagnostics**, in electron-mass units per refresh,
using the existing proposed ledger and line = pi Delta = 135.088484104. No measured input
or fitted parameter enters this test.

| Existing ledger | Value | Occupied line equivalents | Minimum integer line capacity | Unoccupied headroom per refresh |
| --- | ---: | ---: | ---: | ---: |
| Proton | 1836.152673444 | 13.592222058 | 14 | 55.086104017 |
| Neutron | 1838.683662034 | 13.610957842 | 14 | 52.555115427 |
| Delta from proton ledger + 9/2 lines | 2444.050851914 | 18.092222058 | 19 | 122.630346069 |

None fills its minimum integer whole-line capacity. These gaps are reservation headroom,
**not a proved growing physical store**: intake has not been identified with the reserved
capacity. If such capacity were continuously supplied with no spill in the exact reserve
model, the gaps would accumulate; a finite-store interpretation would then fail.

The literal trial reading K=1849, c=tollTerm, f=1/43 gives 0.000509643555 per tick.
The ledger phases are 42.701224964 (proton), 42.760085164 (neutron), and 56.838391905
(Delta). This reading neither reproduces the phase nor fills the line capacity. Because c
has not been calibrated, this tests that proposed identification, not a derived Toll law.
Setting K=mass/c just solves the desired equality backwards; it derives no operation census.

The spin reading occupies 9/2 lines for N and 9 for Delta under a proposed common nine-level
reservation. The N reading leaves 9/2 of those reserved line equivalents unoccupied; even the
common reservation has not been derived for overlapping pair records. The N spin work is
proposed to be inside its existing ledger. Adding another 9/2 lines to N would double-book it.
The Delta diagnostic uses the existing *difference* of occupations only.

### Ownership and row placement

`OperationalBilling.Cycle.owner` gives each *listed* operation one owner;
`accounts_total` / `parentDemand` sum that partition. This cannot establish completeness
or physical disjointness of a proposed inventory. `CompositeExecution` does not currently
supply such an inventory or a map from whole work to the part/interface ledger.

| Row / work | Proposed owner | What is actually established / missing |
| --- | --- | --- |
| Actual constituent advances | Parts | Supplied `LightParams.record` demands; no selected physical q/tau/readout here. |
| `hold = Delta^2` | Whole occupied region, distributed across parts and additional interface work | Count and conditional cone phase. It is not an extra bill above those demands. |
| Additional cone overhead | Interface | Constructor subtracts part demand once; scalar non-duplication is proved. No complete physical operation partition. |
| `reference = -1/D` | Shared reference saving in the encoding account | Symmetry/total hypotheses give the share; actual baseline, owner and removal of paid work are open. |
| `covering = -pi D` | Binding/whole saving relative to pair baseline | `nucleon_split` gives a supplied SplitPricing identity, with dynamical pair/whole costs as inputs. The actual removed operations remain open. |
| `boundary` | Interface transfer/whole boundary response | Named coefficients; no actual boundary primitive execution. |
| `binding` Toll/Margin residual | Interface/binding proposal | Positive small scalar residual; it supplies neither the cone lines nor whole Toll/Map/Governor dynamics. |
| Held spin and restoration | Whole, or persistent pair subsystem if separately proved | No joint service schedule or disjoint physical pair inventories. Reservation is not another owner. |
| Whole update | Whole account, or already funded shared work | Supplied w, with no demand identification. Appending the full whole demand can double-charge; omitting it can miss work. Prove which physical operations are shared. |

A Cycle requires nonnegative primitive prices. Negative reference/covering rows must be
realized as removal/sharing of a funded nonnegative baseline, not negative-price operations.
Neither a numeric row identity nor tags on a disjoint sum proves this physical funding.
The interface's impedance reserve is also a separate scalar from w.model's resource reserve;
there is no identification with work debt or reserved spin levels.

## What this settles and what remains

HadronSubstrate TODO 1 must start with the actual nucleon whole and one common operation/phase
readout, then establish a physically selected intake or a finite conserved store. Neither
fourteen lines nor an invocation of Economy supplies it. TODO 2 cannot derive occupation
from levels alone: it needs the joint spin state, restoration work and service law with
spectator/whole dependence and ownership. The scalar Delta difference does not fill that gap.

Changed Lean: the floor consequence, the generic ReserveSelection module and its root export.
Changed maps: PersistenceMechanics, HadronSubstrate and HadronConstants OVERVIEW/TODO, plus the
named-premise registry and generic README note. No hadron price, mass, spin coefficient or
node execution is replaced. No retired implementation is introduced or retained alongside
a second definition of selection, operational action or queue balance.

The main unresolved structural issue is the separation between independent admitted whole
and parts: static ledger algebra does not make them one machine. Even a genuine minimum
supply theorem will not choose event order, primitive Toll currency, spin duty, or a funded
negative credit without the actual update and readout. Conditional mathematics is now
explicit; Part A's physical selection premise and the nucleon remain open, so the gated
KA table and pi0 case stay deferred.

## Validation

Reproduce the cheap tests with
`python3 tools/hadron_action_tests.py`; the Lean diagnostic is
`lake env lean tools/check_reserve_selection.lean` after the two edited module artifacts
are current. These checks are targeted, not a full build or a whole-tree kernel audit.

### Completed check record

- Cheap structural tests were added and run before any Lean edit; the final Python run
  passes persistence/price/discrete-supply/spill countermodels and all ledger diagnostics.
- Individual `lake env lean -o ...` checks pass for FloorSelection and ReserveSelection;
  `lake env lean src/PersistenceMechanics.lean` passes the changed root export.
- `lake env lean tools/check_reserve_selection.lean` passes, including the discrete-supply
  counterexample. All five new theorems depend only on propext, Classical.choice and Quot.sound.
  The diagnostic also checks the actual imported environment has no downstream PM library.
- The source import graph has 12 project modules in ReserveSelection's closure, all generic;
  the new module is reachable from the generic root. HadronSubstrate and HadronConstants have
  551 and 459 project modules in their source closures respectively; NucleonLedger is
  reachable and the constants closure contains no later composite library. This is a source
  reachability/boundary check, not a claim to recheck all those imported proofs.
- `git diff --check` passes. No full build, whole-tree AuditStrict or whole-tree
  AuditDependencies run is claimed. Hadron sources are inspected and their ledgers exercised
  numerically; their unchanged transitive Lean proofs are not rebuilt in this pass.
