# HadronAction — checked declarations and physical obligations

HadronAction is the composite's own execution: what the parts, the binding and the whole do, before
any mass is booked. Masses and spectrum are in [HadronConstants](../HadronConstants/OVERVIEW.md).
Open work is in [TODO](TODO.md).

| Module | Checked content | Additional physical obligation |
|---|---|---|
| `HadronForm` | catalogue switches (`Closes`, `Charged`, `lineParts`), hold, covering and its pair-run identity, support dimension of closed/open holds | physical closure, half-step service and ledger allocation |
| `ClosedHold` | `admitted_covers`, bounded `regulates_forced`, cone cardinality | physical displacement law and owned surface; zero flux alone is insufficient |
| `NucleonInterface` | conditional cone allocation, phase partition and capacity bound; label identities; zero-incident transfer | actual parts, whole, binding, capacity and readout |
| `EventPassages` | owner/constituent passage counts and conditional event probabilities | physical crossing admission and independent weights |

## What the composite frame actually supplies

`PersistenceMechanics.Execution.CompositeExecution` contains admitted part executions, a binding
Protocol, an interface and a separate whole execution. Parts may be multi-line; the structure
does not bound each intake by pi. `slack_le` and `own_capacity_needed` are one-line special cases.
`slack_le_budgets` and `own_capacity_needed_budgets` use the sum of arbitrary part intake budgets.
`total_demand_le_capacity` states the exact account: part demands plus additional interface
work fit total part intake plus interface capacity.

The whole's `PillarNecessity.Model` is a field, not a theorem derived from its parts. In
`NucleonInterface.nucleon`, `w` is supplied and `nucleon_persists` requires `w.Persists`.
`HandoffUpdate.closed` is a split-weight identity; it is not the missing six-pillar hadron
instance. Neither the type nor `whole_pillars` forces zero whole demand, a mass ledger, or a spin
readout. The physical ownership and common currency of those demands have to be specified. There is
also no field deriving the whole's update/readout from the part tuple and binding or identifying
their physical clocks. A scalar phase partition does not fill that missing dynamical link.

The support tier in ParticleConstants, "line", is distinct from one principal-phase line. Under the additional
identification theta = ParticleConstants row / Delta, the strange, charm and bottom rows exceed one line.
ParticleConstants `ReadoutScale` preserves common-scale colour ratios; colour isolation does not prove that
constituent work vanishes or that an external probe must read M/3.

## Nucleon whole: pillar and operational-action map

The detailed table, ownership audit and reproducible candidate tests are in
`tools/hadron_action_report.md` / `tools/hadron_action_tests.py`. Here “in Lean” is conditional
on the supplied `w` and `w.Persists`; no nucleon-specific whole execution is constructed.

| Whole pillar | In-Lean slot / necessity | Cited reading; open physical object |
| --- | --- | --- |
| Capacity | `w.model.intake`, `demand`, `reserve_step`; `whole_pillars` | Cone/ledger phase; actual whole intake, reserve and work-debt readout open |
| Margin | `viable`, `radius`, `trace.position`; `whole_pillars` | ClosedHold displacement support; robust collective viable neighbourhood open |
| Map | `reference`, `recordBound`, `mapGain`, `drift`, `record_step` | Joint held orientation; actual restoration update, drift and tolerance open |
| Protocol | `w.model.protocol`, coherence in `w.Persists` | Separate binding coherence exists as an input; physical whole coupling open |
| Toll | `tollFloor`, `AllowedDurations`; `whole_pillars` | Root record tick is calibrated; whole transition and primitive phase price open |
| Governor | `gain`, `capped`, `feedbackBound`, `feedback_step` | Uniform cycle credit is not feedback; nucleon observable and recurrence open |

| Interface rule | In-Lean conditional instance | Open physical identification |
| --- | --- | --- |
| Capacity partitioning | `nucleon_phase_partition`, `total_demand_le_capacity`: part plus additional interface demand | Cone phase vs final ledger, whole work and complete primitive ownership |
| Reversible encoding | Relative labels, `reads_up_to_shift`, invariant three-part triality | Joint colour/spin metadata and its paid restoration operations |
| Impedance matching | `no_flux_admissible` at incident zero | Boundary response/price and the named proton/neutron coefficients |

With a once-per-Delta refresh on the calibrated `ClockScale.recordTick`, f=1/Delta per tick.
The common refresh schedule is still an admission: `nucleon` accepts arbitrary positive tau.
Metadata levels and `ClosedHold` cardinality do not derive K as a complete operation inventory.
The cell Toll fraction does not calibrate c as a phase price. Literal K=1849 and c=tollTerm
would give only 0.000509644 per tick versus the proton ledger phase 42.701225.

The proton/neutron ledgers occupy 13.592222/13.610958 line equivalents, leaving
55.086104/52.555115 electron units of headroom in fourteen pi-Delta lines per refresh.
The existing Delta-from-proton ledger is 2444.050852, or 18.092222 lines, with 122.630346
headroom in nineteen lines. These are reservation gaps, not a derived reserve trace.
The proposed nine-level spin reservation is also distinct from N's 9/2 occupation. Operational action
could equal occupied phase while remaining strictly below reserved capacity; headroom alone
does not disprove that future identity or force a physical accumulating reserve.

`ReserveSelection` proves a conditional route to bounded reserve, but a selected intake
price, fixed-work surplus-undercutting family and reserve/debt identification are not derived
for this hadron. A finite no-spill conserved store is an alternative unproved premise.
Minimizing spent action under an upper budget does not fill capacity. TODO items 1 and 2
therefore need the actual whole update and joint restoration service before occupation can
be selected. No mass changes, pi0 extension or ParticleSubstrate pillar table follow from this pass.

## Corrected phase allocations

For the proposed nucleon cone account, the total phase is Delta per tick. The constructor now
books `max 0 (Delta - sum partDemand)` as additional interface work. With its one-line part bounds
the maximum is inactive and `nucleon_phase_partition` proves part demand plus interface demand
is exactly Delta. This removes the earlier extra booking of the full cone above the parts.
The capacity sufficient condition is now `Delta <= cap + 3 pi`; the lower bound above `10 pi`
uses the total-phase contract and remains valid. The cone-to-final-mass corrections and actual
constituent modes are not selected by this allocation identity.

For pi0 the interface keeps `pion0Overhead = 2 upkeep / Delta`; its two line-phase budgets now
exclude that upkeep: `pion0Beta = (pion0 - 2 upkeep)/(2 Delta)`. `pion0_phase_partition` books the
proposed mass exactly once. The binding-fit theorem remains conditional on supplied light
modes. The charged-meson theorems bound those modes; they do not prove the modes are saturated
or that their demands reproduce the mass without an additional equality.

## Operational-action admission

The nucleon pass (`tools/hadron_action_report.md`) distinguishes root clock, reservation,
occupation and operation count. `Units.line = pi Delta` is capacity per refresh, not full
selected occupation. The existing N and Delta ledgers leave headroom in their minimum integer
line reservations. No mass is changed. Encoding cardinalities do not select paid K, and
`TollGovernor.emissionWeight` does not calibrate c as a phase price. The literal cone-count /
cell-fraction reading underspends the ledger phase by orders of magnitude.

The generic `ReserveSelection` theorem needs selection of intake at fixed necessary work,
a cheaper persistent alternative at every strict surplus, and identification of the conserved
reserve with phase-coupled work debt. Those are open physical admissions. Neither cell-budget
algebra, a finite register nor a uniform Governor credit discharges them; the whole's six-pillar
map is above.
