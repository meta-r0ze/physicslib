# HadronSubstrate — checked declarations and physical obligations

Per-line/per-part constants are in [HadronConstants](../HadronConstants/OVERVIEW.md).
Open work is in [TODO](TODO.md); decays are in [HadronTransitions](../HadronTransitions/OVERVIEW.md).
The structural review is `tools/hadron_structure_review_report.md`; its cheap checks are
`tools/hadron_structure_review.py`. The mass definitions are unchanged by that review.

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

## Spin: an unresolved joint record

`PairSubRecord.held_on_all_colours` accepts every candidate under a supplied colour-blind
readout. `held_states_need_levels` requires an injective encoding and gives a metadata
cardinality lower bound. Reading levels as lines reserves capacity; it does not fill them or
establish independent registers for overlapping pairs. The same `StateIdentity` result can
apply to a joint whole-held reading; a joint candidate space, update and demand must be supplied.

`PairSpin.alignedPairs` is the canonical triplet-projector sum in a specified total-spin sector.
For three parts its spin-half value is 3/2. Overlapping pair projectors need not commute, so that
sharp sum is not a count of simultaneous classical persisting pair records. The duplicate
`PairSubRecord.alignedPairs` has been removed; `NucleonLedger.spinOccupation` uses `twoS` and the
canonical `PairSpin.alignedPairs twoS 3`.

`flipPrice` retains the borrowed product response reading. No new price is inferred from minimum
line counts. A universal additive pair-only light–strange price with the supplied spin weights
forces Sigma*−Sigma = Xi*−Xi. A joint service law or an additional spin-dependent whole term is
needed to avoid that constraint. The proposed common nine-level baryon reservation and its
occupation are not established by independent-pair encoding bounds.

## Module map

| Module | Checked content | Additional physical obligation |
|---|---|---|
| `Composite` | catalogue lists, additive labels, colour-neutrality predicates | occupied state and colour/readout realization |
| `Nucleon` | three colour-axis slots, absolute charge and baryon labels | carrier modes and common execution |
| `CompositeMasses` | six proposed masses, bounds and radius formula | derivation of the supplied ledgers and radius reading |
| `HadronRest` | six residual coefficient records and value identities | work owner, primitive events, price and dynamics for each coefficient |
| `HadronForm` | catalogue switches, proposed hold/covering and template identities | physical closure, half-step service and ledger allocation |
| `ClosedHold` | `admitted_covers`, bounded `regulates_forced`, cone cardinality | physical displacement law and owned surface; zero flux alone is insufficient |
| `NucleonBase` | cone cardinality and algebraic pair-covering identity | occupied cone and funded covering saving |
| `NucleonInterface` | conditional cone allocation, phase partition and capacity bound; label identities; zero-incident transfer | actual parts, whole, binding, capacity and readout |
| `NucleonLedger` | proposed rows sum to the nucleon ledgers; split-pricing identities; proposed Delta spin increment | primitive ownership, joint spin service and boundary/binding dynamics |
| `MesonMasses` | cell-form identities for the supplied mass formulas | occupation and each residual's mechanism |
| `MesonLines` | ceilings of mass phases, conditional binding fits, pi0 phase partition | actual line modes, mass equalities and reservation ownership |
| `SpinFlip` | algebra of the proposed signed pair-price spectrum | joint spin dynamics and environment dependence; absolute rests |
| `MagneticShare` | magnetic operator counts; equal shares under explicit permutation symmetry; proposed core moments | probe-response operator, symmetry and effective inertia |
| `Occupancy` | minimum-cardinality properties for supplied persistence; carrier-count lower bound under placement assumption | persistence dynamics and placement/occupation map |
| `Particle` | species masses, conserved-label/lighter-final channels and stability within the supplied catalogue | dynamical channel admission and complete final catalogue |
| `ChannelClass` | channel classification from flavour/lepton labels and fastest-class statements | coupling/rate law; labels alone do not establish Margin failure |
| `SpinFlavorMasses` | positive mass differences against selected finals | a dynamical margin model |
| `ColemanGlashow` | identities for supplied one-body plus pairwise accounts | these identities do not validate a universal pair mechanism |
| `EventPassages` | owner/constituent passage counts and conditional event probabilities | physical crossing admission and independent weights |
| `Values` | public mass, radius, template and response exports | inherits the statuses of its owners |

## Ledger placement audit

The nested rules constrain interactions between systems; they are not additional physical
records just because they have names. A subsystem needs six pillars of its own only when an
actual persisting record is specified. The following are proposed placements, not six-pillar
certificates.

| Row | System and role | What is established / what is missing |
|---|---|---|
| Nucleon `hold = Delta^2` | whole occupied region; Capacity account shared by parts and additional interface work | cone cardinality and conditional total phase; physical work distribution missing |
| `reference = -1/D` | shared colour reference; Capacity allocation subject to reversible readout | symmetric share under supplied total/symmetry; funded credit and row identification remain readings |
| `covering = -pi D` | binding Protocol saving in an owned boundary | scalar covering identity and split booking; physical execution, baseline and removed work still required |
| `boundary` | proposed content/electric response, to be constrained by Impedance Matching | the interface Admissible inequality does not derive these coefficients or locate content work |
| `binding` | proposed Toll/Margin residual work | signed cell terms are not duration/feedback laws and do not supply the cone's phase |
| `HadronForm.lineCost` | proposed extra constituent/interface allocation | direction-register cardinality and two returns do not force the factor 1/2 |
| kaon additional `strangeStep` | additional proposed account outside `template` and `Rest` | identity restores the full coefficient chi+sigma; not a proved spin credit |
| `HadronRest` fields | residual coefficients, ownership not yet selected | field names and algebra do not assign whole/part/interface pillars |
| cell `line + upkeep` | algebraic substrate budget decomposition | maximum allowed line phase does not prove occupied saturation |
| `TollGovernor` emission/cycle names | finite event weights and symmetric credits | not the whole's Toll floor or Governor recurrence |
| whole record | collective update with all six pillars if it persists | supplied `w`; no hadron-specific spin/demand/Map/Governor instance |

## Template identities and preserved values

Pion and nucleon formulas are `template + rest`. The kaon identities explicitly include an
additional `strangeStep`: `template + strangeStep + rest`. The half-step template and full
`StrangeCarrier.mesonOccupancy` are alternative proposed account views; finite direction
cardinalities do not select either physical occupation. The Lambda export remains a template
without a derived Lambda rest. `SpinFlip.lambda_rest_systems` identifies the inherited nucleon
rest but does not prove that Lambda inherits it.

The review changes no `CompositeMasses`, `HadronRest` value, strange-step coefficient, magnetic
core value or Delta increment. It corrects demand allocations, removes a duplicate spin count
and marks unproved identifications. All experimental comparisons and structural counterexamples
belong in `tools/` or `e8p`, not in new source constants.

## Coverage and limits

All 28 Lean files in the two library directories are reachable from `HadronSubstrate` and
`HadronConstants`. Their project import closure includes PersistenceMechanics, E8Substrate,
E8Action, E8Constants, ParticleSubstrate, ParticleAction, ParticleConstants and ParticleTransfer.
The review traces the interfaces and physical identifications above; it is not a new proof of
every upstream result or a whole-tree kernel/dependency audit. Source import closure is checked
by the diagnostic. Only targeted Lean checks are run for the changes.
