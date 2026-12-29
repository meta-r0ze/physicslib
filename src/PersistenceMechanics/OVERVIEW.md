# Persistence Mechanics: Lean

| Module | Paper | Content |
|---|---|---|
| `Pillars`, `PillarNecessity` | generic discrete model | Canonical failure mechanisms. A combined state carries reserve, viable position, corrected record and feedback; Protocol is a `ProtocolReading` slot (scalar `Exchange` replicas or `UnitaryProtocol`); positive-duration schedules carry a time-cost floor. `six_necessary` derives all six mechanisms from robust infinite viable lifetime. `point_viable_not_persists`: a single-point viable set in a line leaves no Margin. `drift_le_gain_bound`: a persisting record's drift is at most `mapGain * recordBound` (Map's gain covers the drift). `witness_persists` proves the model class is nonempty. Constant intake/demand, positive record drift, unequal replica drives, positive initial feedback, positive disturbance radius and robustness over every admitted clock are explicit restrictions. This is necessity in this model class, not completeness or sufficiency. |
| `PillarSufficiency` | generic discrete model | The converse of `six_necessary`, with each pillar given its size (`Held`). `persists_iff_held`: a model persists exactly when all six are held. `no_seventh`: any requirement every persisting model meets follows from the six. `none_redundant`: each can fail alone. The Governor's size is `\|gain\| ≤ 1`, since an overcorrecting negative gain also runs away. For any system (`Completeness`): keeping a constraint under every disturbance is providing it and defending it (`always_iff`), so three constraints give six roles (`persists_iff_six`), with no seventh (`no_seventh_role`) and neither role replacing the other. |
| `Distinguishability` | generic discrete model | One definition behind the three constraints: a system persists while it can be told apart from its environment, from another start and from its last state. An occurrence has only these three coordinates (`differ_somewhere`), and `persists_iff_six` gives the six roles. Telling starts apart is an injective update (`starts_apart_iff`). A finite, conserving system returns (`returns`), so a refresh cycle is a consequence. No coordinate is covered by the other two (`each_alone_fails`). Finite size is not derived. |
| `Growth` | generic discrete model | `survivor_common`: a shared cost drops out of selection, so selection does not see growth. `repeat_or_grow`: under the three requirements a history returns or its cost passes every bound. `reverse`, `both_ends`, `orbit_minimum`: a nonreturning orbit grows in both directions from a least cost. `nonshrinking_returns`: a globally nondecreasing cost forces recurrence. `decay_grows`: a part lost for good makes the whole grow. `smooth_iterate`: the logistic equation never overshoots. `late_error`, `late_holds_iff`: the logistic map is a correction with gain `r − 1`, stable for `1 < r < 3`. |
| `Population` | any closed world with an update that loses nothing | The number of separate records does not change in time and has a top (`same_number`, `room`). A shared part that changes makes two records parts of one (`shared`). Fusion leaves a rest (`fusion`) |
| `Upkeep` | any ledger of intake and demand | A record lasts exactly if its demand is not above its intake (`regimes`). On finitely many states the two are equal, so nothing is saved up (`finite_saturated`, `no_store`). In a closed collection no bill that uses up a stock is paid for good (`closed_bill`) |
| `JointParts` | any two parts of a joint state | Entangled parts can each be held (`held_iff`, `dressed_held`). `Population.Separate` does not count them (`not_separate`). Rates add for each state, so entanglement alone saves nothing (`bill_adds`), and the rate of the whole is kept (`rate_kept`) |
| `HeldRecord` | any update on finitely many indices | The test of a held record reads the state and the update alone: something is there, it turns at one rate, and it needs both of its parts (`Held`). A held state does not move (`never_moves`) and its place is not chosen (`shifted`). Side by side the rates add and each keeps its own pair (`Held.left`, `Held.right`) |
| `Direction` | any two parts that exchange by a step that loses nothing | Which way an exchange goes. The gain of a part has a phase term, of first order, and a room term, of second order (`gain`). With equal weights the phase alone decides (`even_weights`, `both_ways`). With no phase the net flow is to the emptier part (`no_phase`). `n` neighbours in step drive `n²` times as much as one (`in_step`). Back and forth is no record, and the even mix is one (`mix_held`, `mix_still`) |
| `KeptMove` | any states, a step that undoes itself, any reading | Do the step if the reading stays, and nothing if not. This loses nothing and is the only such rule (`kept_back`, `kept_only`). So Conservation can make a condition |
| `CoherentRecord` | any Hilbert space with a basis, any unitary tick | When an amplitude lasts. Four forms of one condition: a finite store for each error (`Held`), a compact history (`held_iff_compact`), coming back with a longest wait (`held_iff_returns`), made of states that only turn their phase (`held_iff_still`), and finite rooms that the tick keeps (`held_iff_rooms`). `all_partly_iff`: if each state keeps any share in a finite store, each is held for each error. |
| `RecordBounds` | the same with a price | A budget gives a bounded mean, and this gives a finite store. No way back holds: `no_top`, `held_without_mean`, `partly_not_held`. `mirror`: no classical price is kept and each state comes back. `price_far`: a small error can read as any price. The identification of the record is a premise. |
| `Capture` | generic discrete model | What can form can break. `no_entry`: with an update that merges no states, a finite set that nothing leaves is a set that nothing enters. `visit_ends`: a visit from outside ends within as many ticks as the set has states. `settles_never`, `lasting_needs_loss`: a new thing that lasts needs something that goes away for ever. The states are those of the whole. |
| `CausalityReadings` | generic discrete model | Three forms of Causality: each state has a history, each tick changes the state, the system is not static. The first alone allows an update that does nothing (`history_allows_static`). If no states merge, the last two are one for a closed system (`once_is_always`), and not for a part of it (`part_can_wait`). |
| `Turning` | generic discrete model | A growth rule that loses nothing breaks Causality alone. One direction bit repairs it, for every such rule (`turn_bijective`, `requirements`). Flipping the bit runs the update backward (`flip_turn`). If the rule always adds size, every history turns once and then grows without bound (`turns_in_time`, `grows`). It persists and has the six roles if its region may grow (`persists`, `six_roles`), and it leaves every fixed region (`leaves`). It sets no rate. |
| `Room` | generic, finite sets of states | Growth and decay use the same mathematics. `growth_form`: steady growth is exponential, as steady decay is. `share_balance`, `more_room_wins`: with an update that runs the same way backward, change goes toward the set with more states. `one_more_site`, `unused_site`: a new site with `q` states is added `q` times as readily as it is removed, so a site that can only be empty gives no net growth. `free_movers`, `push_bounds`: `N` free things on `n` sites push for room as `N/n`, a pressure. Reading a share as a rate needs equally likely states. |
| `TimeDirection` | generic, finite sets of states | A tick has no way of its own. A reading of a system has one: toward more entropy, the logarithm of the number of states with that reading. The odds of there against back are `e^(ΔS)`, exactly (`odds`, `forward_iff`), and they are the same if time is run the other way (`same_backward`). A part is held against its way only if the rest gains more (`paid_iff`). In a finite whole no reading goes up for ever (`no_clock`). Entropy gives the direction and not the tick (`steady_has_ticks`). |
| `DecayRoom` | finite-dimensional isometry | `one_slot_each_tick`: a decay that keeps its law for `T` ticks needs `T` slots, whatever its rate. `finite_no_law`: a finite whole keeps no decay law forever. A slot is a state, not a site. |
| `ExponentialFilter` | §4.1 | `P(T) = exp(−∫h)` solves the hazard equation `P' = −hP`; cost-proportional hazard gives `exp(−βS)`; survival over consecutive intervals multiplies; the discrete filter `q^N = exp(−βS)` with `β = −ln q / c₀`. |
| `Rates` | §4.1 | `survive` specializes the general filter to a constant hazard. `survival_const` gives the exponential formula. `parallelRate` sums channel hazards. `meanLife` is the positive-rate survival integral. `zero_rate` gives survival one at all times. |
| `HazardForm` | §4.1 | The cost-proportional hazard with a common `β` is derived: if survival depends on a history only through its accumulated cost (one function `F` for all histories), survival over consecutive stretches multiplies, and more cost never raises survival, then `F(S) = exp(−βS)` for one `β ≥ 0` and the hazard is `βZ`. For integer (transition-count) cost the first two suffice. |
| `Selection` | §4.2–4.4 | Distribution conditional on survival, relative odds, **Proposition (Selection by Operational Action)** with `S_i(T) = s_i T + o(T)`, selection timescale `1/(βΔs)`. |
| `Gibbs` | §4.2 | Finite survival weights `exp(−βS)` at equal priors: positivity, ratios, ordering, a finite penalty never deletes a history; the β → ∞ limit concentrates uniformly on the minimum-cost histories. Moved from Paper II (`Survival`, `Concentration`). |
| `ChannelMeasure` | generic interface | finite `ChannelMeasure`, `total`, `probability`, `probability_sum`, `probability_nonneg`, `subsetProbability`, `subsetProbability_nonneg`; channel-counting measure over an arbitrary finite label type. |
| `MarginCorrection` | generic interface | supplied `correctedWeight`, `correctedRate`, positivity; substrate margin correction interface. |
| `InformationTransfer` | generic interface | `TransferMode` (`conduction`, `promotion`, `jump`), `TransferChannel`, amplitude/rate, admissibility; Paper V transfer classification. The E8 instance is E8Transfer. |
| `EffectiveAction` | generic interface | `amplitude = exp(iφ − (β/2)S_cost)`, `amplitude_normSq = exp(−βS_cost)`, `width = β·cost/time`, `decoherenceRate`; physics `S−iΓt/2` form. |
| `CoherentAction` | generic interface | `phaseWeight = exp(iφ)`, `costWeight = exp(−βC)`, `combinedWeight`; phase has unit modulus, cost carries attenuation; `qualityFactor`. |
| `ReadSurvival` | generic interface | A reading of duration `τ` needs the record to survive it: `survival = exp(−rτ)`, expected completed readings `q/(1−q)` (`expected_reads_eq`); `unread_of`: with `rτ > log 2` fewer than one reading completes, so the channel does not read the record. |
| `DecayChannel` | generic interface | Six-pillar transition channel (one slot convention for every library; see the module table): `capacity`, `map`, `protocol`, `governor`, `toll`, `margin`, plus `action`; `rate = β·toll·capacity·map·protocol·governor·margin·exp(−action)`; `totalRate` uses the shared sum. `lifetime`, `physicalLifetime` and `familyLifetime` require positive rates. |
| `LawSelection` | application | Candidate event laws on a finite label set: the uniform law uniquely minimizes the average return cost `−(1/\|Ω\|)Σ log p` and the worst-case cost `−log min p`, so it is the law that survives selection. Used by Paper I (`PersistenceMaximin`). |
| `SelectionSymmetry` | selection | A cost can only select its fixed points: `unique_minimizer_fixed` (an invariant cost with a unique minimizer fixes it) and `exists_tied_of_moved` (a moved point is tied). Framework shape for every open "model choice": a **discrete** symmetry with a uniqueness-forcing cost resolves a choice (`SectorExchange`); a **continuous** symmetry ties and needs a symmetry-breaking input (`ReferenceSelection`, the CP sign). |

Inputs, not theorems: the three premises of `HazardForm` (survival depends only on accumulated
cost, through one function for all histories; consecutive stretches multiply; more cost never
helps). The cost-proportional hazard and its common `β` are derived from them. Everything else
is proved. `Audit.lean` prints the axioms of the main results (only
`propext`, `Classical.choice`, `Quot.sound`).

Toolchain and Mathlib match the paper-series projects (Lean 4.34.1, Mathlib `d13f23b`). Build:
`./build.sh PersistenceMechanics`.

## Nested Rule 3: Impedance Matching

`ImpedanceMatching` states the interface rule of Nested Persistence for the
positive-real law: reflection `r = (Z_l − Z_s)/(Z_l + Z_s)`, transmission
`T = 1 − r²`, the conserved ledger `P r² + P T = P` (`ledger`), the reserve
criterion `P r² ≤ B ⇔ T ≥ 1 − B/P` (`admissible_iff_transmission`), and exact
matching under zero reserve (`zero_reserve_matched`). It is a budget condition,
not an optimality claim. The K-Automaton instance is
`ParticleAction.ImpedanceLedger`. (Compiled.)

## Nested Rule 2: Reversible Encoding

`ReversibleEncoding` states the encoding rule. A coarse description `q` plus
metadata `m` is reversible exactly when `m` separates every fibre of `q`
(`encode_injective_iff`). Then fibres have at most `|M|` states
(`fiber_card_le`) and `|X| ≤ |Q|·|M|` (`card_le_mul`). For site data, the
reference value with the differences from it is reversible
(`relational_injective`); `relativeEquiv` removes the redundant self-difference
with a total inverse. `relative_restrict` proves agreement of the charts. Dropping the reference merges exactly the global
shifts (`differences_eq_iff`). The protocol-record instance is
`ParticleAction.RecordEncoding`. (Compiled.)

## Nested Rule 1: Capacity Partitioning

`CapacityPartitioning` states the partition rule. A feasible allocation serves
every task and fits every subsystem, so `∑ w + ∑ h ≤ ∑ C` (`global_budget`). With
equal capacity the subsystem count is at least `(∑ w + ∑ h)/C`
(`count_lower_bound`). Over a repeating cycle, bounded backlog forces zero drift,
so service balances demand (`bounded_backlog_zero_drift`, `service_balance`). The
clock-ring instance is `ParticleAction.CapacityLedger`. (Compiled.)
`move_share`: one move that goes through all rows is enough for equal shares.
`symmetric_share` gives each indistinguishable row `v/N`; `symmetric_share_unit` gives `1/N` for one shared unit.

## Shared nested-rule API

| Rule | Canonical inputs | Additional checked consequences |
| --- | --- | --- |
| CapacityPartitioning | Finite tasks/workers, work, capacities, overhead, nonnegative complete service | `feasible_iff` relates structure and conjunction forms; `no_allocation_under_overload`; `feasible_family`; `feasible_with_idle_capacity`; `capacity_of_levels`, `occupied_le_reserved`. |
| ReversibleEncoding | A coarse description and retained metadata | `encode_injective_iff_decoder`; `fiber_card_eq` equates subtype and Finset fibre counts; `remainder_capacity`; `metadata_relabel`; `relativeEquiv` and its explicit inverse. |
| Replication | What a second system needs | `routed_cannot_copy`: no update in which each cell reads one cell makes a copy. `write_blank`: one two-cell update does. `unknown_state`: amplitudes are copied only if equal or at a right angle. `shift_keeps_number`: a kept sum with no preferred common step keeps the number. `alone`, `born_alike` |
| ImpedanceMatching | A specified positive-real source/load law, incident load and reserve | `reflected`, `transmitted`, `Admissible`; `transmission_formula`, `transmission_bounds`, `zero_reserve_iff`, `mismatch_within_budget`. |

These are the only general definitions of these rules. E8Constants retains
its concrete quotient/remainder, finite-frame, clock and substrate applications.
ParticleAction uses native recurring patterns for particle work. Its retired ledger-role
construction added no general rule definitions; `ParticleAction.NoGo` keeps its counterexamples.

## Execution: record, interface, transition (`Execution/`)

A system's own execution read as a six-pillar `PillarNecessity.Model`, in three layers, for any
substrate. A system built from subsystems is a `CompositeExecution`: parts, a binding, an interface
under the three nested rules above, and the whole's own record with six pillars. Substrate
instances (records, wholes, the vacuum cell) are in E8Action `Execution/`; composites built on it
are those of the heavy leptons in ParticleConstants (`RowRecord`), the hadrons (`NucleonInterface`, `NucleonLedger`) and
hydrogen (PMAtoms `HydrogenInterface`).

| Module | Layer | Checked results |
| --- | --- | --- |
| `AdmittedExecution` | record | State, tick, start, reading; the model's trace is the reading of the iterated tick. Persisting gives six pillars (`six_pillars`, `trace_viable`). |
| `CompositeExecution` | interface | Parts, a binding Protocol, a record of the whole (`whole`: collective coordinates; a decay fails there with every part intact, `not_persists_of_whole`, `whole_pillars`) and an `Interface`: overhead paid from the interface's own capacity and the parts' slack (`slack_le`: at most `n pi` with one line per part; `slack_nonneg` for persisting parts; `own_capacity_needed`; `slack_le_budgets` and `own_capacity_needed_budgets` use arbitrary part intake budgets, and `total_demand_le_capacity` counts part plus additional interface demand once; nucleon instance: Hadrons `NucleonInterface`), labels read relative to a reference part (`reads_up_to_shift`, `single_part_reads_nothing`; an absolute reference label fixes the shift, `reads_absolute`), boundary transfer within reserve (`transfer_admissible`); `pillars`, `unbound_not_persists`, `unbounded_overhead_not_persists`. |
| `InducedWhole` | passive whole | `factor_iff`, `lumpable_iff_unique_update`, `readout_iterate`; `ofCoarse`, `ofCoarse_linked`, `linked_trace`; local-only `joint_tick_local`; `future_lumpable`/`future_minimal` characterize the smallest autonomous refinement retaining observations. `classified_partition` and `coarse_work_by_local_owner` read the coarse-changing slices of existing local work once. Physical read-model realizability, local inventories/prices and pillar identifications remain admissions. |
| `Link` | shared interface | `coupledTick` applies the binding gate after intrinsic ticks. `ports`, `spectator`, `coupled_injective`, `Observation.induced`, `link_pillars` and `link_transfer` separate local conservation, collective readout and maintenance. |
| `LinkExample` | two ports | `fails_alone`, `delivered`, `certificate`, `eigen`, `price_forced`, `realized`. Parity flips each tick. Two endpoint operations and one gate share π under uniform billing and bounded phase debt. |
| `TransitionExecution` | transition | A `before` record viable until a handoff tick, carried into products that persist (`history_viable`); a record missing a pillar does not persist (`not_persists_of_missing`). `CompositeTransition`: the same with a composite `before` (heavy objects are composites of lines, `single_line_iff`): every part viable until the handoff (`CompositeExecution.ViableUntil`, `history_viable`, `holds_of_persists`); a failing part sinks the composite (`not_persists_of_part`). First instance: Decay `MuonTransition` (the muon composite to three light records). |

**The binding Protocol: two readings in the tree, both event savings.** A composite's binding is
coherent in one of two ways, each priced as events saved per refresh: (1) a closing branch: the parts
share an owned boundary whose orientation streams are coupled, and the binding saves the covering
phase once per cover (ParticleConstants `RowRecord.muon_stream_binding_holds`: the muon's `−πχ`; the nucleon's
`−πD = −2πχ` is two such covers); (2) no closing branch: the parts' returns are coordinated on the
refresh (`ReturnCoordination.ReturnBinding`, `saves_all`: the tau's `−D`). Neither says where the
parts sit relative to each other, and nothing here should: as `CompositeExecution` states, each
application owes its binding and overhead from its own update. Hydrogen is the worked case: its
binding overhead is the Rydberg phase of its two-body Coulomb dynamics (PMAtoms
`HydrogenInterface`). The parts' pair density is the substrate's dynamics, not a rule here.

## Pair states

Two parts with `k` states each have `k²` pair states; for identical parts the exchange splits them
into `(k+1).choose 2` symmetric and `k.choose 2` antisymmetric (`PairStates.symmetric_add_antisymmetric`;
`two_states`: 3, 1, 4; `six_states`: 21, 15, 36). Instances: PMAtoms `IsospinLedger` (like nucleon
links keep 1 of 4), `HundRule`.

## Substrate-free accounting and nesting

| Module | Inputs | Result and limit |
| --- | --- | --- |
| `Accounting` | Supplied clock/work vectors and nonzero individual work | Aggregate ratios are work-weighted individual ratios; no physical readout is selected. |
| `Hierarchy` | Uniform positive level-cost floor or discrete descent | Depth bound; positive real costs alone do not bound depth. |
| `BranchPricing` | A branch that does not close is dropped (one count) or carried (one count per tick in flight); dropping needs a closing branch | Economy drops when a closing branch exists and carries otherwise (`least_cost`); per refresh: at most T against L*T (`refresh_bounds`); a state with no long branch is strictly cheapest (`rest_strictly_cheapest`). |
| `ReturnCoordination` | Carried returns are coordinated: same-tick returns are one event, a return at the refresh is the refresh event | No event remains exactly when every return lands on the refresh (`no_new_events_iff`); then Protocol saves every return (`saving_all_at_refresh`) and Economy keeps that state (`fewest_events`). |
| `StateIdentity` | A record holds the readings its persisting components re-establish | Valid returns agree with the reference on every held reading (`validReturns`): one involution gives two (`involution_orbit_card`), a whole reading gives one (`whole_reading_singleton`), no reading gives all (`no_reading_all`); a finer reading never adds one (`finer_fewer`, `adding_component`). |
| `Service` | Supplied repeating demand/service and bounded queues | Cycle-total balance and normalized shares, using `CapacityPartitioning.service_balance`. |
| `TransferPersistence` | Supplied transfer demand/service and bounded backlog | Starvation cannot persist; the physical work vector remains an input. |
| `WorkSelection` | Supplied work and a fluid-queue feasible family | Capacity/rate bounds; no primitive workload is invented. |

`CapacityPartitioning.bounded_queue_iff` proves equivalence of the queue and absolute
backlog forms, retaining the nonnegative initial queue. `queue_absolute_bound` converts
queue hypotheses for the canonical zero-drift and service-balance proofs.

## Operational budgets and clocks

| Module | Inputs | Result and limit |
| --- | --- | --- |
| `OperationalClock` | Toll c, work K, update flux f and a supplied budget | Operational action per tick (generic name `demand`) = c*K*f; positive c and K give f ≤ Dmax/(cK). `service_budget` reuses `WorkSelection.capacity_bound`. `tickCount` is the real constant-flux count fT; `relative_clocks` compares rates over one common nonzero interval. |
| Necessary response | Constant fluid arrivals λ; one unit per update; bounded conserved queue; next-tick service with worst-case gap ≤ d | `response_service` reuses `Service.persistent_cycle_service`. For λ,d > 0, `necessary_response` and `minimum_response` derive and attain f_min = max(λ,1/d). `necessary_response_positive` derives a positive floor and deadline positivity; `response_budget` gives its resource floor. `response_batch_fits` checks batch capacity. Arbitrary bursts are outside this model. |
| No disturbance | No arrivals and no other maintenance duty | `no_disturbance` admits f=0; `idle_minimum` gives zero cost at every K. Positive workload is not forced by the budget alone. |
| Parent account | Complete, disjoint subsystem accounts, with interface work assigned | `parent_cost`, `shared_parent` sum costs and factor common toll/rate. See `Accounting.aggregate_is_work_weighted` and `CapacityPartitioning.global_budget`. `effective_width` reuses `EffectiveAction.width`; coherent phase is a separate input. |

`OperationalBilling.Cycle` supplies a finite, time-tagged operation inventory with one
slot, owner and nonnegative price per operation. `unique_owner`, `accounts_disjoint`,
`accounts_total` and `workAt_total` prove its accounting partition. They do not admit the
physical inventory or prove completeness of interface/whole work.

`priced_phase` reuses `Service.persistent_cycle_service`: a debt recurrence receiving the
actual unwrapped phase demand and paying the operations, linked and bounded at every cycle
boundary, forces priced work divided by the period to equal phase demand.
`operational_action_eq_phase` specializes a uniform calibrated price to canonical
`OperationalClock.demand`; `realized_action_eq_phase` makes completeness explicit via a
bijection to the actual primitive inventory and equations matching its clock and prices.
`parent_action_eq_phase` allows different calibrated account prices
and uses canonical `parentDemand`. No global billing equality is a premise. The local
phase/work coupling is a physical premise, not derived merely by postulating a bounded
phase modulo 2pi. `retiming_total` shows a fixed census/price bill cannot choose temporal order;
it is not admission of physically retimed executions. The ParticleAction node specialization was retired (2026-12-15); see ParticleAction OVERVIEW, "Lessons from the node and flavour work".

`ReserveSelection.selected_intake_eq_demand` and `selected_reserve_bounded` connect the
existing `FloorSelection.Selected` predicate to the exact `PillarNecessity.Model` reserve.
All candidates must have one fixed demand, the selected price must be intake, and every
persisting strict-surplus candidate must have a cheaper persisting alternative. Capacity
supplies the lower floor; the new `FloorSelection.selected_eq_floor_of_surplus_undercut`
then forces equality and constant nonnegative reserve. Neither the price reading nor
surplus undercutting is derived from Economy. Discrete supply can leave a selected surplus.

`ReserveSelection.operational_action_eq_phase` applies the existing billing bridge when
its cycle-boundary debt is this reserve, with the same clock/currency, calibrated prices
and local phase-arrival/service recurrence. Physical inventory admission remains separate.
`finite_reserve_balances` alternatively uses an actual upper bound on the conserved reserve;
a finite register cardinality, feedback cap or store with discarded supply does not supply
that hypothesis with the required exact recurrence. `Selection` ranks supplied asymptotic
costs; `WorkSelection` already assumes bounded queues; `LawSelection` normalizes probabilities;
`MinimumMargin` saturates an error tolerance. None identifies or bounds this physical reserve.
Evidence and the nucleon application are in `tools/hadron_action_report.md`.

A mean traffic rate alone gives no deadline guarantee. The clock-gap rule,
constant arrival model and one-unit update capacity are explicit premises.
Applications must derive the actual threat, deadline, required work and toll.

## Six-pillar presence audit

The `DecayChannel` module does not yet instantiate
`PersistenceMechanics.PillarNecessity.Model` with its own dynamics. Named ledger terms,
rate factors and routing constraints do not establish the six lifetime
mechanisms. See [TODO](TODO.md#six-pillar-necessity-execution-bridges-still-open)
for the mechanism missing in each system. No numerical definition changes.

The application audit covers E8Substrate Impedance/RequirementMap; ParticleTransitions DecayLaw;
HadronSubstrate MesonMasses/TollGovernor/CompositeMasses/Occupancy; PMAtoms
DecayInstantiation/ShellSystem/System/SystemTower; and E8Constants
RequirementTable/RequirementComplement/BalancedAvailability, as well as the
generic DecayChannel. None supplies the complete admitted model yet. Each
owning library's TODO records its mechanisms to derive. In particular, a Toll
price or transition weight is not the uniform duration floor in this model;
a cycle credit is not its feedback recurrence. `six_necessary` is presence
necessity within its model class, not a derivation of six numerical weights.

## Unitary Protocol and Governor

| Mechanism | Lean object | Scope |
| --- | --- | --- |
| No scalar coupling | `UnitaryPillars.relative_winding`, `uncoupled_not_locked`, `uncoupled_no_mixed_eigenvector` | For unequal real drives the relative phase winds at angular rate -(a-b); a mixed state has no fixed component ratio for all real times. Norm is conserved. Tick-only observations can alias the winding. |
| Coherent scalar-coupled modes | `generator_hermitian`, `coupled_both`, `coupled_eigenmode_coherent` | Nonzero coupling forces both entries of each nonzero eigenvector to be nonzero. Its common phase evolution locks the relative ratio. No attraction of arbitrary states to eigenmodes is asserted. A matrix-valued wall hop with a kernel needs a separate invariant-block test. |
| Unitary Governor | `unitary_inner`, `norm_conserved`, `gain_exactly_one`, `no_runaway`, `feedback_governor` | A positive conserved norm has multiplicative gain exactly one. The generic Model Governor follows when feedback is that norm reading. Other feedback observables require their own dynamics. |
| Unitary Protocol necessity | `UnitaryPillars.UnitaryProtocol`, `unitary_protocol_necessary`, its `ProtocolReading` instance | A unitary Protocol reading has unequal drives, coupling J, a state on both components and its flow. A locked ratio forces J != 0. `PillarNecessity.Model E P` takes the Protocol reading as a parameter, so `six_necessary` holds for `Model E UnitaryProtocol` with no copy of the other five. |
| A completed round is one update above | `CompletedWord.round_word`, `rounds`, `payload_alone_iff` | `n` slots do the ordered word once. From slot to slot the payload alone is no system, unless all instructions are the same. |
| No bound on reach, no symmetric order | `UpdateReach.any_reach`, `one_order_commutes` | The requirements allow an update of any reach, so a limit of one hop comes from the substrate. Symmetries of one cyclic order commute. |
| Two ways, at once or by turns | `TwoWays.spread_mean`, `spread_pairs`, `pure_iff`, `one_amplitude`, `by_turns` | The spread of a two-way system is `1 − mean²`, read by differences alone. The square of the coherence is at most the spread, and equal exactly for one amplitude. |
| Selection needs a floor | `FloorSelection.no_floor_no_selection`, `floor_selects`, `discrete_selects`, `selected_eq_floor_of_surplus_undercut` | Ranking only persisting options: positive prices that come arbitrarily close to 0 select nothing; with a floor the floor options are selected; whole multiples of a unit always select. Same shape as Toll's duration floor. |
| Uncorrected angle | `UncorrectedWander.forward_orbit_near`, `wander_leaves`, `uncorrected_angle_not_persists` | An angle advanced by an irrational step per tick and never corrected comes within any epsilon of every angle (Dirichlet), so it leaves any set of angles that misses an arc; such a record does not persist. A rational step (finite orbit) is not covered. `robust_set_is_univ`: on a connected topological group, a set of labels robust to every move by a symmetric neighbourhood of `1` is the whole group, with no step condition; without connectedness, `robust_set_component` (closed under the identity component) and `robust_set_path` (invariant along continuous paths from `1`). |
| Isolated source pays every shell | `FluxShells.shells_cost`, `shells_unbounded`, `isolated_source_not_persists`, `persisting_source_no_floor` | Disjoint shells around a source, each crossed by a flux-carrying link (Gauss) that costs at least `c > 0` over the vacuum (floor): the first `N` shells cost `c N`; an isolated source's field exceeds any bound, so a record maintaining it fails Capacity. Whether the vacuum is flux-free enough for the floor (strong coupling) is an input. Read the other way: a source that persists while paying every shell has flux links cheaper than any `c > 0` (`persisting_source_no_floor`). |
| Stationary record | `StationaryNecessity.two_necessary`, `persists_iff` | A record with no drift (a zero mode, the vacuum's reference) owes only its reserve and its tick floor: persisting forces Capacity and Toll, and with a positive floor and a nonnegative start Capacity is also sufficient. Map and Protocol are not forced (they need drift and unequal drives, `PillarNecessity`). |

These are unitary counterparts of the real replica `protocol_coheres` /
`decoherence` and feedback `governor_bounds` / `runaway`. Phase winding does
not imply unbounded Euclidean distance or loss of norm. The original generic
real-state model and its six-mechanism necessity theorem are unchanged.

## Economy-minimal Map correction and Margin

| Result | Lean object | Scope |
| --- | --- | --- |
| Generic module moved upstream | `MinimumMargin.persists_of_margin` | One canonical copy; the former E8Substrate module is deleted. The original strict viable-set sufficiency theorem is retained, without the old sector/comparison prose. |
| Robust deviation radius | `response`, `Persistent`, `persistent_iff` | Relative record starts at zero; every disturbance history bounded by W is admitted; W>0 and gain 0<k<=1. Closed-radius persistence is exactly W/k<=R. Necessity uses the constant +W disturbance and the generic starvation failure theorem. One actual trajectory does not imply this lower bound. |
| Economy | `minimum_iff`, `price_independent`, `cheapest_saturates` | With W<=R and positive correction price, operational action per tick is c*K*f with unit correction work and rate k. The unique cheapest persistent gain is W/R and W/k=R, independently of the positive price. |
| Strict boundary distinction | `strict_radius_counterexample` | At W=R and k=1 a maximal disturbance reaches the boundary in one tick. Closed viability holds, open-radius viability fails. Saturation does not establish a uniformly positive metric margin along the trace. |

Applications must identify their disturbance, dimensionless correction gain,
paid correction rate, viable record metric and boundary. This model does not
select those physical objects or force their radius.

## Baseline-relative ledger signs

`LedgerSigns` formalizes PM-2's Candidate Additive Structure. Primitive provision
and saving magnitudes are nonnegative; net entry=provision-saving, against a
named baseline. `any_entry_sign` permits either net sign without a negative
primitive expenditure. `primitive_total_nonneg` requires savings not to exceed
the available baseline plus provisions.

`additive_repr`, `union_cost` and `finite_inclusion_exclusion` prove finite
sharing accounting for valuations additive on disjoint parts. `eulerCells`,
`euler_union` and `euler_two_dimensional` give the alternating graded-cell
reading. A topological/particle interpretation still needs the actual shared
cell complex; these identities do not choose its cells or a fermion pillar.
E8Substrate `NetCost.vacuum_ledger_value` is the uncoordinated-vacuum instance.

`EventCount` gives the event arithmetic on any finite label space. `prob` is the
uniform probability. `expected_count_linear`: expected transitions add with unit
weight `c₀`. `removal_subtracts`: removing transitions from a baseline lowers the
count by their probability; `removal_subtracts_weight` is the same for any additive
weight. `survival_factorizes`: survival is the product of
per-pillar factors, so the exponential sits outside the sum.

`RouteCount` applies Toll's count to routes inside one event. An event and its
conjugate are separate transitions, so a route counts one extra event per
backward change (`eventCount`). A route inside one counted event has no backward
change (`one_event_iff`), so its operator is a power of the event's change
(`one_event_route`, `one_event_second_order`). ParticleTransfer uses it for the order
inside a charged-current event (`EventTransfer.counted_event_corner`).

`TickRegistration` says what one tick counts: its distinct (type, landing) steps other than the
refresh (`registered`). Equivalent attempts merge (`steps_merge`), a tick that only returns
counts nothing (`return_free`), internal factors with one outcome are one event
(`one_outcome_one_event`), and a decay tick's events are its distinct finals (`channel_events`).


## Stationary parts in a composite

`Execution.StationaryParts` adds `CompositeExecution.WithStationaryParts`, the minimal
attachment of finite stationary resource accounts to a canonical host composite. It reuses
the host whole, binding and Interface; its persistence is host persistence plus the canonical
StationaryNecessity persistence of each attached part. `stationary_pillars` gives Capacity and
Toll only; `total_demand_le_capacity` adds disjoint stationary work/intakes once. It does not
redefine the nested rules, permit hidden shared capacity or change the host's label reference.
ParticleAction's `NodeLaws.withReference` instantiates the stationary account with the canonical VacuumCell.
`StationaryRealization` gives an attached account its own substrate, tick, start and reserve
readout. `frozen` realizes a stationary payload with a local clock following that account's
reserve trajectory. WithStationaryParts.JointState/jointTick join these substrates locally
with the host; no other part or coarse coordinate is consulted. Physical maintenance work,
clock calibration and metadata contracts remain application obligations.


## Passive induced-whole scope

Paper III §2 (draft) allows a service budget to span subsystems. In `Supported`,
the same local demands, radii and viability tests must hold on the actual coupled
trace. Extra intake debits the interface once (`supported_budget`). The link
register has its own trace and maintenance demand within overhead. The application
supplies the gate, the link model, and any identification of transmitted flux
with delivered service. The `Coupled` certificate also requires an onto passive
observation. The passive gate recovers independent endpoint traces and the
original persistence test (`passive_trace`, `standalone_iff`).

The independent case remains available. CompositeExecution.jointTick advances each part from
its own state only; joint_tick_local proves this invariant. ofCoarse constructs the existing
composite type's whole substrate/tick/start from that update and an onto lumpable readout.
Its read model must have exactly the resulting trace. WholeLinked distinguishes this path
from legacy independent whole fields; no existing instance is silently certified.

Lumpability is exactly equality of next coarse states on each fibre. Without it there is no
autonomous persistent induced record at that grain under these local rules; refine the grain,
not the local rules by global coordination. Uniqueness is on the observed image. Injective
coarse-plus-metadata encoding always retains enough state, but does not make metadata free.
futureReadout retains all future observations; future_minimal proves coarsest autonomous
refinement of a requested observation, not physical implementability of an infinite code.

The whole's work is the subtotal of actual local occurrences moving the coarse coordinate.
classifiedCycle is a reporting view with identical operations/slots/prices; it adds no actor
or surcharge. The remaining local work may move metadata or be inert. An occurrence can move
both coarse state and metadata. Original local owner slices sum to the coarse subtotal;
unsliced scalar part demands alone do not determine it. parentDemand applies to the corresponding
coarse-changing counts. A further phase identity uses the canonical OperationalBilling bridge's
local recurrence/calibration/boundedness admissions, not lumpability alone.

No six-pillar model is inferred from a set quotient. Capacity is bounded by an admitted local
allocation once its resource reading is identified; Toll carries with the same physical tick;
Governor carries for a retained bounded observable. Margin, Map and Protocol require their
actual coarse geometry/record/locally coherent readings. Every transfer needs its readout and
clock/cost identification; stationary grains do not automatically fit a positive-drift model.
The node application is in ParticleAction (`DensityGrain`, `Transfer.FirstTransfer`).

The ofCoarse trace proof alone does not certify Model.demand equals that local subtotal:
the current composite has no complete priced primitive inventory. Equal shifts of intake
and demand leave reserve drift unchanged. The physical model/local-work identification
therefore remains an explicit obligation; no independent whole bill is inferred or accepted
as the physical interpretation of this constructor.

## Scheduled local updates

Execution.LocalSchedule.clocked closes a local register under a cursor and a
family of individually lumpable actions. On a full product, compress_iff tests
any cursor code by successor congruence and equality of observed actions.
On a prime cycle, prime_clock proves every successor-compatible cursor code
is constant or injective by propagating a collision around the additive group.

## Composite records over a finite horizon

CompositeExecution.record_laws gives all six pillars in every active part
and the whole, binding presence, the accumulated intake bound, absolute
label reconstruction with reference metadata, and boundary admissibility.
It quantifies over persisting executions and does not assert that an
arbitrary supplied whole is linked.

## Named implementation premises

These contracts are needed when implementing a service, pricing a primitive
inventory or realizing an attachment. They do not restrict the abstract
comparison law. Applications still owe any claimed physical equality.

For queue and hierarchy applications, physical deadlines, work, branching and level
resource floors remain the owning library's obligations (`Service`, `Hierarchy`).

Applications of `OperationalClock.minimum_response` must supply the constant-fluid arrival
law, next-tick deadline, service capacity and complete cost partition. Derive a maintenance
duty before selecting a positive rate in the absence of arrivals; identify phase with cost
through an actual coupled execution.

For `OperationalBilling`, applications must construct the physical time-tagged operation
inventory, prove it complete (including reference, registration, interface and whole work),
prove a bijection to the actual physical primitive inventory and matching slots/charges,
identify its unique owners, and calibrate each actual or expected primitive charge. They must
also derive the common clock and an unwrapped, phase-coupled work-debt recurrence with bounded
cycle boundaries. Unit norm, principal-phase boundedness and a duration floor do not discharge
this coupling. Capacity does not require a bounded accumulating reserve; a bounded Governor
observable is not automatically the work-debt variable. Expected trial prices must not be applied again to already probability-weighted
successful-event counts. At the particle level these are named implementation premises, not open work (ParticleAction OVERVIEW).
A scalar operational action per tick does not identify a physical generator, eigenphase, line
count or temporal transport order.

- Supply actual primitive occurrence before/after states, local owners, prices and common
  clock. Read whole demand from only the local work moving the coarse coordinate, with no
  separate whole bill. Derive any coarse-only cost prediction via fibre constancy; scalar
  part totals and endpoint displacement do not determine it.

- Identify stationary realizations with the physical reference, maintenance inventory and
  calibrated clock. StationaryRealization.frozen provides a local payload/clock substrate,
  not a derivation of physical repair operations or an encoding contract.

### Physical realization

- ParticleAction and hadrons must discharge the actual inventory, calibrated price, phase coupling and
  surplus-selection/store premises above in their whole-execution tasks, or record them as named premises.

Applications of `CompositeExecution.WithStationaryParts` must derive physical ownership and
clock/currency identification of the attached stationary accounts. Shared host resources need
a joint allocation rather than added duplicate intake. A stationary reference used in the
host's encoding needs a physical metadata/reference map; the attachment preserves existing
host labels and does not automatically permit borrowing stationary slack for host overload.

## Scope of representation

`PillarNecessity.flip_not_record` excludes a direct faithful moving scalar for a reversible alternating bit. Necessity applies to the exhibited observables. The stationary model and active model have different obligations. `ReversibleEncoding.retained_pair_cost` separates a two-level capacity bound from a strictly increasing resource price. See SCOPE for application contracts and the audit for the scope of the instance search.
