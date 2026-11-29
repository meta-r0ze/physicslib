# PMKAutomaton — checked results

## How the amplitude and node layers work now

PMAction supplies amplitude dynamics. Its split step is local and unitary;
its exact Hamiltonian limit conserves that Hamiltonian. PMKAutomaton supplies
aligned-root geometry, clock facts and node-processing interfaces. EP seeks
particle masses as lowest vacuum-relative rest energies in conserved sectors.
`OccupancyCost` supplies the classical event ledger. The proved lazy-transfer
bridge relates its expected turns to a centered phase in a small-rate limit.
It does not identify coherent Born turn probabilities with that phase.

The receiver ring remains a registration and decay model. Its supplied-request
or autonomous-marker census does not select the substrate Hamiltonian. Its
clock-admission obstructions are not obstructions to the existing amplitude
rotation. The [K1--K5 roadmap](TODO.md#roadmap-the-contract-ep-consumes) now follows
the amplitude/sector links. K1 and K3 are not declared mathematically complete:
the full aligned-root operator, physical sectors and energy reference are
still needed. No spectrum is fitted to a ledger or measurement.

| Amplitude result EP can use | Proof | Remaining link |
| --- | --- | --- |
| Local unitary split and conserved amplitude norm | PMAction `SplitUpdate.update_unitary`, `update_population` | Aligned-root operator and physical labels. |
| Exact generator conserves its energy | `RestPhaseBridge.exact_energy_conserved` | The finite split's generator and energy reference. |
| Existing classical turn/phase limit | `RestPhaseBridge.classical_turns`, `frame_kac_error`, `classical_kac_ratio` | This uses the lazy classical transfer; the coherent Born count is different. |
| Complete two-wall branch algebra | `WallDispersion.two_dirac_particles` | Derived delta, link Y and physical sector identification. |
| Conserved payload criterion | `WallExchange.payload_symmetry_iff` | Instantiate physical charge and generation operators. |

## Aligned amplitude interface

The root geometry matches the six cubic neighbours. It does not yet select
a matrix-valued spacetime update. The existing odd-carrier realization
contains the Clifford coefficients (`native_coefficient_intertwining`).
Their spacetime-root assignment remains open. The coefficients are not scalar
(`split_coefficient_not_scalar`). The scalar equal-weight 24-root mean fails a unitary
symbol test. This excludes that bare mean, not a spinor lift or a continuous
generator. The full split also needs its on-site coin and factor order.

| Result | Theorem | Limit |
| --- | --- | --- |
| Six forward roots project to six cubic neighbours | `AlignedAmplitude.forward_cubic_neighbours`, `backward_cubic_neighbours` | A geometric support match, not a matrix equality. |
| Silent roots move in two spatial directions; no root has a three-spatial-axis corner | `silent_spatial_support`, `no_root_spatial_corner` | A full split uses three successive directional factors; their forward-link product is nonzero (`split_triple_link_nonzero`). |
| Existing native odd-carrier coefficients contain the split links | `native_coefficient_intertwining` | Uses the existing coherent phase and odd-sector admission; does not fix a translation, tick or rate. |
| Scalar equal-weight mean is not unitary | `scalar_average_parity_zero`, `scalar_average_not_unitary` | Its parity symbol is zero. No matrix-weighted lift is excluded. |
| Any matrix-weighted root sum preserves generation support | `stencil_preserves_generation` | No unitarity, selected amplitudes or physical sector identification is assumed or proved. |
| Payload conservation from link commutation | `stencil_payload_commutes` | Physical charge still needs its payload representation and link commutators. |

EP's `LineCapacity` uses the existing two-stream phase bound while this
operator link is open. It proves the cell-price identity and conditional
line coverage for declared targets. It does not construct those particles.
The [EP inventory](../PMElementaryParticles/OVERVIEW.md#turn-quantities-meanings-must-stay-separate)
keeps candidate turn quantities separate from sampling fractions and prices.

## Receiver comparison results

The remaining schedule, clock, marker and collision tables describe the node
models and their conditional tests. They do not claim physical photons,
electrons or proton spectra. A time-dependent gate is not needed merely to
make an amplitude turn.

## K1 carrier-slot identification and the first K2 consequence

`Channels` gives 32 **sector directions**, not 32 individual E8 lattice
vectors. Each minimal D4 dual vector has norm one. In the aligned rational
E8 space it is a projection with one sector component. An E8 lattice vector
has even norm. Each sector direction has eight complete norm-two root lifts. A native
root event needs a selected second component; counting directions does not
select that component or a receiver action.

| Question | Checked result | Lean entry point |
| --- | --- | --- |
| Explicit aligned coordinates | `fourVector` gives four times each embedded sector direction. Each class has eight distinct directions; two classes per sector give 32. Their ambient norm is one, so none is an integral E8 vector. | `CarrierSlotGeometry.weight_counts`, `ambient_norm_one`, `selected_count`, `ambient_not_integral` |
| Full E8 event lifts | Each direction has exactly eight existing E8 root completions. The direction count does not select one. | `eight_root_completions`, `rootCompletions` |
| Which two classes? | Under all positive clock-root symmetries, the unique unordered stable choice is vector/cospinor in spacetime and vector/spinor internally, in `Channels.d4Basis` coordinates. Input versus output is not selected. A numbering by `Fin 32` exists but is not a physical order. | `positive_selection_iff`, `positive_stable`, `slot_numbering_exists` |
| Six inner generators | Preserve each of the three classes in both sectors. Their explicit linear maps act on the embedded directions. | `inner_generator_classes`, `ClockSymmetry.generatorWeyl` |
| Glued generator | Exchanges vector/cospinor in spacetime and vector/spinor internally. | `glued_generator_classes` |
| Central time reversal | Negates directions and preserves every glue class. It extends the positive action to the full line stabilizer. The selected 32 directions remain stable. | `negation_classes`, `reversal_does_not_exchange_classes`, `line_stable`; `ClockSymmetry.line_generators_exhaustive` |
| Other reversing word | Central negation composed with the glued swap exchanges the selected classes, but it has no action on the native phase quotient. It does not supply `t -> -t`. This is not a claim that all reversing elements have the same class action. | `SerialCarrierSchedule.reversing_glued_classes`, `reversing_glued_no_phase_action` |
| Are live/record distinct input/output classes? | Not equivariantly under the proposed reversal: receiver sides exchange, while this reversal preserves classes. The stream-side and glue-class distinctions are different data. | `reversal_does_not_exchange_classes`; `AutonomousRing.exchangeStreams`, `reflect`, `clock_site_reflection` |
| Idle profiles before native symmetry constraints | All 129,024,480 existing profiles remain admitted by the gap postulate. Cardinality alone supplies neither order nor packet action. | `ScheduleClock.profile_classification`, `placement_count` |
| Fixed-word equivariance under the full clock group | Zero compatible frames and zero orbits. One silent generator fixes both clock-plane vectors and phase, but moves carrier directions. No order or idle placement repairs that conflict. | `silent_generator`, `silent_generator_phase`, `SerialCarrierSchedule.no_fixed_equivariant_frame`, `invariant_frames_count` |
| Time reversal required to exchange distinct classes | Zero compatible placements/orders: the existing central reversal does not have that class action. This is an obstruction before any census. | `reversal_does_not_exchange_classes` |
| Covariance of a family of words | Not excluded. The retained order could itself transform. This is different from an invariant selected word; no native retained-order state or orbit selection is proved here. | `SerialCarrierSchedule.Covariant` states the fixed-word condition explicitly. |
| Own-slot time-reversal test | With a supplied trace that negates the carrier at reversed time, the own-slot guard is covariant when the packet carrier also negates. This does not give an input/output class swap or a native electron. | `own_slot_reversal_covariance` |
| Slot actions per node/frame | At most 32. For single occupation this bounds reversals by 32. With two ports per carrier, the routing bound is 64; one exchange activation can turn two named packets. | `opportunities_bound`, `single_packet_bound`, `full_two_port_bound`, `one_slot_two_turns`, `all_exchange_turns` |
| First K2 consequence | Distinct carriers never share a polled tick. Two packets share an activation only on the same active carrier. Pass and exchange still give different reversible outcomes there. | `different_carriers_not_simultaneous`, `shared_activation_iff`, `update_involutive`, `idle_identity`, `active_collision_choice` |

These are geometric certificates and a conditional polling interface. They
are not a new native rule. `RingReceiver.exchange` still uses its retained
requests and an AND/OR choice. No theorem turns a sector projection into
that request or port operation. The new interface keeps strict idle identity
but does not choose the same-carrier collision. A larger reversal count needs
more packet-slot opportunities, such as more occupied nodes; 32 directions
alone do not prove a dimensional requirement.

Within this receiver-interface test, admit complete E8 events and their
receiver action; reconcile the input/output role with central reversal; and
state whether the schedule is invariant or its retained order transforms.
Those receiver clauses cannot all hold under the tested identifications. They are not a prerequisite for the amplitude walk.
There is no native electron result for a surviving full-symmetry placement,
because that fixed-word set is empty. The older conditional gate certificates
remain valid, but are not promoted to native results. `SiteClockReading` and
the selected-adapter SCOPE row remain. No new premise is added.

## K1 test: the serialized substrate schedule

`Vacuum.ClockPostulates.schedule` is an existential gap-profile clause.
`Sectors.obs` observes the full vector indexed by active labels. It does not
observe the current receiver phase. `e8_clock` exhibits a profile; it does
not select that profile as a physical update or align its origin with the
clock plane. The new tests keep those distinctions explicit.

| Question | Proved result | Lean entry point / limit |
| --- | --- | --- |
| Which profiles meet the existing clause? | Exactly the 0/1 profiles with eleven gaps among 32 labels: 129,024,480 placements. All can share the same E8 clock plane. | `ScheduleClock.profile_classification`, `placement_count`, `every_placement_clock` |
| Time-periodic update | Apply a supplied channel permutation at every site, or identity local scattering at idle. This is radius zero, reversible and coefficient-periodic after 43 ticks. It stores no per-site phase. | `update_local`, `update_reversible`, `update_periodic`. The channel operations are still inputs. |
| Does every state return in 43 ticks? | No. A reversible one-channel bit flip has the same 43-tick coefficient period but changes the bit after that cycle. | `periodic_rule_not_state_return` |
| First-eleven origin | The literal word starts with active label zero. It fails origin-fixing time reversal under any label renaming. Moving the origin to tick 11 puts the reflection-fixed idle at zero. | `unshifted_first_not_reversed`, `firstRead`, `zero_is_idle` |
| Placement uniqueness after finite symmetry tests | Two placements have covariant traces under the same explicit test reversal of 32 labels, yet no label renaming plus either descending phase action relates them. | `example_reversal`, `not_relabelled`. The test label reversal is not a derived E8 channel action. |
| Existing clock symmetries | Descending phases act by identity/negation. Full-root invariance cannot be imposed on this nonconstant word. | `ClockPhaseSymmetry.full_image`; `ScheduleClock.not_full_root_invariant`. A native E8 action on these 32 slot labels is missing. |
| Labelled events visible locally | Minimal window two, for both exhibited profiles and any spatial path. A causal reader uses previous/current events. | `minimal_labelled`, `observations_along_path`, `past_two_readers` |
| Active/idle visible, no label | Minimal windows 22 for first-eleven and 33 for the second profile. | `minimal_active` |
| Only the packet's own-label pulse visible | Minimal phase-recovery window 42, for every label. Detecting that pulse alone needs no full phase recovery. | `minimal_own` |
| Do the postulates ensure those events are visible? | No. A local state fixed by all scheduled operations has constant histories at every start phase. | `no_fixed_history_reader`; no admitted receiver active-slot observable is supplied by the postulate. |

The labelled history removes the independent-phase hypothesis of
`no_packet_reader` / `no_receiver_field_reader` only IF that history is
admitted as an actual native site observation. Its temporal correlation is
new data beyond the phase-erased snapshot. The current postulate supplies
no such receiver encoding. A two-event lookup is not a run-length counter,
but an implementation still needs access to those events.

| Packet gate test | Full return | Turns | Drift | Average per 43 ticks | Qualification |
| --- | --- | --- | --- | --- | --- |
| (a) Distinguished phase zero | Primitive 86 | 2 | 0 | 1 | `ScheduleGates.distinguished_cycle`, `no_short_return`. Equivalent to the causal history guard (label 5, then idle), if that history is observable. |
| (b) Its own active-label slot, every label 0..31 | Primitive 86 | 2 | 0 | 1 for ALL labels | `every_label_cycle`, `own_rule_from_schedule`. This gate alone produces no label mass split. |
| Any marker word, either heading, any start phase | Same | Same | Same | Same | `unit_cycle`, `marker_robust`; all-time displacement is bounded by 43 (`localization`). |

These packet tests use the existing marker-independent kind-1/kind-4
coupling. `timedRun` has no phase field; `time_chart` proves that the global
Phase in the earlier proof is a chart of tick time. A one-site phase-register
error is not a state of this model. Marker, packet and rule/readout faults
remain different perturbations.

Neither packet coupling follows from the gap clause. Gate (a) turns on an
idle; even gate (b) updates a marker on idle in this adapter. Both differ from
strict identity scattering at idle (`distinguished_not_idle`,
`own_idle_not_identity`). With a fixed label, gate (b) also fails the existing
inverse-paired condition; its label-transforming FAMILY is covariant
(`own_rule_not_inverse_paired`, `own_table_reversed`). A physical label action
and packet action must be identified before calling either an E8 rule.

This conditional test leaves the native active-slot/idle observable and its
channel/packet action open, including idle behavior. The carrier-slot section
above gives the newer class-reversal and fixed-order symmetry obstructions. Placement/order/origin remain one
named conditional choice in [SCOPE](../../SCOPE.md#named-premises). The stored-clock
modules and their premise are retained as comparison tests; steps 1--4 do not
yet establish the native replacement. Their local phase-error counterexamples
do not apply to the new law's state space. No physical tick duration is chosen.

## Receiver comparison scorecard

| Target | Proved or computed result | Limit |
| --- | --- | --- |
| Photon-like moving pattern | Kind 1 has a recurring zero-turn moving pattern; `AutonomousRing.recurrent_passive`. | Electromagnetic identity and polarization remain open. |
| Electron-like at-rest pattern | `ScheduleGates.unit_cycle` reproduces primitive return 86, two turns, zero drift and average 1 without a per-site phase field in the time-law model. The stored-copy test also remains checked. | Native scheduled-event visibility, label action, packet coupling and physical identity remain open. |
| Collision-only bound-state toy | `CollisionBoundary.no_confined_collision_only` excludes binding by the tested Boolean occupation rule. | This does not exclude an amplitude interaction vertex or establish a physical proton spectrum. |

## Vacuum, site clock readings and localized differences

The descriptions below concern recurring at-rest patterns, recurring moving
patterns, and localized differences from the vacuum. The stored per-site
clock readings are model inputs, not a derived E8 structure.

| Certified vacuum data | Does a local state tick? | Proof / limit |
| --- | --- | --- |
| Twelve exhibited coordinate rest modes | No: the Hamiltonian exponential fixes each vector exactly for every time. There is no observable or global-phase clock. | `VacuumClockAudit.rest_evolution_fixed`, `no_rest_phase_reader`; the family is not a complete initial-state census. |
| Homogeneous lift of those modes | Fixed by the existing split tick in its certified small nonzero tick interval, uniformly in torus size; each site's amplitudes equal the original mode. | `split_rest_fixed`, `restField_at`; separate scheduling microsteps are not identified with a 43-phase vacuum clock. |
| Certified two-stream reference field | Exactly fixed by its existing discrete update, not only up to phase. | `reference_tick_fixed` |

| Candidate per-site clock reading property | Result | Lean source |
| --- | --- | --- |
| Site state | Observable `Fin 43` clock, advanced by the existing `finRotate 43`. A faithful full-phase alphabet needs at least 43 states. | `SiteClockReading.advance`, `minimum_alphabet` |
| Reversibility / homogeneity | A permutation; commutes with arbitrary site reindexing, including translations. | `advance`, `translation_invariant` |
| Time reversal | Negate each local phase; this is an involution reversing clock advance. | `reverse_involutive`, `reverse_advance` |
| Uniform per-site clock reading | The orbit of uniform fields is an invariant family; every field returns after 43 ticks. It is not pointwise fixed. Empty native packet ports also preserve this per-site clock reading evolution. | `uniform_advance`, `period`, `not_fixed`, `SiteClockPacket.empty_tick` |
| Local zero reader | Reads its own stored clock value, not the packet's direction-dependent site coordinate. | `local_zero`, `SiteClockPacket.step`, `realizes_tick` |
| Local phase error | The offset persists. There is no synchronization or error repair. | `profile_advance`, `error_persists` |

This per-site clock reading is a candidate structure, assumed only in its conditional tests
([SCOPE](../../SCOPE.md#named-premises)). It is not the certified rest vacuum.
Its observable phases are not complex global phases. A physical clock reference
and its symmetry admission remain open.

| Localized difference from the vacuum / perturbation, n=43 | Full return | Turns | Per 43 ticks | Net displacement | Persistence test |
| --- | --- | --- | --- | --- | --- |
| Uniform site clocks, single packet, either direction | 86 | 2 | 1 | 0 | Recurring at-rest pattern for all marker words and initial phases; `uniform_recurring_at_rest`. |
| Every single-marker change | 86 | 2 | 1 | 0 | Passes; markers do not control routing. |
| One-site phase error: rate-one outcomes | 86 | 2 | 1 | 0 | Recurring at-rest pattern; computational census, 144,480 normalized initial states. |
| One-site phase error: changed recurring at-rest pattern | 172 | 6 | 3/2 | 0 | Fails the same-average test; `error_recurring_at_rest`, `changed_average`, `phase_error_changes_rate`; 7,224 census states. |
| One-site phase error: moving outcomes | 86 | 0 | 0 | +86 or -86 | Recurring moving patterns; `error_recurring_movers`, `native_error_recurring_movers`; 1,806 census states in each direction. |

The changed site retains its phase offset. The examples have different values of
an additive joint invariant: adjacent-clock agreement is 43 before a single-site
change and 41 after it. They do not exhibit a native violation of conservation.
An incoming localized background difference would carry its own invariant values;
its scattering is a separate question.
`tools/site_clock_packet_census.py` checks all 43 error locations, all 42 nonzero offsets
and all 43×43×2 phase/position/direction starts: 6,678,588 compact initial states.
The table and CSV normalize the error site to zero: 155,316 states and 1,806 cycles.
Each other location is checked to give the same grouped results. Marker XOR
commutes with the chart step (`chart_marker_offset`). The complete census is
computation; explicit rate-changing and moving counterexamples are kernel proofs.
Native return is on the finite ring; no 1+1 or infinite-cover field return is claimed.

## Additive invariants and the mass normalization

These are stored-clock/node-model accounts. Their normalization obstructions
do not apply to the PMAction Hamiltonian energy on its amplitude state space.


The density convention is a translation-homogeneous rational function of at most
five consecutive sites. We quotient spatial differences, whose sums vanish, and
retain the constant site-count density. The Boolean calculation applies to all
periodic ring sizes. Radius is a bound, so each column includes shorter densities.
The exact bases are generated by `tools/additive_invariant_audit.py` and
`tools/local_invariant_rank.cpp`. The native truth table is kernel-checked by
`LocalInvariantRuleTable.table_matches_native`. Modular rank plus independent
rational vectors, checked by exact pullback, certifies each calculated basis.
This calculation is not a Lean proof of the elimination algorithm.

| Kind | Double-marker flip | Radius 0 dimension / basis | Radius 1 dimension | Radius 2 dimension |
| --- | --- | --- | --- | --- |
| 0 | No | 3: site count, packet number, marker count | 25 | 729 |
| 0 | Yes | 2: site count, packet number | 7 | 37 |
| 1 | No | 3: site count, forward number, backward number | 11 | 41 |
| 1 | Yes | Same three | 9 | 33 |
| 2 | No / yes | 2: site count, packet number | 2 / 2 | 2 / 2 |
| 3 | No / yes | 2: site count, packet number | 2 / 2 | 2 / 2 |
| 4 | No | 2: site count, packet number | 20 | 917 |
| 4 | Yes | Same two | 32 | 1559 |

Kind 2 and kind 3 are conjugate by marker complement
(`LocalInvariantRuleTable.two_three_conjugacy`). For kinds 1/no-flip and
4/no-flip, each finite closed orbit of translation-reduced Walsh characters
under pullback gives one basis vector: the sum of its characters. The other
bases use exact linear elimination; their coefficient files are generated by
the audit tool. The large dimensions do not count distinct physical energies.

| Joint account / constraint | Checked finding | Source |
| --- | --- | --- |
| Packet number | Conserved, including collisions in the Boolean projection. | `JointInvariants.packet_number_conserved` |
| Carried labels | Each payload count and every supplied charge sum are conserved by both routings. No native root/channel admission is supplied. | `RootCollisionRoutes.charge_conserved`, `full_erases_native` |
| Stored-clock on-site density | Complete rational basis: site count and packet number; exact rank 342 on the 344-state alphabet. | Audit tool `--clock-onsite`; number sufficiency is proved in Lean. |
| Relative clock readings | Every function of four relative readings in five sites is pointwise invariant. The indicator functions form a 43^4-dimensional density basis before quotienting spatial differences. This is only the pure-clock sector. | `JointInvariants.clock_density_conserved`, `ClockDensityBasis.relative_normal_form`, `indicator_expansion`, `expansion_unique` |
| Mixed stored-clock radius 1/2 densities | Not classified. Pure-clock families and the on-site result do not give this full basis. | Open audit scope. |
| Adjacent-clock agreement | Conserved. Its maximal value forces a uniform field; a genuine single-site phase change cannot preserve it. | `agreement_conserved`, `uniform_of_maximal_agreement`, `single_phase_change_not_preserving` |
| Number plus background account | For every nonnegative rational λ, N + λ(43 − agreement) is nonnegative and conserved, and equals 1 on the uniform single-packet family. Normalization there selects no λ. | `additive_account_conserved`, `additive_account_nonnegative`, `additive_account_uniform` |
| Turn-related account, kind 4 | (43/2) times singleton activity now plus next tick is a radius-one invariant; it equals 43 on one packet. It uses the zero-turn Boolean double-occupancy interpretation. | `TurnActivityInvariant.turn_cycle_conserved`, `local_density`, `one_packet_value` |
| PM Conservation | The present requirement is injectivity. It does not require the supplied cost to be conserved. An explicit swap changes cost while satisfying the requirement. | `pm_requirements_allow_changing_cost` |
| Normalize every admitted at-rest joint pattern by its reversal average | Impossible for any homogeneous radius-two additive density: two states have identical five-site neighbourhood multisets but averages 1 and 3/2. This includes nonconserved densities. | `LocalMassObstruction.no_joint_at_rest_normalization` |
| Static-marker counterpart | Kind 0, either double-marker choice: two at-rest patterns have the same local multisets but averages 43/12 and 43/20. | `LocalMassObstruction.no_joint_turn_normalization` |

| Static rule kind, both double-marker choices | Isolated-single-packet reversal normalization | Additive invariant / obstruction |
| --- | --- | --- |
| 0 | Fails if both exhibited trapped patterns are admitted. | `LocalMassObstruction.no_joint_turn_normalization` |
| 1 | Zero turn rate; no massive at-rest single packet. | Separate forward and backward numbers are conserved. |
| 2 / 3 | Every positive full return has average 43/2; this also covers any at-rest subset. | (43/2) N; `TurnActivityInvariant.half_two_normalization`, `half_three_normalization`, `number_account_conserved`. |
| 4 | Every single packet has average 43. | 43 N; `saturated_normalization`, `number_account_conserved`; the finer turn-cycle account is another invariant. |
| Stored site clocks, zero gate | Uniform family alone: yes, N and infinitely many background accounts. All exhibited at-rest patterns: no radius-two solution. | `JointInvariants.number_matches_uniform_turn_rate`, `additive_account_uniform`; `LocalMassObstruction.no_joint_at_rest_normalization`. |

These are existence tests for scalar accounts, not selected physical energies.
Static marker changes leave the kind-2/3 and kind-4 one-packet averages fixed;
this follows before imposing further invariant-preserving restrictions. Their
rates are 43/2 and 43, respectively, so neither supplies the unit-rate candidate.

The stronger normalization no-go assumes both exhibited at-rest states are admitted.
Restricting normalization to a uniform background admits packet number already;
it does not determine energy. No physical energy is selected here. An energy
that also values motion or background, a nonlocal account, or a smaller admitted
state family is a different requirement. Both collision routings erase to the
same Boolean rule. Their full labelled bases are not computed, including the
existing test alphabet `Root × Channels` in EP `RootCollisionCharge`. That
Cartesian product is supplied data, not a derived root/channel admission.

| Invariant-preserving single-packet test, n=43 | Return / average | Collision interpretation |
| --- | --- | --- |
| Any change preserving maximal agreement, with any marker word, phase and heading | 86 ticks, 2 turns, zero displacement, average 1. | Any perturbation preserving all invariants is a subset of this proved rate-preserving family. |
| One nonzero single-site clock change | Excluded from the uniform invariant sector. | The inserted background difference changes agreement by −2. It is not a native transition within that sector. |
| Static unit mirror, kind 0/no double-marker flip | Average 1; all 3,698 single-marker flips over its 86 phases are excluded already by radius-one accounts (marker count suffices). | This marker test is vacuous within the fixed sector. Packet position/heading changes stay on the same 86-state orbit. |
| Static unit mirror, kind 0/double-marker flip | 3,038 of 3,698 single-marker flips preserve every radius-two invariant; 660 are excluded. All admitted flips change the rate. | 86 moving zero-turn outcomes; 2,952 different at-rest outcomes. Exact basis evaluation and native one-packet iteration; tool flag `--mirror-sectors`. |
| Always-turning kind 4 | Every one-packet state returns at rest with average 43, also after marker changes. | `AutonomousRing.saturated_resting`, `saturated_marker_robust`; a non-unit rate, with the existing conditional non-saturation conflict. |
| Incoming background difference already present | Not classified by this test. | Uniform rate-one, rate-3/2 and moving zero-turn outcomes from the previous census compare joint initial states in different sectors. No charged scattering law or selected energy is inferred. |

The rate result is `JointInvariants.recurring_when_agreement_preserved`. It does
not prove identity retention, a physical Margin, or correction of a background
perturbation. Boolean number is not a derived electric-charge label.

## Geometric local-clock trial

`GeometricClockTrial` tests exactly t + site(x) and t − site(x), using the native
site reading and temporal advance. These trials have no free clock register.
Their initial temporal origin, aligned chart and choice of sign are supplied
([SCOPE](../../SCOPE.md#named-premises)). Neither trial gives a recurring at-rest
single packet: every positive full-state return has nonzero lifted displacement,
for either initial direction and any marker word (`no_at_rest_return`).
A proved drift/potential balance establishes this for all horizons (`drift_balance`).
For t + site, the local phase advances by two on forward motion and by zero on
backward motion (`phase_forward`, `phase_backward`); the opposite sign reverses
these roles. This rules out these affine trials, not every geometric clock.
Marker, packet-position/heading, temporal-origin and geometry changes remain
possible perturbations; there is no free single-site phase-register error.

## Root collisions: what is and is not selected

| Candidate | Reversible? | Turns per collision | Scope |
| --- | --- | --- | --- |
| Fixed-payload pass routing | Yes | 0 | One of exactly two two-port permutations. |
| Fixed-payload exchange routing | Yes | 2 | The other permutation; an explicit norm-two reflection exchanges an adjacent root pair. |
| Reflect each incoming root in the other | No | Not an admissible count | Ordered adjacent inputs collapse to the same output pair. |

`RootCollisionRoutes.routing_complete` and `routing_card` enumerate only the
fixed-payload port permutations. `fullRule` includes markers and `full_erases_native`
proves both choices project to the existing Boolean phase gate on all inputs.
They preserve payloads and arbitrary carried charge (`charge_conserved`), commute
with simultaneous payload actions and stream exchange (`payload_equivariant`,
`stream_exchange_covariant`), and reduce to the one-packet gate. EP's
`RootCollisionCharge.routes_preserve_electric` uses `CarrierChannels.electric`.
`reflection_exchange_witness` gives the substrate operation; `mutual_not_reversible`
rejects the naive mutual-reflection proposal.

There is no complete physical collision-rule enumeration yet. The root-pair,
channel-label and outgoing-stream admission is missing; unrestricted reflection
words are not the fixed-payload routing family. No existing collision cost or
selection theorem chooses a physical member. Selecting pass by least turns would
supply a new objective. The next spatial lift and proton census remain open.

## Local clock-reference admission

`ClockReferenceBoundary` audits the local phase-zero reader. The clock coordinate
exists as a supplied input. Its physical encoding at an occupied site is not proved.
The candidate per-site clock reading above supplies a local clock as an explicit model input. It
does not derive that clock from the certified rest vacuum.

| Existing data / proposed reader | Checked result | Lean source |
| --- | --- | --- |
| Retained `ClockControlledRoot.State` phase | If retained locally, its zero guard is exactly the timed gate. | `supplied_reference_guard` |
| Existing clock update | Advances the supplied phase by `finRotate 43`, leaving the root coordinate fixed. | `supplied_reference_advance` |
| Occupied one-packet state without the phase | Even the all-marker, all-phase candidate family has no phase-blind zero reader. | `no_packet_reader` |
| All receiver fields, even beyond a local stencil | No zero reader works on every state: identical fields can accompany phases 0 and 1. | `no_receiver_field_reader` |
| Root position alone | Does not determine the independent supplied temporal phase. | `no_position_reader` |
| Use `ClockSites.site` as the temporal reference | A backward root retreats the site while time advances. Initial equality is lost. | `backward_site_not_temporal_advance` |
| Use the standalone root clock to maintain phase = site | It advances phase and keeps position fixed, so equality is lost. | `standalone_clock_not_site` |
| Missing admission | A local retained clock-reference encoding, zero-marked readout and occupied transport/update law that intertwines with the existing clock, including both travel directions and the retained symmetry reference. | Open; conditional supplied-phase reads do not construct this interface. |

These obstructions concern the full existing product state spaces. They do not rule
out an admitted correlated family or a future retained clock register. Copying the
free phase into a new register would supply the missing admission. `probe_realisation`
also receives the shared phase; it does not recover it from the probe. Coherent
`RootClockCalibration` tests use supplied pulses and do not construct that local
zero reference. No clock duration, collision rule or spatial lift is chosen here.

## Clock-timed native cycles

The global phase is native state. `PhaseTimedRing.tick` scatters, streams and
advances it. Each phase uses an admissible site permutation. No external request
sequence is supplied. The following census is complete only for the stated gate
subclass: kind 1 outside S, kind 4 inside S. Both flip the occupied marker.

| Phase symmetry | Proved result | Lean source |
| --- | --- | --- |
| Elements of Gplus whose action descends to the phase reading | Identity only. | `ClockPhaseSymmetry.positive_image` |
| Elements of Gpm whose action descends | Identity and phase negation. | `ClockPhaseSymmetry.full_image` |
| Whole root stabilizer | Does not descend. Its scalar invariance forces a phase-only function to be constant. | `swap_has_no_phase_action`, `full_root_invariance_constant` |
| Negation-invariant gates | Unions of {0} and the 21 pairs {j,43-j}; 22 orbits, every size 0..43. The unique invariant singleton is {0}. | `phase_orbits_card`, `all_invariant_sizes`, `invariant_singleton` |
| Reversal of an ordered scatter/stream tick | The collision-dressed stream exchange at negated phase reverses the tick for inverse-paired tables. Bare phase negation does not commute with phase advance. | `PhaseTimedRing.reverse_involutive`, `reverse_tick`, `negation_does_not_commute_with_advance` |

Nonconstant gates need admission of the retained clock reference. They are not
proved invariant under the whole root stabilizer. This is an open physical bridge.
The reversing map includes the native collision chart; bare stream exchange alone
is not asserted to reverse the ordered tick.

| Gate family | Full-state cycle (ticks); reversals | Average per 43 | Displacement and support | Robustness |
| --- | --- | --- | --- | --- |
| S={0}, n=43 | 86; 2 | 1 | Zero drift; unwrapped displacement stays within 43 of the start. | All markers, positions, directions and phase starts; `ClockGatedCycle.unit_cycle`, `localization_bound`, `marker_phase_robust`. |
| S={0}, odd n=3..13 | 172; 4 | 1 | Zero drift; visited core is n sites. | Same routing independence; computational census. |
| Odd gate count M | 86 if n divides D, otherwise 172; (T/43)M | M | Zero drift; visited core min(n, range+1). | All marker/phase starts; computational census. |
| Even gate count M | 86q; 2qM, q=n/gcd(n,abs(D)) | M | Nonzero drift 2qD, including massless M=0 mover; visits n sites. | All marker/phase starts; computational census. |

Here D is signed displacement during the first 43 updates from phase zero and
forward direction. Opposite direction negates D. The range is that first path's
spatial range. `tools/phase_gate_census.cpp` enumerates all 2^22 invariant S at
n=3,5,7,9,11,13,43. It computes 2,273 grouped rows. These cycle formulas and the
complete subclass census are computation; the n=43 singleton result is proved in
Lean. They do not classify arbitrary phase-dependent marker rules. Support includes
spectator markers if present. Marker-rate robustness is not a proof of recovery of
a labelled excitation, physical Margin, or a unique least rule in the full space.

## Collision-only binding boundary

| Question | Result | Lean source |
| --- | --- | --- |
| What differs at double occupancy? | Both variants output both ports occupied; only the marker differs. | `CollisionBoundary.double_variants_only_marker` |
| How many named packets turn there? | Not encoded: two reversible labelled lifts give the same Boolean successor but 0 or 2 turns. | `lifts_same_native_rule`, `collision_lift_counts`, `no_native_collision_turn_readout` |
| Can turns occur only at collisions and bind the occupation pattern? | No. Conservation plus passing single occupancy forces free stream ports. Every occupied stream escapes any fixed interval on the infinite cover, even for phase-dependent rules. | `collision_only_ports_identity`, `no_confined_collision_only` |
| Can three packets at least have zero total drift without isolated turns? | No; their current is odd and nonzero. | `three_packet_current_nonzero`, `three_packets_not_at_rest` |

| Packets | Label content | Localized collision-only bound state | Period / turns | Robust? |
| --- | --- | --- | --- | --- |
| 2 | AA, AB, BB | None on the infinite cover. Opposite streams can have zero total current on a finite ring. | No bound-state cycle. Named turns need routing. | No such state. |
| 3 | AAA, AAB, ABB, BBB | None; odd current also excludes rest. | No bound-state cycle. Named turns need routing. | No such state. |

The exclusion holds for all ring sizes when localization is tested on the infinite
cover, and for any phase sequence. `CollisionOnlyAlong` requires passing only at
isolated inputs actually encountered, not at every possible input of the rule. Relabelling the same
free occupation flow does not change this conclusion. General marker-mediated
2/3-packet families are not classified here. Their requested per-packet mass census
needs a native routing/action definition; the Boolean variants do not supply it.

## Autonomous native cycle census

`AutonomousRing` has 10 admissible eight-state site rules. `AutonomousCensus` uses
full stream/marker return and average `Delta*R/T`. The earlier one-reversal-per-return
predicate is now named `OneReversalCycle`; its parity no-go does not exclude this test.
The incoming/output port charts are conjugate. Reflection is the existing central
negation element in Gpm, not an action of every Gpm element or inverse-time conjugacy.

Each kind has two double-occupancy marker options. They coincide on one packet
(`double_flip_unseen`). Empty-site markers stay fixed. Finite data cover ALL positions,
directions and marker words at odd n=3..13 via `tools/autonomous_ring_census.py`.
These exhaustive computations are not kernel-certified cycle covers. General rate and
return proofs, and the concrete 43-site witness, are separate Lean results.

| Kind / rules | Family | Native period T; R | Average per 43 | Lifted displacement | Marker-rate robust? |
| --- | --- | --- | --- | --- | --- |
| 0 / both options | No marker; circulating packet | n; 0 | 0 | ±n | No |
| 0 / both | Adjacent reflecting boundaries distance d; no internal reflector | 2d; 2, 1≤d<n | 43/d | 0 | No: remove a boundary. Finite census; general gap classification not yet a Lean theorem. |
| 0 / both | Single mirror | 2n; 2 | 43/n | 0 | No; at n=43 kernel-certified by `mirror43_not_robust`. |
| 1 / both | Pass and flip marker; circulating | 2n; 0 | 0 | ±2n | Yes for average; not at rest. Period formula structural, general rate/recurrence proved. |
| 2,3 / four rules | Flipping scatterers | T below; R=T/2 | 43/2 | ±T/2 in finite census | Yes for average at all n (`recurrent_half_two/three`, `rate_robustness`). No at-rest cycle in tested sizes. |
| 4 / both | Two-site bounce; marker flips | 4; 4 | 43 | 0 | Yes at all n; exceeds the old strict count ceiling (physical identification open). |

| Odd n | Kind 2/3 primitive periods T (both directions) | R=T/2 |
| --- | --- | --- |
| 3 | 24 | 12 |
| 5 | 80 | 40 |
| 7 | 56,168 | 28,84 |
| 9 | 288 | 144 |
| 11 | 88,440 | 44,220 |
| 13 | 208,624 | 104,312 |
| 43 | Finite recurrence and average 43/2 proved; primitive periods/winding not classified. | T/2 |

Support has two counts: visited sites and the union of all nonvacuum sites over the
cycle, including spectator markers. The static gap visits d+1 sites; the single mirror
and circulating families visit n; the saturated bounce visits 2. A finite ring alone
is not a localization theorem on an infinite substrate. No support cutoff is imposed.
If the 43-state clock phase is retained too, use lcm(T,43) and scale R accordingly;
the average is unchanged. Lifted displacement counts signed steps, not position modulo n.

| Lean result | What it certifies |
| --- | --- |
| `closed_half_rate_two/three` | Marker-population balance forces 2R=T on every closed cycle, all n. |
| `packet_periodic`, `recurrent_passive/half_two/half_three/saturated` | Every finite one-packet state recurs with its stated rate. This is not attraction/self-correction. |
| `saturated_four_return`, `saturated_four_displacement`, `saturated_resting` | Four-tick return, zero lifted displacement, average 43; all n. |
| `AutonomousCensus`: `mirror43_minimal`, `mirror43_resting`, `mirror43_not_robust` | Native minimal period 86, R=2, average 1, at rest; removing the marker gives average 0. |
| `native_average_bound` | Every single-packet native average is ≤43, independent of cycle length. |
| `and_or_marker_embeddings`, `static_receiver_collision` | AND/OR port dynamics both compress to kind 0 with the scalar guard retained. Full two-request states lie outside the eight-state alphabet. |

In the fixed OR chart `(m,false)`, AND always bypasses and is outside the admissible
space (`and_in_or_chart`, `fixed_or_chart_and_excluded`). The AND embedding `(m,true)`
is a different chart, not an invertible reconstruction of the two original requests.

The lightest static at-rest count is 43/n (1 at n=43), but it is not marker-robust
and visits the whole ring. The robust at-rest kind 4 count is 43, but it saturates
43 updates. These static rules do not select an unsaturated electron-like pattern. The stored-clock result above is conditional on different native clock data.
At n=43 this statement is proved for the exhibited static witness and kind 4;
kind 2/3 winding and general static minimality still need formal classification.
`nonstatic_no_unit_average` excludes mean one for kinds 1–4 at ALL n, regardless
of the unresolved winding.

## Full clock-root symmetries

The clock root is `ClockPlane.cu`. The full 43-state reading also uses `cv`.
Do not apply a root-stabilizer invariance statement to that reading without
checking the second clock vector.

| Object | Definition or result | Lean entry point |
| --- | --- | --- |
| Ambient group | All products of E8 root reflections act as integral lattice isometries. | `ClockSymmetry.Weyl`, `rootReflection`, `weyl_norm` |
| Full G₊ | Keep both aligned D4 factors and fix `cu`. Sector preservation is commutation with twice the orthogonal projector. | `Gplus`, `projector_sectors`, `maps_spacetime`, `maps_internal` |
| Full G± | Keep both factors and fix `cu` up to sign. | `Gpm` |
| Quotient | D4 plus D4 has index four. Both factor discriminants receive the same permutation. | `sector_annihilator`, `keyAction_descent`, `diagonal_glue` |
| Glue image | Both full groups induce exactly identity and the spinor-key swap. The clock key (0,1) is fixed. | `full_generation_image` |
| Generators | Six D3 reflections and a two-root glued word generate G₊. An eight-root negation word extends it to G±. | `ClockSymmetryGenerators`, `positive_generators_exhaustive`, `line_generators_exhaustive` |
| Normal form | Each factor permutes and signs its three transverse axes. The two outer signs agree. | `ClockSymmetryNormalForm`, `ClockSymmetryFrames`; `spatial_frames`, `integral_sign_parity` |
| Orientation | The same nontrivial glue swap has spatial determinants -1 and +1. | `swap_orientations` |
| Clock limit | The displayed swap does not preserve the reading that uses `cv`. | `swap_changes_clockReading` |

The [EP generation table](../PMElementaryParticles/OVERVIEW.md#generation-orbits)
adds the existing generation-specific channel placement. This is a separate
restriction from the bare clock root and the two factors.

## Conditional interfaces and decay

The autonomous program does not ask EP to supply a firing pattern, bookings
or tariffs. The following APIs retain their stated hypotheses. They are
kept because existing theorem clients use them, not as another mass program.
The detailed interface contracts remain in the Lean module docstrings.

| Module family | Role | Current scope |
| --- | --- | --- |
| `RingReceiver`, `LocalController` | Reversible stream and guarded receiver operations. | Native operations reused by autonomous rules; a supplied guard alone selects no particle. |
| `Interface`, `Components`, `Values` | Conditional exports, packet-bank lifts and threshold arithmetic. | Kept clients include EP receiver, record and schedule APIs. Their former admission task list is not the autonomous roadmap. |
| `HandoffAdmittance`, `TwoSiteHandoff`, `OpenHandoff`, `OpenReferenceFlow` | Prepared handoff and open-reference transfer identities. | Conditional transport and decay/renewal tools; no new client choice is required for the mass census. |
| `RootClockCalibration`, `ClockedRootTrials` | Supplied pulse/branch calibration and trial histories. | Conditional pulse tests. They do not derive a local physical clock. |
| `BoundaryErasure`, `RecordSupply`, `OddReferenceSource` | Disposal, incoming reference supply and stationary seeds. | Decay and renewal. Closed-ring zero erasure is not gross resource restoration. |
| `JointSuccessorConstraints` | One-way projection and resource-account limits. | Decay. Arbitrary joint locality, charge/readout and primitive-event admission remain undefined. |
| `RefreshSchedule` | Shared-job accounting for supplied work. | Kept conditional accounting; not an open mass-derivation task. |
| `WallCrossing` | Line-bundle chirality crossing result. | Kept as a structural result; its relevance to the autonomous census is not established. |

## Consolidated proof modules

| Module | Consolidation or reason to keep separate |
| --- | --- |
| `AutonomousRing`, `AutonomousRingEnumeration`, `AutonomousCensus` | Rule definition, exhaustive finite rule classification, and cycle/rate proofs. The former 43-site census specialization now lives in `AutonomousCensus`. |
| `LocalMassObstruction` | One density/word API for both static-marker and stored-clock normalization counterexamples. The former clock-specific module is merged here. |
| `ClockSymmetry`, `ClockSymmetryNormalForm`, `ClockSymmetryFrames`, `ClockSymmetryGenerators` | Intrinsic group, normal form, finite certificates, and exhaustive generators. Each layer is used by the next; they are not duplicate groups. |
| `ClockPhaseSymmetry`, `PhaseTimedRing`, `ClockGatedCycle` | Phase action, native timed permutation, and a checked gate family. Each has a separate mathematical contract. |
| `SiteClockReading`, `SiteClockPacket`, `JointInvariants`, `ClockDensityBasis` | Stored field, coupled packet rule, joint accounts and pure-clock basis. A pure-clock basis is not the unclassified mixed basis. |
| `TurnActivityInvariant`, `LocalInvariantRuleTable` | Turn-account certificate and finite native truth-table certificate. They do not select energy. |
| `CollisionBoundary`, `RootCollisionRoutes` | Occupation-only binding obstruction and labelled fixed-payload routings. One does not replace the other. |
| `ClockReferenceBoundary`, `VacuumClockAudit`, `GeometricClockTrial` | Missing-reader proofs, certified fixed vacuum modes, and failed affine geometric trials. They constrain K1 in different state spaces. |

Use [SCOPE](../../SCOPE.md#named-premises) for the physical inputs. Conditional
stored-clock tests do not identify a derived E8 vacuum or a charged particle.
