# PMKAutomaton — checked results

## What KA is

KA defines the aligned E8 root walk, its clock symmetry and the node machine.
It supplies the spin lift, the covariant root-link family, the unitary walk and
the domain-wall fermion on aligned roots. It also supplies node registration,
records and decay interfaces. KA does not select physical seeds, the coin, the
factor order or an occupied sector. EP identifies particles
([EP OVERVIEW](../PMElementaryParticles/OVERVIEW.md)). PMAction owns the generic
wall, cycle and sector mathematics.

The Lean source is the ground truth. This file is a map. Working notes are in
module docstrings. Older round-by-round notes are in git history.

## Scorecard

| Target | Checked result | Open |
| --- | --- | --- |
| Amplitude propagation | Local unitary split, conserved norm (`SplitUpdate.update_unitary`, `update_population`) | Physical seeds, coin, factor order, sector admission |
| Fermion on aligned roots | Exact Wilson domain-wall Hamiltonian; bare rates fixed; doublers gapped (`WilsonRoots`, `FixedWalk`) | Interacting coin, occupied mode |
| Generations | Three keys; the clock reading separates all three (`GenerationClock`) | Key-to-tier and the family order are in FC (`MassHop.ladder_order`, `tierOf`); the frame map for the current is open (TODO, address intertwiner) |
| Light spectrum | Closed-form per-type spectrum under Economy (`LightSpectrum`) | Carrier ratio, flip law, mode map |
| Mass and cost | Line bound pi*Delta per refresh (`LineCount`); one event currency (`MassCurrency`) | Occupied lines; next-order first-generation phase |
| Sector pillars | Capacity and Toll mechanisms (`SectorPillarsCPG`, `SectorToll`); Protocol and Governor at rest in PMAction `RestProtocol` | Map and Margin executions; physical instance |
| Registration | What a tick counts: distinct (type, landing) steps other than the refresh (`PersistenceMechanics.TickRegistration`); a locked mode registers nothing beyond its refresh (PMAction `ModeRecord.mode_tick_registers_nothing`); one event has only forward routes (`PersistenceMechanics.RouteCount`); per-leg price `α`, two legs combine in series (`SectorToll`, PMFlavor `readout_quark_13`) | Applying it to multi-record events (composite wholes, PMAction TODO) |

## Aligned amplitude interface

The six forward roots and six backward roots project to the six cubic
neighbours. The twelve silent roots move in two spatial directions. The split
update multiplies three directional factors and an on-site coin.

| Result | Lean | Limit |
| --- | --- | --- |
| Root supports | `AlignedAmplitude.forward_cubic_neighbours`, `silent_spatial_support`, `no_root_spatial_corner` | Geometry, not operator equality |
| Bare scalar mean is not unitary | `scalar_average_not_unitary` | A matrix lift is not excluded |
| Generation conservation of root stencils | `stencil_preserves_generation` | Any weights |
| Spin lift | `AlignedSpinLift.generator_implements`, `reversal_implements`, `projective_mul` | Projective action |
| Covariant seed families | `SpinRootFamily.full_family`, `full_clock_covariance` | Three seeds; rates free |
| Unitary root walk | `AlignedRootWalk.order_complete`, `walk_unitary`, `walk_preserves_generation` | Supplied links, rates, coin, order |
| Root orbits | `same_orbit_iff`, `root_kind_counts` | Three orbits, sizes 6/6/12 |
| Charged-fermion line | `RootFermion.vector_fixed`, `scalar_fixed`, `root_wall_block`, `root_is_line`, `root_ward`, `fixed_no_doubler`, `charged_energy_uniform` | The aligned-root line at the fixed rates in closed form; its wall block is the Dirac Hamiltonian at the root readings; exact Ward identity; no doublers on the whole zone (Reisz's lower bound); the light energy is within `etaBound → 0` of `√(p² + μ²)` |
| Clock axis | `ClockAxis.clock_is_coordinate_zero`, `roots_match` | `clockReading = chart 0 / 2`; the 24 roots map bijectively to `D4Gauge.roots`, forward/back/silent to `vec 0 = 1/-1/0` |
| Root tick | `RootTick.root_tick_exp` | the ordered aligned-root tick is `exp(-iτH)` up to `Cτ²` for `0 ≤ τ ≤ 1`; `C` does not depend on `k` |
| 4D Euclidean kernel | `RootPropagator.kernel_limit`, `euclidean_limit`, `kernel_periodic`, `rootTick_unitary`, `kernel_isUnit` | `(e^{−iτz} − U)/τ → −i(z − H)` up to `Cτ`, uniform in `k`; at `z = −ik₀` the limit is `−k₀ + iH`; period `2π/τ` in real `z`; invertible at every `k₀ ≠ 0` |
| Fourier transport | `hop_plane`, `unitary_sector_intertwiner`, `homogeneous_sector_charpoly` | Equal spectra on a common homogeneous domain |

## Full clock-root symmetries

The clock root is `ClockPlane.cu`. The full 43-state reading also uses `cv`.
Check the second vector before applying a root-stabilizer statement.

| Object | Result | Lean |
| --- | --- | --- |
| Ambient group | Root reflections act as lattice isometries | `ClockSymmetry.Weyl`, `weyl_norm` |
| Clock-silent reflections | Reflection in a root that reads zero (22 roots) keeps every clock reading | `ClockSymmetry.reflection_preserves_clockReading`, `clock_silent_root_count` |
| Ten aligned placements | Each is the certified placement moved by a word of silent reflections; all aligned and distinct; no other aligned placement exists (all 960 aligned A3-chain + completing-root tuples have one of the ten internal D4s) | `ClockSymmetry.placementWords`, `moved_placements_aligned`, `moved_placements_distinct`, `aligned_placements_are_ten` |
| G+ | Keep both D4 factors, fix `cu` | `Gplus`, `projector_sectors` |
| G+- | Fix `cu` up to sign | `Gpm` |
| Glue image | Identity and the spinor-key swap; clock key (0,1) fixed | `full_generation_image` |
| Generators | Six D3 reflections and a glued word | `ClockSymmetryGenerators.positive_generators_exhaustive` |
| Clock limit | The swap does not preserve the `cv` reading | `swap_changes_clockReading` |

## Generation keys

KA supplies the generation count: three nonzero glue keys. EP takes this as an
upstream input to the Tier Ladder (`CoefficientPremises`).

| Key | EP index | G+ orbit | Full-reading orbit | Root readings (+1, -1, 0) | Silent count |
| --- | --- | --- | --- | --- | --- |
| (0,1) | 0 | 1 | 1 | (7,7,2) | 2 |
| (1,0) | 1 | 2 | 1 | (4,4,8) | 8 |
| (1,1) | 2 | 2 | 1 | (4,4,0) | 0 |

- `breaking_chain`: 3 -> 1+2 -> 1+1+1. `histogram_table`, `silent_separates`:
  the reading histograms separate all three keys. No invariant is selected as a
  physical price.
- `zero_rate_at_every_key`: geometry does not require a positive re-sync rate.
- Silent-root observation: at the reordered keys (1,1), (0,1), (1,0) the silent
  counts are 0, 2, 8 = 2 n^2 (`silent_tier_square`); silent-span ranks are 0, 1, 4
  (`silent_span_ranks`, `tier_not_silent_dimension`). This is the lead for the
  key-to-tier map. It is an observation, not an identification.
- `SilentFrame`: key (0,1)'s silent roots are the clock root +-cu
  (`clock_key_silent_is_clock`). Key (1,0)'s are four roots, each half
  spacetime and half internal; the spacetime parts are orthonormal
  (`T_orthonormal`), share one internal direction (`frame_split`) and have
  time component +-1/2 (`time_components`). Key (1,1) has none.

| Index | KA key | Omitted class | Occupied classes |
| --- | --- | --- | --- |
| 0 | (0,1) | 2 | {0,1} |
| 1 | (1,0) | 0 | {1,2} |
| 2 | (1,1) | 1 | {0,2} |

`GenerationIndex.index_table` and EP `GenerationIndexBridge.table` join the index
sets. They are not the same state label. `no_unique_root_survivor`,
`no_full_survivor`: the conservation tests select no unique physical index.

## Domain-wall fermion on aligned roots

| Result | Lean | Scope |
| --- | --- | --- |
| Wilson identity | `WilsonRoots.root_hamiltonian_eq`, `rest_sum` (W = 6a0+6a1+12a2), `rest_light_eigenvalue` | Exact additive Hamiltonian; light gap = PMAction `DetuningGap.lightGap` |
| Cubic restriction | `WilsonRoots.cubic_restriction` (`cubicRates` = (1/4, 1/4, 0)) | PMAction's cubic sine model is this Hamiltonian with the silent roots off, at reflected momentum; the fixed walk keeps the silent roots |
| Fixed bare walk | `FixedWalk.fixed_unique`: a0 = a1 = 1/12, a2 = sqrt(2)/12; W = m0 = 1+sqrt(2) | Under reversal, unit speed, leading light isotropy |
| Doublers | `FixedWalk.fixed_doublers_gapped`; `WilsonRoots.corner_gap` | Every nonzero corner gapped |
| Graded walls | `AlignedSpinLift.gradedDoubled`; `GradedWalls.cover_hamiltonian_covariant`, `graded_preserves_locking` | Generic algebra in PMAction `WallRest` |
| Light gap | PMAction `WallRest.light_eigenvalue`: m = sqrt(delta^2+1/4) - 1/2; m(m+1) = delta^2 | Detuning is an input |
| Directed hop is not a root member | `WallBridge.directed_not_root_member`, `odd_seed_stabilizer` | Blocks the directed-link instance |
| Within-wall coin family is zero | `CoinWall.within_walls_only_zero` | No moving packet from that placement |
| Scalar link | `LinkCrossing.no_scalar_repairs_directed_hop`, `domainwall_hop_map` | Common wall space; no scalar vertex defined by charges |
| Orientation | `FixedWalk.orientation_classes`; `same_order_masses_can_differ` | Two classes; arrow reversal can change masses |
| Isotropy tests | `GenerationIndex.simultaneous_isotropy`, `light_jet_isotropy_iff` | Detuning free |

## Typed modes and charge

Spin and walls act on spacetime Sites. Type and charge act on an independent
internal carrier factor. The generation key is a third factor.

| Result | Lean | Scope |
| --- | --- | --- |
| Factor construction | `TypedModes.onSites`, `liftInternal`, `clifford_internal_zero`, `mode_card` (192 labels per class chart) | Constructed mode space |
| Line additivity | `LineCount.independent_lines_add` | Lines that do not interact run under the Kronecker sum of their Hamiltonians; on the product of their modes the eigenvalue (so the phase per tick) is the sum. Interaction is the binding, priced as the interface overhead |
| Record labels (bridge (b)) | `RecordLabels.record_labels`, `lifted_mode`, `lifted_charge`, `charge_conserved`, `species_conserved`, `electron_label` | A PMAction record lifted as `A ⊗ 1` keeps its phase, carries its label's charge and conserves charge and species |
| Left label on full `Sites` | `RecordLabels.chiral_split`, `kinetic_keeps_left`, `flip_moves_left` | The left label is the charged-current projector `(1 - Gamma)/2` everywhere. The kinetic part keeps it; the `beta` part (detunings, wall hop) moves left to right. On the zero kernel the left label is wall 2 (`WallChiralCurrent.kernel_projector`), so wall 2 reads the left types |
| Scalar coupling on full `Sites` | `RecordLabels.massLink_scale`, `massLink_flips`, `massLink_moves_left`, `coupling`, `coupling_transport` | `massLink m = m · massLink 1`; it flips chirality and moves left to right everywhere; the coupling is `phi` times the inter-wall hop, and transporting the left doublet by `U` is transporting `phi` by `U`. The strength is the row (FC) |
| Record reversal | `RecordLabels.reversal_hw`, `reversal_update`, `reversed_rest_mode`, `reversed_record_phase` | The graded reversal maps `Hw a b` to `-Hw b a`: the update at `tau` goes to the wall-exchanged update at `-tau`. The rest record goes to energy `-E`, phase `exp(+iE tau)`. The wall family's rest rate is the Wilson scalar `W`, the scalar part of the detuning `W - m0` (`wall_rate_is_detuning`) |
| Toll on refresh labels | `VertexTicks.tick_frequency`, `record_toll`, `service_card`, `target_card` | Each service is booked once per refresh, so the leg frequency is `1/32` for every labelling. With legs = active-tick services, orientation = input/output address, target = axis × tick cell, `tollTerm` is the keeping probability times the non-aliased fraction. From the update: the refresh reverses every port, so the record's valid returns are a reference and its reversal (`valid_returns_eq`, `toll_from_update`); Protocol is one successor among the `167` residual cells (`record_protocol`) |
| Charge and species conserved | `operator_preserves_charge_and_species`, `controlled_commutes` | Per-type carrier data allowed |
| Economy zero modes | `zeroMode_charge_and_type`, `charge_table` (u 2/3, d -1/3, nu 0, e -1) | Under `SameIncidence`, `EconomyPerType` |
| Shared flip | `SharedFlip.not_type_blind`, `arbitrarily_small_counter`; `TypedModes.shared_flip_requires_equal_products` | Shared rates are a premise |
| Raw carrier readout | `SectorCharge.full_carrier_table`, `reserved_axis_table` | Coordinate identities |

## Light spectrum and carriers

| Result | Lean | Scope |
| --- | --- | --- |
| Forward spectrum | `LightSpectrum.plus_spectrum`: zero lightest; product k^4 t^2 (t^4+t^2+1) | Economy, equal carrier norms |
| Forward bounds | `plus_bounds`: m2/|delta|^2 in [1, 1+1/t^2] for t >= 2 | |
| Reverse spectrum | `reverse_characteristic`; `reversed_exact_counterexample` | Different hierarchy (t^5) |
| Reciprocal branch | `reciprocal_normalized_invariants`, `CarrierRatio.reciprocal_spectrum_ratio` | Mass ratio does not tag K/k vs k/K |
| Read-priced flips | `FlipReadPricing.type_spectrum_selection`, `persistence_selects_reads` | Requires supplied spectra and costs |
| Event currency | `LightSpectrum.forward_event_invariants` | Principal branch |
| Exported invariants | `Values.lightPlusTraceQ`, `lightPlusProductQ`, `lightReverseTraceQ`, `lightReverseProductSqQ` | No fit |

## Carrier ratio: what the tree supplies

`CarrierRatio.economy_ratio`: t^3 = |K|/k under Economy and equal small norms.
`free_carrier_family`: a continuous family satisfies Economy. No existing object
selects a finite positive ratio.

| Kind of object | Examples | Why it does not fix K/k |
| --- | --- | --- |
| Labels and counts | `ReferenceAxis`, `ReferenceEconomy.servedCount`, `CarrierEvents.carrier_card` | A count is not an amplitude |
| Stationarity | `ReferenceDetuning.stationary_iff`, `NativeReferenceBackground.stationary_iff` | Common value stays free |
| Node networks | `NodeAmplitude.node_series`, `ReferenceNodeBoundary.equal_floating` (alpha/2), `equal_clamped` (alpha/3) | Conditional admittance, not a Hamiltonian rate |
| Wall routing | `NodeCarriers.reference_wall_direct_zero`, `other_wall_invisible`, `wall_asymmetry` | Opposite-wall process free |
| Balanced refresh | `MaximinRefresh.maximinRefresh`, `active_runs`, `stream_gaps`, `stream_card`, `idle_unique`, `worst_run_lower_bound` | The witness has runs 2/3 and stream gaps 5/6. Idle uniqueness is structural; stream uniqueness is checked by the tool. The latency objective is a reading of probability maximin |
| Stream naming | `MaximinRefresh.serviceIndex`; `tools/refresh_maximin_schedule.py` | Eight of 24 namings minimize the combined worst wait at four slots. Sector and direction alternation tie. The bank/port/wall map is open |
| Reference bookings | `MaximinRefresh.bank_booking_sizes`, `bank_booking_subsets`, `every_quota_fits` | Every quota zero through eight fits a supplied stream; its 256 subsets are resource options. The tool retains every best-spread subset at each quota. A maintenance/read contract is open |
| Event placement | `MaximinRefresh.slotAdjacent`, `adjacency_annotations`; `tools/refresh_maximin_schedule.py --execution` | Ownership changes temporal adjacency. No class-one/class-two primitive is mapped to a service. Both stream families leave event adjacency and phase open |
| Schedules | `RestSchedule.carrier_ratio_not_narrowed`; `SubstrateSchedule.residual_does_not_fix_ratio` | Fixed refresh (43 slots, 32 services, 11 idle) leaves the ratio free. Label-event transport and phase are not assigned |
| Kinetics | `FixedWalk.fixedRates` | Root kinetics, not carrier entries |

Missing object: an admitted joint labelled execution of the reference and the
charged sector on the fixed refresh (service ownership, primitive events,
common clock, reference response, amplitude-to-event map).

## Phase units, lines and the mass unit

One event is one radian of rest phase per refresh (Delta ticks). A classical
reversal is not one radian (`WallRestPhase.one_turn_to_phase`: pi per turn).

| Result | Lean | Limit |
| --- | --- | --- |
| Line maximum | `LineCount.line_maximum_in_events`: pi*Delta per refresh | Not a physical line state |
| Lines needed | `LineCount.sector_needs_lines`: n >= ceil(m/(pi*Delta)) | Additivity is an explicit hypothesis |
| Update inventory | 24 roots and 12 geometric lines per D4 sector; 64 roots per nonzero key | Not phase-carrying lines |
| One currency | PMAction `MassCurrency.energy_events`; `OccupancyCost.massEvents` | Branch and tick identification |
| First-generation zero | `TypedModes.charged_lepton_currency_tension` | Needs a next-order correction |

The F1/F2 mass-unit fork is resolved in EP by Rule 1 partitioning
(`SectorCapacity`); the electron is the unit and the Margin floor
(`UnitSubsumption`).

## Sector pillars

`PersistenceMechanics.PillarNecessity.six_necessary` applies within its robust
model class. The record's six pillars are theorems of its execution (PMAction `Execution`, FC `RowRecord`); `SectorPillars` keeps the label facts and the gauge-Map screen.
No physical instance is asserted.

| Pillar | Mechanism | Lean | Status |
| --- | --- | --- | --- |
| Capacity | Rest-phase demand <= pi*Delta per line | `SectorPillarsCPG.capacity_is_generic`, `excess_needs_lines` | Derived budget; occupied lines open |
| Protocol | Unitary locking of both wall components | PMAction `RestProtocol.restProtocol_coherent`, `nonzero_energy_both_walls`, `noHop_unlocks` | Closed at rest (`rest_record_persists`); `single_wall_reference_counterexample` at zero energy |
| Governor | Unit norm gain; restricted crossings; gapped doublers | PMAction `RestProtocol.split_update_governor`, `restRecord`; `fixed_doubler_restriction` | Feedback read as the amplitude norm |
| Toll | Registered tick duration; alpha per node leg | `SectorToll.duration_floor`, `registered_not_zeno`, `calibrated_leg_price`; `PersistenceMechanics.TickRegistration` | Registration settled: distinct (type, landing) steps per tick |
| Map | Record correction toward the reference | `ColourMap.physical_map_necessary`, `no_signal_not_persistent`, `vacuum_reference_not_persistent`, `lone_colour_not_persistent` | No partner, no gauge-invariant colour readout, no Map; the drift is `UncorrectedWander`'s; `stabilizer_not_readout_blind` |
| Margin | Energy release to a cheaper final; an open channel leaves no room | Decay `SectorStability`, `MuonTransition.open_channel_not_persists`; PMAction `HandoffUpdate.Split.open_channel_drains` | Record thresholds from EP `CatalogueSelection` |

Typed enumeration (spin suppressed): 96 raw labels, 90 after gauge Map, 45 with
the optional vacuum lock (`screen_counts`). Survivors are records with executions, not screen
completions; isolated colour is excluded by EP `ColourConfinement.isolated_colour_records`.

## Sector response and disturbances

| Result | Lean | Limit |
| --- | --- | --- |
| Two-stream dispersion, time dilation | PMAction `SectorBudget.certified_dispersion`, `lattice_time_dilation` | Comparator branch only |
| Operational action per tick | `NodeAction`; generic `OperationalBilling`; `SectorBudget.refresh_bill` | Global equality follows from calibrated owned operations and local bounded phase/work debt; physical node inventory, clock and coupling remain unconstructed |
| No disturbance case | `OperationalClock.no_disturbance` | Idle rate zero allowed |
| Key transfers in root words | `SectorDisturbance.root_key_changes_zero` (0, 0, 0) | Not a count of state changes |
| State changes at every key | `key_conservation_not_state_invariance` | Key projector commutation is not state invariance |
| Background events per refresh | Undefined | Occupied state, interaction and schedule not supplied |

## Node operational action

`NodeAction.refresh_frequency` gives f=1/Delta refreshes per substrate tick, and
`refresh_duration` reuses the physical record clock's period. Identifying primitive/walk
operations with those ticks is still an admission. `registered_count` derives K from the
sum of per-tick `TickRegistration.registered` cardinalities of supplied execution words;
it does not replace K with 32 opportunities. Registration excludes the already-paid refresh;
`nodeCycle` therefore combines a supplied baseline inventory with those extra events, and
`node_count` gives total K as baseline count plus extra registrations. An empty extra census
does not remove a coherent mode's positive phase or its baseline work. `registered_count_le_steps` and
`returning_count_zero` distinguish opportunities, internal steps and registered events.

`serviceCycle` partitions the existing service inventory into a reference subset and its
complement. The accounts are disjoint and total 32 (`reference_account`, `remaining_account`,
`service_partition`); a reference booking inside those services is not 32 plus a surcharge.
Physical reference, record, interface and whole operations are not proved to be exhausted
by that inventory. Every reference quota remains possible under resource bookkeeping.

`action_eq_work` specializes the generic bridge to explicitly arriving physical work;
it does not require selecting a node whole generator.
It derives the global operational-action equality from a calibrated uniform primitive price,
a bijection to the actual complete primitive inventory, matching slot/charge equations, and
a repeating bounded debt receiving that demand on the same clock. The inventory bijection
must include all baseline, reference, record, interface and whole primitives exactly once;
using sum tags alone does not prove physical non-overlap. It does not construct
that debt/state law or identify the whole model's demand with the walk's principal phase.
Different account prices use generic `parent_action_eq_phase`, not a fitted mean price.

The service-only unit-price action is strictly below pi (`unit_service_not_saturated`).
`service_saturation_iff` states the price that saturation would require; it does not select it.
A registered transition's duration floor, a calibrated through-leg expected price and a
substrate event fraction price different objects. `leg_action` retains that distinction;
zero node legs does not prove a free in-cycle transfer. Do not weight a successful-event count
by the trial's through probability a second time.

`branch_phase_invariant` shows K2 Born weights alone cannot select absolute phase. Generic
`retiming_total` also shows that a fixed operation census and prices have the same bill under
slot relabelling. The missing class/operator/primitive-to-clock intertwiner must select actual
class-1 placement. A whole-held response could impose order once constructed; the scalar bill
alone does not. No physical node line count or absolute operational action has been selected.
Tests and report: `tools/node_action_tests.py`, `tools/node_action_report.md`.

## Static walls and reversal

| Result | Lean | Scope |
| --- | --- | --- |
| One static wall | `WallRestPhase.one_spectrum`: 86-cycle; lowest nonzero phase pi per Delta ticks | Zero mode remains |
| Two static walls | `two_wall_spectrum`; `phase_workload_width`: period phase x width >= pi*Delta | Walls are inputs |
| Reversal at rest | `RestReversal.rest_reversal_both_beta`, `rest_reversal_both_outer` | Both beta and both outer components |
| Zero phase vs rates | `cancellation_counterexample`, `zero_rates_no_transport` | Zero phase does not force zero rates |

## Node registration, records and decay

These APIs state node processing with explicit inputs. They supply no particle
mass and no amplitude generator.

| Module family | Certifies | Input or open link |
| --- | --- | --- |
| `RingReceiver`, `LocalController` | Reversible streams, guarded operations | Readout and record interpretation |
| `Interface`, `Components`, `Values` | Conditional exports, packet banks | Register ownership |
| `NodeInterface` | The node as a composite of three class services; labels in `ZMod 3`, relative class reads (`node_reads_relative`), absolute reference read (`node_reads_absolute_of_ref`), one service reads nothing, capacity bound (`node_capacity_needed`) | Reference is an input; class-2 adjacency and the K1/K2/K3 contracts are open |
| `NodeAction` | Common-period rate, registered operation census; ownership partition; node specialization of the local-debt billing bridge; unsaturated service example and Born-phase invariance | Primitive inventory/update completeness, calibrated prices, physical clock/phase coupling and event order remain admissions |
| `NodeRecord` | Born branch weights: `branchWeight`, `branch_is_born`, `branch_weights_sum`, `branch_weight_nonneg` | `RingReceiver` port/request identification; registration tolerance |
| `NodeBoundary` | Class walls and modes moved from Flavor `TransferGraph`; `legs` counts node crossings (0, 1, 2 for classes 0, 2, 1); `adjacent_iff_legs`, `continuous_iff_legs`, `class_two_starts_inside` recover the transfer flags | Supplied transfer classes |
| Node interior | The reference's support lies on `refWall` (`reference_support_wall`, `reference_support_nonempty`); it couples to that wall and no other (`couples_iff`); `startsInside_iff_couples` derives the interior | The PM reading that a system's interior is what its held record couples to (`CompositeExecution.Interface`) |
| `HandoffAdmittance`, `TwoSiteHandoff`, `OpenHandoff`, `OpenReferenceFlow` | Handoff and reference transfer identities | Source preparation, renewal |
| `RootClockCalibration`, `ClockedRootTrials` | Pulse and trial calibration | Supplied pulses |
| `BoundaryErasure`, `RecordSupply`, `OddReferenceSource` | Disposal, reference supply, seeds | Gross renewal |
| `JointSuccessorConstraints` | One-way projection, resource limits | Occupied successor |
| `RootCollisionRoutes` | Reversible port routings; payload and charge conserved | Not a selected vertex |
| `RefreshSchedule`, `WallCrossing` | Shared-job accounting; chirality crossing | Node work; state identification |

## Retained classical limits and counterexamples

The classical receiver particle trials are retired. These results remain as
mathematical comparisons, not physical premises.

| Result | Lean |
| --- | --- |
| Zero-turn moving packet, recurrence | `ClassicalLimit.passive_reversals`, `recurrent_passive` |
| Even full-cycle turn count | `ClassicalLimit.closed_cycle_even` |
| Workload x width >= Delta | `RestWorkload.time_le_width_turns`, `width_average` |
| Static markers attain the bound | `two_markers_sharp`, `one_static_marker` |
| 86-tick at-rest pattern (supplied phase) | `ClassicalLimit.SingleGate.unit_cycle` |
| Static mirror not robust | `NoGo.mirror43_not_robust` |
| Phase-blind readers fail | `NoGo.Reader.no_packet_reader`, `no_receiver_field_reader` |
| No fixed covariant serial frame | `NoGo.SerialFrame.no_fixed_equivariant_frame` |
| Sector directions are not root events | `NoGo.CarrierDirections.ambient_not_integral` |
| Collision occupations do not fix turns | `NoGo.Collision.no_native_collision_turn_readout` |
| Affine clock trials fail at rest | `NoGo.AffineClock.no_at_rest_return` |

## Ownership: KA versus PMAction

| KA module | PMAction owner | KA keeps |
| --- | --- | --- |
| `WallRestPhase` | `CyclicSpectrum`, `TwoStreamDispersion.flip` | The 43-clock marked walk and workload comparisons; `coherent_held_const` (a refresh-reversed direction is not held: one value on both), `no_marker_direction_held` |
| `SectorBudget` | `PMAction.SectorBudget` | `refresh_bill` only |
| `GradedWalls` | `WallRest`, `DomainWallSpectrum`, `DetuningGap`, `WallSeesaw` | E8 cover and clock covariance |
| `LinkCrossing`, `WallBridge` | `WallRest.directed_generator`, `WallChiralCurrent` | E8 coefficient map, seed-stabilizer obstruction |
| `RestWorkload` | `GeneratorSelection.turnCost`, `RestPhaseBridge` | Receiver rules, return and marker workload |
| `AlignedRootWalk`, `SpinRootFamily` | `AlignedWalk`, `RootLinkSymbol` | E8 roots, glue keys, orbits, seed transport |

## Retired

| Approach | Why | Reference |
| --- | --- | --- |
| Internal-axis Dirac placement | Spin, walls and type must be separate factors | Replaced by `TypedModes`; the removed declarations are listed in git history (`PLACEMENT_RETIREMENT.md`) |
| Classical receiver particle census | Does not select the amplitude generator | `ClassicalLimit`, `NoGo` |
| Stored per-site particle clock | Not derived from the walk | `NoGo.Reader` |
| Light-spectrum carrier ratio as Margin radius | Wrong identification | EP `SectorStability` owns Margin |

See [TODO](TODO.md) for open work and [SCOPE](../../SCOPE.md#named-premises) for premises.


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Clock/key actions, aligned geometry, key-preserving walk and indexed mode placement | GenerationKeys; PMAction.GenerationEncoding/Walls; generic wall algebra | EP generation identity; FC MassHop; PMFlavor transport | Check GenerationClock/GenerationIndex, then the EP pairing bridge. A silent count is not a mass or family. |

The former PMAction `LightSpectrum` and `CarrierRatio` sources are now generic
PMAction algebra. `SharedFlip` is an FC mass-rate reading. KA keeps its
geometry and clock instances, with imports from the canonical owners.


## H-independent node laws and stationary reference

The earlier construction boundary in `tools/node_execution_report.md` is superseded as a
prerequisite: response and schedule geometry do not require selecting H, a mode or theta.
`tools/node_laws_report.md` contains the PMAction-to-node status table and scope distinctions.

| Result | Lean object | Scope |
| --- | --- | --- |
| Stationary reference / repair capacity | `NodeLaws.reference_persists`, `reference_service_iff` | Canonical VacuumCell(1,0); loaded n-line service persists iff w<=n*pi |
| Stationary parts | `CompositeExecution.WithStationaryParts`, `NodeLaws.withReference_persists` | Reuses host whole/binding/Interface; disjoint additional stationary accounts; no forced Map/Protocol |
| Unitary response | `NodeLaws.response`, `reference_response`, `hermitian_response` | Every admitted U/H; fixed reference has zero displacement; controlled kinetic remainder reuses Main |
| Born constraints | `born_rows`, `born_columns`, `born_reference_column`; NodeRecord nonnegativity | Doubly stochastic transfer probabilities; no chosen generator or absolute phase |
| Schedule ledger | `ledger` via WeakField available/clockSpeed | 43 slots, 32 active, 11 free; residual availability 11/43, not refresh frequency or physical speed |
| Forward opportunity order | `serviceTime`, `service_gaps`, `service_successor`, `service_next_cycle` | Actual active slots in absolute root time, with Nat's causal preorder |

NodeBoundary's reference-wall coupling permits either a separately owned stationary part or a
shared binding reference; it does not select ownership. Sites-wall and three-class amplitude
spaces still need a physical lift before wall support becomes transfer-matrix constraints.
Zero-leg class 0 is not forced to have identity U or zero total action. Spatial Margin is not
registration tolerance; stationary reference admission does not itself derive active repair.
The attachment retains the host label reference and cannot automatically use stationary
slack to repair an overloaded host. A shared resource/metadata extension remains open.

`NodeAction.action_eq_work` replaces the retired action_eq_demand: the old composite argument
was used only to project its arbitrary whole demand. Arriving work is now explicit, with the
same realized inventory, calibrated charge, clock, local phase/service debt and boundedness
premises. The universal unitary response and stationary service account coexist with that
bill without selecting H or theta. ReserveSelection still requires persistent cheaper supply
alternatives and the conserved-reserve/debt identification.

Class-1 event placement remains open: actual opportunity adjacency does not identify entry
and exit events or break the service naming/booking ambiguity. Choosing an H is not needed
for the capacity/order results above. The same division applies to a nucleon whole.


## One-reference transition law

`NodeLaws.robust_fixed_iff` applies PersistenceSelections.robust_iff on Fin 3 with X=U-I:
robust fixation under independent class phases is exactly identity columns on the reference
support. The earlier dimension objection does not obstruct this theorem. `class_exchange_split`
is the general diagonal/off-diagonal identity; it does not make a finite update's diagonal
unit phases or identify that update with the native exchange generator.

`OneClassNode U r` and `one_class_node` give the exact conditional 1 direct-sum U(2) law:
a unitary fixing e_r fixes its row and column, and its complementary referenceBlock is unitary.
Physical Economy selection still needs an admitted candidate/price comparison; the three
PersistenceSelections support theorems do not themselves define that minimizer. Singleton
support is only a multiple of e_r until normalization and global-phase choice are supplied.
See `tools/one_class_report.md` for the premise tests and the exact boundary of the claim.

Flavor's rot23, rot13, rot12 satisfy this law with reference classes 0,1,2. Their existing
rightmost-first product has reference order 2,1,0, while transfer labels have order 0,1,2.
The service schedule does not assign these events to opportunities; class-1 placement remains
open. The generic tripled ring Laplacian API is deleted; residualClock is renamed
availableFraction, which remains 11/43 and carries no clock interpretation.
