# PMKAutomaton — checked results

## How the node and amplitude layers work now

KA defines the aligned E8 root walk and the node machine.
The clock symmetry fixes the root classes. The spin lift acts on the
amplitudes. The covariant root-link family gives the allowed coefficients.
The ordered walk is unitary for supplied normalized links, rates and coin.
These results do not select physical inputs or a factor order.

The node machine handles registration, records and decay. Its interfaces
state the inputs for handoff, reference supply and renewal. The retained
classical limits test receiver rules; they do not select amplitude modes.
See [EP](../PMElementaryParticles/OVERVIEW.md) for particle identification.

The [node roadmap](TODO.md#node-machine-roadmap) covers registration and decay.
The [PMAction tasks](../PMAction/TODO.md#amplitude-spectrum-links) cover the
physical generator and its required workload.

## Current scorecard

| Target | Checked result | What is still open |
| --- | --- | --- |
| Amplitude propagation | Local unitary split and conserved norm (`SplitUpdate.update_unitary`, `update_population`). | Physical seeds, rates, coin, factor order and sector admission. |
| Mass and classical cost | `RestPhaseBridge.frame_kac_error`, `exact_energy_conserved`; the line bound is `LineCapacity.lineBudget`. | Native workload, action, energy reference and sector-dependent turn parameters. |
| Photon comparison | Kind 1 has zero turns and finite-ring recurrence (`ClassicalLimit.passive_reversals`, `recurrent_passive`). | Physical photon sector and polarization belong to the amplitude walk. |
| Electron comparison | A supplied-phase 43-site pattern returns in 86 ticks, turns twice and has zero drift (`ClassicalLimit.SingleGate.unit_cycle`). | This is not a native electron identification. No stored local clock is assumed. |
| Colour composites | PMAction has unitary confined axis factors (`ConfinedWalk.cube_axisStep_unitary`). | The interacting sector spectrum; fixed-payload pass/exchange does not select an interaction vertex. |

## Aligned amplitude interface

The six forward roots project to the six cubic neighbours. The backward
roots have the same spatial support. The twelve silent roots move in two
spatial directions. No single root makes a three-axis spatial corner.
The split update instead multiplies three directional factors and an
on-site coin. This support match does not identify the two operators.

| Result | Lean entry point | Limit |
| --- | --- | --- |
| Forward and backward cubic support | `AlignedAmplitude.forward_cubic_neighbours`, `backward_cubic_neighbours` | Geometry, not matrix equality. |
| Silent support and split corner | `silent_spatial_support`, `no_root_spatial_corner`, `split_triple_link_nonzero` | One-root events and split ticks have different stencils. |
| Native Clifford coefficients | `native_coefficient_intertwining`, `split_coefficient_not_scalar` | Existing odd-carrier admission; spacetime assignment is open. |
| Bare scalar mean fails unitarity | `scalar_average_parity_zero`, `scalar_average_not_unitary` | A matrix lift or generator is not excluded. |
| Root-stencil generation conservation | `stencil_preserves_generation` | Holds for any matrix weights; does not select them. |
| Payload conservation criterion | `stencil_payload_commutes`; PMAction `WallExchange.payload_symmetry_iff` | Physical charge needs both directed-link commutators. |
| Spacetime spin lift | `AlignedSpinLift.generator_implements`, `reversal_implements`, `projective_mul` | A projective pullback of the existing Gplus/Gpm spacetime action; the classical carrier permutation is separate. |
| All covariant seed families | `SpinRootFamily.full_family`, `seed_parameters_injective`, `full_clock_covariance` | Three stabilizer-compatible normalized seeds; the full line stabilizer adds explicit reversal equations and equates forward/backward rates. |
| Exact symbol and rest product | `SpinRootFamily.symbol_unitary`, `rest_matrix`, `wall_rest`, `rest_phase_bound` | No physical seed, scalar rest angle, vacuum or factor order is selected. |
| Actual unitary root walk | `AlignedRootWalk.order_complete`, `walk_unitary`, `walk_preserves_generation` | Supplied normalized links, rates, coin and fixed order. |
| Full clock-group root orbits | `same_orbit_iff`, `root_kind_counts`, `three_seed_formula`, `invariant_rates_iff` | Three orbits, sizes 6/6/12; three seed matrices constrained by stabilizers and three scalar rates. |
| Fourier and sector transport | `hop_plane`, `step_plane`, `run_plane`, `unitary_sector_intertwiner`, `homogeneous_sector_charpoly` | Exact lattice-character symbols and equal spectra on a common homogeneous periodic domain. No physical slice is selected. |


`GeneratorConstraints` and `GeneratorSelection` live in PMAction. The EP
`GeneratorConstraintBoundary` supplies actual-root certificates downstream.
That adapter cannot move into PMAction: it uses the later EP placement.
The [EP generation table](../PMElementaryParticles/OVERVIEW.md#generation-orbits)
separates raw root symmetry from the retained channel/reference restrictions.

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

## Generation breaking by the clock

`GenerationClock` uses the raw aligned keys. EP's `TrialityWalk.key_index_table`
links them to `GluedExcursions.generationAt` in the order below. The full
reading is `ClockRing.clockReading`; it uses both `cu` and `cv`. The key of
`cu` is (0,1), while `cv` has key zero; both vectors read zero on the clock
(`plane_key_table`). Fixing two independent glue classes is thus not the
reason the full plane separates the keys.

| Key (EP index) | Stabilizer in G₊ | Root-group orbit size | Full-reading orbit size | Root counts at readings (+1, −1, 0) |
| --- | --- | --- | --- | --- |
| (0,1) (0) | All G₊ | 1 | 1 | (7,7,2) |
| (1,0) (1) | Kernel of `generationHom false` | 2 | 1 | (4,4,8) |
| (1,1) (2) | Kernel of `generationHom false` | 2 | 1 | (4,4,0) |

`stabilizer_clock`, `stabilizer_other` and `reading_stabilizer` give the
actual subgroups. The kernel can still move lattice vectors. These are not
claims that those stabilizers contain only one lattice map. Each key is
fixed by the subgroup that fixes `cu` and `cv` pointwise (`plane_fixes_keys`,
`plane_stabilizer`). The full-reading subgroup also fixes every key
(`reading_fixes_keys`). This follows from histogram preservation for every
representative, not just failure of the displayed swap.

`breaking_chain` proves 3 → 1+2 → 1+1+1. The first 3 is the orbit under all
permutations of the three keys. G₊ is already the clock-root stabilizer;
this theorem does not add an ambient physical triality symmetry. The raw
orbit sizes separate the clock key from the pair. Full-reading orbit sizes
separate none. The reading histograms, and even their silent counts 2, 8, 0,
separate all three (`histogram_table`, `silent_separates`). Raw root counts
are 64 at each key. No one invariant is selected as a physical cost.

| Natural invariant | Values in key order (0,1), (1,0), (1,1) | Separation |
| --- | --- | --- |
| G₊ key-orbit size | 1, 2, 2 | Clock key versus pair |
| Full-reading key-orbit size | 1, 1, 1 | None |
| Raw coset root count | 64, 64, 64 | None |
| +1 count (also −1 count) | 7, 4, 4 | Clock key versus pair |
| Silent count | 2, 8, 0 | All three |
| (+1, −1, 0) histogram | (7,7,2), (4,4,8), (4,4,0) | All three |

These values follow from the fixed geometry. No theorem chooses one of them
as the physical re-sync price, or gives a rule for weighting the histogram.

The zero-rate family has the identity rest symbol at all keys, including
the two keys not fixed separately by G₊ (`zero_rate_at_every_key`,
`zero_case_not_exclusive`, `zero_rate_refresh`). The latter proves zero
total crossing angle and return after 43 ticks. Thus geometry alone does not require a positive
re-sync rate. A visit once per refresh and its action price remain open.
Flavor `GenerationPersistence.persistence_selects_balanced` requires a
bounded-backlog premise and selects balance, not positive traffic.
`GenerationLink` supplies its cost symmetry; `GenerationBreaking` treats
the reference exchange. Keep that exchange distinct from the raw clock
exchange: `ExchangeConventions.reference_transport`, `exchanges_distinct`.
EP `TrialityWalk.reference_ray_fixes_generations` already proves the
separate result for a retained reference ray.

## Sector cKf

The clock identity below is for the existing two-stream comparator. Its
centered principal phase is E = arccos(cos m cos k), with m=x/2. This does
not give the dispersion of every aligned root-link family member.

| Claim | Checked result | Scope or open input |
| --- | --- | --- |
| Dispersion and velocity | `SectorBudget.certified_dispersion`, `energy_hasDerivAt`, `velocity_identity` | Reuses `TwoStreamDispersion.M_eigenvalue_plus`. For sin E ≠ 0, v = cos m sin k / sin E and 1−v² = sin²m/sin²E. |
| Lattice time dilation | `lattice_time_dilation`, `rate_at_rest`, `dilation_absolute` | For 0<m<π, the defined internal rate sin m/sin E equals √(1−v²), and is one at k=0. Without a sign branch, the square root is the absolute rate. This does not select an operational tick flux. |
| Momentum trend | `rate_antitone_abs`, `principal_zone_counterexample` | For 0<m<π/2 the rate strictly decreases with \|k\| up to π/2 (`rate_strict_abs`); at m=π/2 it is flat (`maximal_rest_flat`). Global decrease across the principal zone is false: at m=π/6 the rate is 1/2 at k=π/2 and one at k=π. |
| Phase capacity | `phase_budget`, `energy_budget` | `AlignedRestPhase.line_phase_bound` gives π per tick on one line. This is a one-line principal-phase limit, not a dissipation law. Two additive lines can exceed it (`two_lines_exceed_one_line`). |
| Supplied phase bill | `sector_cKf`, `sector_tradeoff`, `sector_response_budget`, `refresh_bill` | E=cKf must be supplied. K turns per refresh at frequency 1/43 fit π per tick iff cK≤πΔ. Neither the toll nor equality of turn cost and phase is derived. |
| Streaming counterexample | `streaming_not_turn_bill` | At m=0, k=π/2, the centered phase is π/2 while the turn-only bill with K=0 is zero. A move-or-turn account must include moves in K. |
| No disturbance | `no_disturbance_idle`, `idle_does_not_select_work`, `idle_nonzero_rest_parameter`, `no_disturbance_turn_minimum` | Generic cKf admits idle rate zero for every K. Only the supplied classical turn account, with positive opportunity counts, selects p=0 and hence zero centered rest phase, using `GeneratorSelection.most_persistent_iff_zero`. |

The disturbance a sector must answer is an open input. Once it is known,
`OperationalClock.minimum_response` gives a necessary response rate in its
stated queue/deadline model. The primitive response work, phase billing,
occupied state and tick calibration must also be derived. No required
aligned-substrate disturbance is chosen here.

## Phase units, capacity and line counts

One event is defined as one radian of rest phase per refresh (Δ ticks).
The name m_e denotes that unit. This does not turn a classical reversal
into one radian; the wall model's π conversion remains a separate result.

| Result | Lean entry point | Input or limit |
| --- | --- | --- |
| Maximum line phase in event units | `LineCount.line_maximum_in_events` | The maximum principal phase is πΔ = capacityTerm baseline events. The unit-modulus value -1 attains the bound at each tick. This does not select a physical line state. |
| Independent lines needed | `LineCount.additive_line_count`, `sector_needs_lines`, `stationary_sector_needs_lines` | If n independent lines have real phases that sum to sector phase m, then n ≥ ⌈m/(πΔ)⌉. The equality `hadd` states additivity explicitly. It is not the principal argument of a product and is not derived from geometry. |

### Inventory from the existing aligned placement

An update root is an increment. The aligned spacetime increments have zero
glue key, so the same update alphabet acts within every generation key.
Roots whose own address has a nonzero key are a different inventory.
A geometric line below is the antipodal pair {r,-r}. No theorem identifies
such a pair, or a catalogue channel, with an independent phase-carrying line.

| Inventory | Count | Generation scope and Lean source |
| --- | --- | --- |
| Aligned oriented update roots | 6 forward, 6 backward, 12 silent; 24 total | Same at every key: `LineCount.root_counts_at_key`; full clock-root orbits: `AlignedRootWalk.same_orbit_iff`, `root_kind_counts`. These are root kinds, not three generation populations. |
| Aligned geometric update lines | 12: six clock-axis and six silent | Same update alphabet at every key: `LineCount.d4_root_lines`, `update_preserves_key`. These are geometric pairs, not admitted phase factors. |
| Spacetime D4 sector | 24 roots, 12 geometric lines | A zero-key sector: `ClockAlignment.spacetimeRoots_length`, `LineCount.d4_root_lines`. |
| Internal D4 sector | 24 roots, 12 geometric lines | Also zero-key: `ClockAlignment.internalRoots_length`, `LineCount.d4_root_lines`. |
| Raw roots at key zero | 48 roots, 24 geometric lines | The two D4 sectors together, not a fourth generation: `LineCount.roots_per_key`, `geometric_lines_per_key`. |
| Raw roots at each nonzero key | 64 roots, 32 geometric lines | Equal at (0,1), (1,0) and (1,1): `LineCount.roots_per_key`, `geometric_lines_per_key`. |
| Raw clock-reading subsets (+1 / -1 / 0) | (0,1): 7/7/2; (1,0): 4/4/8; (1,1): 4/4/0 | Subsets of the 64 roots; other readings remain. `ClockAlignment.vectorRoots_counts`, `conjugateSpinorRoots_counts`, `spinorRoots_counts`. No subset is selected as the physical line inventory. |
| Supplied EP chiral channels | 16 per generation; class counts 6/3/3/2/1/1 | Same declared carrier type at each key: EP `Catalogue.channels_per_generation`, `class_counts`. This count uses the representation-content premise. |
| Generation orbits | Raw full group: {0}, {1,2}; placed class-respecting group: {0}, {1}, {2} | EP `FullGenerationOrbits.raw_orbit_table`, `sameOrbit_iff`; `GenerationOrbits.sameGenerationOrbit_iff`, `group_fixes_channels`. These orbit statements do not select an event or line-count functional. |

The geometric counts are fixed by the existing aligned placement. The
sixteen-channel count is fixed within the supplied representation. The
number of occupied, independent phase-carrying lines per generation is
still free: no admission map or additivity theorem connects it to either
inventory. The ceiling result is a conditional lower bound, not a choice
of that number. Physical phase m and the admitted execution remain inputs.

## Reversal at rest

`RestReversal.IsRestState` is a nonzero eigenvector of the homogeneous
zero-momentum symbol. Reversal is the existing linear Pin action.
The beta modules, gamma chirality and outer wall summands are distinct.

| Test | Lean entry point | Result and scope |
| --- | --- | --- |
| Reversal eigenstate in one beta module | `RestReversal.rest_reversal_both_beta`, `no_single_beta` | Excluded. The existing Pin anticommutator forces both beta projections to be nonzero. This is the upstream beta-exchange fact used by EP `CatalogueSpin.reversal_exchanges`. |
| Reversal eigenstate in one outer wall | `outer_wall_counterexample` | Allowed, even at rest. The doubled reversalMatrix acts within each outer wall. |
| Intrinsic rest angle | `wall_phase`, `wall_relative_phase`, `invariant_rate_total` | For wallFamily and identity coin, the angle rate is 6a0+6a1+12a2. Scalar-rate reversal invariance gives a0=a1 and rate 12(a0+a2). Link ReversalCompatible alone does not impose this scalar condition (`link_reversal_does_not_fix_rates`). General families retain the matrix product in `SpinRootFamily.rest_matrix`. |
| Zero phase forces zero rates | `cancellation_counterexample`, `positive_wrapping_counterexample` | False, with both beta and outer-wall components and vacuum eigenvalue one. Signed rates can cancel. Strictly positive rates can give a full 2π wrap. |
| Nonzero phase needs root rates | `nonzero_phase_needs_total`, `nonzero_phase_needs_some_rate`, `on_site_phase_counterexample` | True for the explicit wall-family angle with identity coin and reference one. Not universal when the on-site path may supply wall mixing; the counterexample includes a vacuum eigenvector of that same walk. |
| Nonzero momentum proves motion at zero rates | `nonzero_momentum_single_beta_stationary`, `nonzero_momentum_chiral_stationary`, `zero_rates_no_transport` | False. Single-beta and single-chiral eigenvectors exist at a nontrivial lattice character, but all-zero root rates leave only the on-site coin. The identity-coin walk is stationary at every momentum. A separate kinetic/crossing split is not supplied by these facts. |

These tests do not select a physical vacuum, occupied mode, kinetic law or
mass. The static-wall phase results below are a separate confinement model.

## Node registration, records and decay

These APIs describe node processing with their explicit inputs. They do
not supply a competing particle mass or a selected amplitude generator.
Detailed contracts are in the Lean docstrings.

| Module family | What it certifies | Supplied input or open link |
| --- | --- | --- |
| `RingReceiver`, `LocalController` | Reversible streams and guarded operations. | Readout/current and retained-record interpretation. |
| `Interface`, `Components`, `Values` | Conditional exports, packet banks and accounting. | Physical register ownership and complete execution. |
| `HandoffAdmittance`, `TwoSiteHandoff`, `OpenHandoff`, `OpenReferenceFlow` | Prepared handoff and reference transfer identities. | Source preparation and occupied renewal. |
| `RootClockCalibration`, `ClockedRootTrials` | Pulse, branch and trial calibration. | Supplied pulses and trials, not particle clock selection. |
| `BoundaryErasure`, `RecordSupply`, `OddReferenceSource` | Disposal, incoming reference supply and stationary seeds. | Gross renewal; closed-ring zero erasure is not restoration. |
| `JointSuccessorConstraints` | One-way projection and resource-account limits. | A native occupied successor and its local charge/readout contract. |
| `RootCollisionRoutes` | Two reversible fixed-payload port routings; payload and charge conservation. | Not a complete physical interaction classification or selected vertex. |
| `RefreshSchedule` | Shared-job accounting. | Supplied node work. |
| `WallCrossing` | Line-bundle chirality crossing. | Physical state and current identification. |

## Static-wall quantum phase

`WallRestPhase` uses the existing direction flip with no extra reflection
phase and the existing ring moves. False is the forward port; true is backward.
The spectrum includes a zero-phase uniform mode. The lowest nonzero phase
is a spectral gap, not selection of a physical occupied mode.

| Result | Lean entry point | Scope |
| --- | --- | --- |
| One static wall | `walk_unitary`, `reflecting_coin_matrix`, `one_conjugacy`, `one_spectrum`, `one_gap_is_smallest` | A permutation basis gives the exact 86-cycle spectrum exp(2πik/86). Lowest nonzero magnitude π/43 per tick, π per Δ ticks (`one_principal_rest_phase`). |
| Turn-to-phase comparison | `one_turn_to_phase`, `phase_is_not_turn_count`, `zero_mode_disagreement` | Classical average one corresponds to π radians for the fundamental nonzero mode. The zero mode remains, so the classical workload does not force a positive phase for every eigenstate. |
| Kac bridge boundary | `wall_kac_hypothesis_fails`, `averaged_kac_bounds`, `averaged_kac_disagrees` | The local wall rate one fails p < 1/2. The averaged p = 1/43 meets the numeric hypotheses, but its homogeneous bridge phase is in [1,43/41], strictly below π. It is a different generator. |
| Capacity comparison | `capacity_comparison` | The upstream capacityTerm, equal to EP's later lineBudget, is πΔ = 43π. It is 43 times the fundamental period phase, a maximum budget rather than that mode's value. |
| Two static walls | `arc_conjugacy`, `arc_spectrum`, `arc_gap_is_smallest`, `two_wall_conjugacy`, `two_wall_spectrum` | The width-w arc has spacing 2π/(2w). The full operator has both the 2w and 2(43-w) cycles. |
| Phase workload and width | `arc_turn_to_phase`, `phase_workload_width`, `fundamental_phase_width` | In the chosen arc, raw period phase × width ≥ πΔ, with equality for the fundamental mode. The weaker ≥ Δ also follows. No rescaling is inserted into the operator. |

The walls are retained inputs. Their maintenance, the physical width,
reflection dynamics and mode admission still need a pillar-based execution.
See `NoGo.mirror43_not_robust` and the [open tasks](TODO.md).

## Retained classical limits and counterexamples

`ClassicalLimit` and `NoGo` contain the retained results of the classical
receiver particle trials. The trials are retired. Their parameters are
mathematical comparison inputs, not physical clock or vacuum premises.
No classical census is identified with a conserved-sector spectrum.

| Result | New home | Scope |
| --- | --- | --- |
| Kind-1 moving, zero-turn packet | `ClassicalLimit.passive_reversals`, `recurrent_passive` | Finite-ring recurrence, not electromagnetic identity. |
| Even full-cycle turn count | `ClassicalLimit.closed_cycle_even` | A direction must return; average one can still occur over 86 ticks. |
| Per-packet one-dimensional bound | `ClassicalLimit.reversals_le_ticks`, `native_average_bound` | At most one turn per tick and 43 per 43-tick average. |
| Cutoff-free classical workload | `RestWorkload.time_le_width_turns`, `width_average`; timed versions | Every positive returning orbit in a lifted window of width w has T ≤ w R and average ≥ Δ/w: workload × width ≥ Δ. No width cutoff or marker premise enters this bound. |
| Static-marker sharpness | `two_markers_sharp`, `one_static_marker`, `static_average_eq_one_iff` | Kind 0: two reflectors w steps apart attain width w, T = 2w, R = 2 and average Δ/w, uniformly for 1 ≤ w ≤ 42. One reflector gives width Δ, T = 2Δ and average one without a timed phase. For every positive return, average one iff the marker word is a singleton. |
| Rule-dependent marker limits | `marked_site_table`, `static_marker_table`, `kind_two_not_width_delta`, `clear_saturated_bounded` | Only kind 0 keeps static markers. Kinds 1/3 pass a marked site; kinds 2/4 reflect but erase it. Kind 2 can exceed width Δ. Kind 4 can be bounded with no markers and has average 43, so the static equality and zero-marker laws do not extend to all kinds. |
| Clear static word | `zero_markers_turns`, `zero_markers_displacement`, `zero_markers_not_bounded` | Kind 0 with zero markers winds with zero turns and has no finite lifted window. The empirical single-sector `turnCost` placement remains an accounting choice (`empirical_turnCost`). |
| Conditional 86-tick at-rest pattern | `ClassicalLimit.SingleGate.unit_cycle`, `localization_bound`, `marker_phase_robust`; `RestWorkload.singleGate_attains`, `singleGate_min_width` | Shared phase supplied; two turns and average one, all markers and phase starts. Its exact width is Δ. The static one-marker example reaches the same average without a supplied phase. |
| Static mirror is not robust | `NoGo.mirror43_not_robust` | Marker removal changes the average. Keeping the marker alive and pricing its maintenance by the pillars remain open. |
| Phase-blind readers fail | `NoGo.Reader.no_packet_reader`, `no_receiver_field_reader`, `no_position_reader` | Independent phase cannot be read from phase-erased product states. |
| Full root group need not descend to phase | `ClassicalLimit.PhaseReading.swap_has_no_phase_action`, `full_root_invariance_constant` | A scalar phase reading uses more data than the clock root. |
| No fixed covariant serial frame | `NoGo.SerialFrame.no_fixed_equivariant_frame` | A phase-fixing symmetry moves the covered sector directions. |
| Sector directions are not native root events | `NoGo.CarrierDirections.ambient_not_integral`, `eight_root_completions` | Norm-one projections have multiple root completions. |
| Collision occupations do not identify named turns | `NoGo.Collision.no_native_collision_turn_readout` | Two labelled routings have the same Boolean output and different turn counts. |
| Collision-only passing streams do not bind | `NoGo.Collision.no_confined_collision_only` | Infinite-cover localization fails for this Boolean occupation law. |
| Radius-two densities cannot match all tested turn averages | `NoGo.Density.no_joint_turn_normalization`, `no_joint_at_rest_normalization` | Equal neighbourhood multisets, unequal averages; not a general no-energy theorem. |
| Both affine clock trials fail at rest | `NoGo.AffineClock.no_at_rest_return` | Applies to t+site and t-site, not all geometry. |
| Certified rest vectors are stationary | `NoGo.StationaryReference.rest_evolution_fixed`, `split_rest_fixed` | Exact evolution fixes the stated modes; no ticking clock follows. |

See [SCOPE](../../SCOPE.md#named-premises) for the remaining physical inputs.
