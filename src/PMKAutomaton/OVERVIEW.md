# PMKAutomaton — checked results

## How the node and amplitude layers work now

KA defines the aligned E8 root walk and the node machine.
The clock symmetry fixes the root classes. The spin lift acts on the
amplitudes. The covariant root-link family gives the allowed coefficients.
The ordered walk is unitary for supplied projector-supported links, rates and coin.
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
| Native Clifford coefficients | `TypedModes.onSites`, `split_coefficient_not_scalar` | Existing odd-carrier admission; spacetime assignment is open. |
| Bare scalar mean fails unitarity | `scalar_average_parity_zero`, `scalar_average_not_unitary` | A matrix lift or generator is not excluded. |
| Root-stencil generation conservation | `stencil_preserves_generation` | Holds for any matrix weights; does not select them. |
| Payload conservation criterion | `stencil_payload_commutes`; PMAction `WallExchange.payload_symmetry_iff` | Physical charge needs both directed-link commutators. |
| Spacetime spin lift | `AlignedSpinLift.generator_implements`, `reversal_implements`, `projective_mul` | A projective pullback of the existing Gplus/Gpm spacetime action; the classical carrier permutation is separate. |
| All covariant seed families | `SpinRootFamily.full_family`, `seed_parameters_injective`, `full_clock_covariance` | Three stabilizer-compatible projector-supported seeds; the full line stabilizer adds explicit reversal equations and equates forward/backward rates. |
| Exact symbol and rest product | `SpinRootFamily.symbol_unitary`, `rest_matrix`, `wall_rest`, `rest_phase_bound` | No physical seed, scalar rest angle, vacuum or factor order is selected. |
| Actual unitary root walk | `AlignedRootWalk.order_complete`, `walk_unitary`, `walk_preserves_generation` | Supplied projector-supported links, rates, coin and fixed order. |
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
| Dispersion and velocity | `PMAction.SectorBudget.certified_dispersion`, `PMAction.SectorBudget.energy_hasDerivAt`, `PMAction.SectorBudget.velocity_identity` | Reuses `TwoStreamDispersion.M_eigenvalue_plus`. For sin E ≠ 0, v = cos m sin k / sin E and 1−v² = sin²m/sin²E. |
| Lattice time dilation | `PMAction.SectorBudget.lattice_time_dilation`, `PMAction.SectorBudget.rate_at_rest`, `PMAction.SectorBudget.dilation_absolute` | For 0<m<π, the defined internal rate sin m/sin E equals √(1−v²), and is one at k=0. Without a sign branch, the square root is the absolute rate. This does not select an operational tick flux. |
| Momentum trend | `PMAction.SectorBudget.rate_antitone_abs`, `PMAction.SectorBudget.principal_zone_counterexample` | For 0<m<π/2 the rate strictly decreases with \|k\| up to π/2 (`PMAction.SectorBudget.rate_strict_abs`); at m=π/2 it is flat (`PMAction.SectorBudget.maximal_rest_flat`). Global decrease across the principal zone is false: at m=π/6 the rate is 1/2 at k=π/2 and one at k=π. |
| Phase capacity | `Real.arccos_le_pi` | `AlignedRestPhase.line_phase_bound` gives π per tick on one line. This is a one-line principal-phase limit, not a dissipation law. Two additive lines can exceed it (`PMAction.SectorBudget.two_lines_exceed_one_line`). |
| Supplied phase bill | `PMAction.SectorBudget.sector_cKf`, `PMAction.SectorBudget.sector_tradeoff`, `PMAction.SectorBudget.sector_response_budget`, `PMKAutomaton.SectorBudget.refresh_bill` | E=cKf must be supplied. K turns per refresh at frequency 1/43 fit π per tick iff cK≤πΔ. Neither the toll nor equality of turn cost and phase is derived. |
| Streaming counterexample | `PMAction.SectorBudget.streaming_not_turn_bill` | At m=0, k=π/2, the centered phase is π/2 while the turn-only bill with K=0 is zero. A move-or-turn account must include moves in K. |
| No disturbance | `PersistenceMechanics.OperationalClock.no_disturbance`, `PMAction.SectorBudget.idle_does_not_select_work`, `PMAction.SectorBudget.idle_nonzero_rest_parameter`, `PMAction.SectorBudget.no_disturbance_turn_minimum` | Generic cKf admits idle rate zero for every K. Only the supplied classical turn account, with positive opportunity counts, selects p=0 and hence zero centered rest phase, using `GeneratorSelection.most_persistent_iff_zero`. |

The disturbance a sector must answer is an open input. Once it is known,
`OperationalClock.minimum_response` gives a necessary response rate in its
stated queue/deadline model. The primitive response work, phase billing,
occupied state and tick calibration must also be derived. No required
aligned-substrate disturbance is chosen here.

## Sector disturbance inventory

`SectorDisturbance` audits candidate backgrounds. None of the entries below
provides the whole contract: a mandatory event at every site on every
refresh, its action on the occupied state at an aligned key, and the
response deadline. A constructed action, a zero mode or a calibrated scalar
value does not supply that contract. The theorem names below use the actual
namespace; many files under Machine belong to `PMAction`.

| Candidate | Existing Lean object and result | Derived result versus supplied premise | Action on aligned sector states / recurrence |
| --- | --- | --- | --- |
| Native finite reference field | `PMAction.NativeCarrierState.tick`; `NativeReferenceBackground.stationary_iff`, `referenceField_fixed`, `background_zero_mode` | Fixed common contents follow for the specified connected neighbour update. The common value, nonzero occupancy, accessible family, update and excess-price rule are inputs. | The native update and linear lift are defined. A fixed reference has zero flag; a one-carrier state moves. No action transported to aligned generation keys, or compulsory global recurrence, is defined. |
| Native reference exchange/parity | `ReferenceWalkParity.swapS`, `walk_parity`, `background_fixed` | The exchange fixes equal streams; parity also reverses the neighbour map. | A defined coordinate transformation, not a selected background event train. No aligned-key action or event cadence. |
| Carrier reference clock cycle | `CarrierReferenceCycle.tick`, `reference_preserved`, `tick_gate_form`, `clock_closes` | Every supplied mask gives a closed cycle. Carrier gates occur at mask boundaries. The phase register, mask, gate implementation and clock price are model inputs. | The cycle acts on carrier × clock phase. It preserves its encoded reference. The mask is not selected and no aligned-key attachment is given. |
| Uniform source candidates | `ReferenceSourceBoundary.uniformMixture`, `mixture_invariant`, `phase_fixes_uniform`, `no_closed_mixed_source` | Closed unitary control preserves the uniform mixture; reconstructed phases preserve the coherent uniform vector. Neither prepares the specified reference under those contracts. | Actual carrier actions are defined. No theorem selects either source as the physical background or maps it to an occupied aligned sector. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |
| Class-definite reference and exchange | `ReferenceClassHop.act`, `reference`, `stationary_iff`; `PersistenceSelections.robust_iff` | On the supplied reference wall, stationarity excludes exchanges out of the reference support; robustness is conditional on independent class phases. The exchange blocks and required phase threats are inputs. | An action on class × spinor modes exists. It is not a specified event sequence on aligned sector fields. Native class labels, omitted-class generations and aligned keys need their existing distinct conventions; no new transport is introduced here. |
| Clock plane | `PMSubstrate.ClockPlane.cu`, `cv`, `e8_clock_plane`, `clock_glue`; `ClockRing.clockReading` | The plane and discriminant reading are derived for the displayed vectors. `GenerationClock.plane_key_table`: cu has key (0,1), cv has key zero, and both read zero. | Vectors and a readout are not background kicks. Neither vector is prescribed as a translation applied once per refresh. |
| Clock sites and receiver | `ClockSites.site`, `site_add_forward`, `site_add_backward`; `RingReceiver.tick`, `LocalController.applyGuard` | A root tick advances the clock site; ring size is Δ. Identifying a receiver tick with a root event is a model premise. | Receiver actions exist on requests, probes and ports, with supplied guard and contents. Their physical attachment to an aligned occupied sector is not specified. The clock readout alone has no state action. |
| Homogeneous aligned walk | `AlignedRootWalk.order`, `walk_preserves_generation`; `SpinRootFamily.symbol_unitary`, `wall_zero_rates` | Unitarity and key-projector commutation follow for projector-supported links and homogeneous on-site coin. Links, rates, coin, factor order and physical state remain inputs. | Every root shift preserves the key. States within a key can still change (`key_conservation_not_state_invariance`). This is dynamics, not a derived external threat process. |
| Maintained static markers | `RestWorkload.one_static_marker`, `two_markers_sharp`; `NoGo.mirror43_not_robust` | The supplied marker words give sharp returning trajectories. Removing a marker can destroy return. | Marker presence, maintenance and quantum execution are not selected. No universal marker distribution or per-generation threat count. |
| Reserved reference / axis | `PMConstants.SharedReference.ReferenceLayout`, `reserved_single`, `shared`; `ReferenceEconomy.economy_selects_lepton`; `ReferenceAxis.axis_stabilizer`; `ReferenceStabilizer.electroweak_stabilizer` | A mandatory in-band reservation and maximal payload give one shared cell; colour preservation constrains its type. Generator stabilizers are proved. Physical preparation and actual exposure to the broken generators are not supplied by these results. | The generator action on the carrier/payload reference is defined. A broken symmetry is not an automatically occurring event. No per-refresh aligned-key action or call count. |
| Reference drift and repair work | `ReferenceDirections.displacement`, `displacement_dim`; `ReferenceAxis.skipped_maintenance_fails`; `RepairBudget.ExactRepair`, `repair_gain`; `SectorObligations.colour_needs_twelve_reads` | Repair directions and conditional resource bounds are derived. Positive unrepaired drift, independent tasks, exact repair, prepared records and budget-as-gain identification are premises. Three drift directions are not three arrivals per refresh. | `ReferenceMaintenance.event`, `RootMaintenance.siteEvent` implement supplied required jobs. `CoherentBudget.coherent_repair`, `GaugeWalkBudget.gauge_repair` give prepared-record witnesses. No source schedule for the drift or aligned-key threat is derived. |
| Record renewal | `RecordSupply.lattice_forever`; `SectorObligations.refresh_exact`, `refresh_exact_homogeneous` | Exact visits follow from supplied ready record fields and routing. Readiness and renewal are not supplied for free. | An existing routed action, but no occupied all-site source or per-key arrival count is selected. |
| VEV repair/readout | `PMConstants.VevEvent.flag_zero_iff`, `time_never_fires`, `conditioned_on_event`; `VevReadout.normalized_share`; `NoiseShare.share_spatial` | A fixed maintained reference gives zero time flag. Event-conditioned spatial shares use exactness, symmetry, normalization and nonzero readout hypotheses. | These are comparison and repair statements, not an action of a scalar VEV value on an aligned key or a count of occurrences. |
| VEV value / normalization | `PMConstants.VevClosure.factorStatus`, `vev_closure`; `VevPremises.handoff_is_footprint_repair`; `ScalarNormalization.canonicalVev`; `ScalarVevLink.canonicalVev_vsubOfVev` | Arithmetic factor identities are proved. Geometry, boundary, margin and handoff calibrations remain conditional; `factorStatus` records the anchor as an input. Scalar normalization also requires its stated calibration. | Values and conditional ledger factors define no universal event operator or recurrence on sector states. |
| Other background-valued ledgers | `PMConstants.Bulk.vacuumDensity`; `UnitTransferWitness.witness_of_certificate`; `SubstrateCharge.theta_zero_substrate` | A scalar density formula and conditional history/inertia certificates. The history, certificate and vacuum-selection contracts remain inputs. | No compulsory real-time event train on the aligned generation sectors. These cannot be used as a derived λ. |

### What can actually be counted

All counts below have their object and state contract attached. The zero
key-transfer counts are not counts of state-changing disturbances.

| Quantity per key, in order (0,1), (1,0), (1,1) | Result | Lean entry point / limit |
| --- | --- | --- |
| Key transfers in the aligned root word | 0, 0, 0 | `SectorDisturbance.root_key_changes_zero`; counts the given word, without selecting rates. |
| Key transfers over Δ repetitions | 0, 0, 0 | `root_refresh_table`; holds for every repetition count (`repeated_root_key_changes_zero`). |
| Key transfers in any supplied full-reading-fixing word | 0, 0, 0 | `reading_key_changes_zero`; the word is an argument, not a prescribed background schedule. |
| Key transfers in a supplied cu-only symmetry word | 0, n, n | `cu_key_change_table`; n depends on that supplied word. No n is selected. |
| Physical state-changing background events per refresh, λ | **Undefined, undefined, undefined** | The occupied state, background/sector interaction and mandatory schedule are not jointly supplied. Do not replace these gaps with zeros. |

`native_state_dependence` proves zero changes on a uniform native field and
positive changes on a one-carrier field under the same protocol.
`maintained_reference_flag_zero` gives zero comparison flag on the fixed
reference. `stationary_reference_no_extra_source` proves that its addition
adds no source term to linear discrepancy evolution. `odd_loader_changes`
proves a change whenever that loader is actually called; it supplies no
call rate. These results use native state spaces, not a newly assigned key.

The actual root translation counterexample is stronger: at **every aligned
key** a point-supported field keeps its key support and changes its state
(`key_conservation_not_state_invariance`). The same step advances the clock
site (`forward_step_key_and_site`). Thus commutation with a key projector
cannot be read as leaving every state unchanged.

The zero transfer counts do not separate keys. The silent histogram counts
2,8,0 do; agreement with the zero transfer diagnostic occurs only at the
third key (`silent_count_agreement`, `zero_counts_do_not_separate`). The
full reading histograms remain (7,7,2), (4,4,8), (4,4,0). The reading-tagged
transfer subtotals are all zero (`root_transfer_histogram_zero`), and differ
from each of those triples (`transfer_histogram_disagrees`). Update increments
and nonzero-key root addresses are different inventories. Neither supplies
a disturbance calendar. No weight is fitted to them.

To use `OperationalClock.necessary_response`, supply a mandatory background
interaction on the occupied aligned-sector field, its retained discrepancy
or comparison contract, and its visits and deadline. The reference/current
attachment and occupied source/renewal execution are possible places to
carry this missing object. A chosen VEV value, reference ray or clock
observable supplies none of those time counts by itself.

## Wall crossing and the scalar link

`LinkCrossing` stops at the first identification test. The two constructions
share their outer wall coordinates. Their hop operators and chiral sectors
are not interchangeable. The papers' names do not supply the missing vertex.

| Test | Checked result | What the map does |
| --- | --- | --- |
| Common wall space | PMAction `ConcreteFermion.hamiltonian` | KA uses `ConcreteFermion.Sites = Fin 4 ⊕ Fin 4`, exactly the domain of the concrete `DomainWallSpectrum.H`. This is not a second incompatible wall-index type. Nor does that type equality identify spin modes with the aligned geometric D4 factors. |
| KA wall transfer | `wall_link_action`, `wall_link_preserves_chirality`, `opposite_chiral_component_zero` | `wallLink` transfers Pplus from the second wall to the first and Pminus in reverse. It preserves gamma chirality. |
| Actual domain-wall hop | `no_scalar_repairs_directed_hop` | The existing directed hop is −β(1+γ)/2. No scalar multiple of `wallLink` equals this hop on the same walls. This tests the existing operator, not every possible future scalar vertex. |
| Exact operator map | `domainwall_hop_map` | The exact relation is H(0,0) = -beta8 * wallLink. The beta operator is required; scalar rescaling does not replace it. |
| Chirality versus outer wall | PMAction `WallChiralCurrent.kernel_projector`, `WallRest.outer_wall_not_chiral_sector`; KA `LinkCrossing.wall_link_kills_zero_kernel` | The current projector selects the second outer wall only on the actual domain-wall zero kernel. Off that kernel it can retain a first-wall state. The canonical graded coefficient annihilates that kernel. This is not a no-go for a future mass-generating vertex. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |
| Scalar charge contract | PMConstants `SectorLinks.links_iff_yukawa`, `standard_links`, `LinkMass.link_charge_one` | The four endpoint charge differences are (1,−1,−1,1). They are charges, not matrix elements or generation-dependent coupling amplitudes. `LinkMass.theta` acts on a scalar weak doublet; it is not a supplied scalar-dependent fermion vertex on Sites. |

The unqualified step-1 identification therefore does not hold: common wall
indices are proved, but the literal hop equality is refuted and the physical
scalar vertex is not defined by the charge table. The per-key coupling tests,
VEV-phase formula, Margin comparison and response-rate instance stop here.
No coupling, dressing or arrival rate is inserted. `wall_rest_eigenphase`
still depends on the supplied root rates and coin, not on a derived VEV bill.
`WeakConfinement.weakReach_iff` gives clock-row reach under its task model;
it adds no missing occupied scalar interaction or per-key event schedule.
The conditional VEV noise readout likewise does not provide such a vertex.

A continuation must supply the scalar-dependent fermion operator, its
payload charge covariance and the physical mode/sector intertwiner. It
must then relate its coefficient to the admitted rest generator and its
clock units before comparing a key's coupling or applying necessary response.

## Chirality-graded walls

`AlignedSpinLift.gradedDoubled` is the canonical spin-cover representation.
Its generic block matrices and the mass physics live in PMAction.WallRest.
KA proves the action of the actual E8 cover and clock geometry.

| Result | Canonical entry point | Scope |
| --- | --- | --- |
| E8 grade and representation | KA `AlignedSpinLift.generator_chirality`, `chiralityGrade_mul`, `gradeHom`, `gradedDoubled` | Odd spin grade exchanges the walls. Scalar projective phases preserve grade. |
| Generic block covariance and locking | PMAction `WallRest.hamiltonian_covariant`, `locking`, `zero_modes_locked` | Shared domain-wall algebra, with no E8 group selected. |
| Actual cover and clock covariance | KA `GradedWalls.cover_hamiltonian_covariant`, `geometric_covariance`, `rest_covariant`, `graded_preserves_locking` | Instantiates the shared algebra with PositiveCover and the existing clock Clifford map. |
| Root seed family | KA `SpinRootFamily.full_family`, `seed_parameters_injective`, `wallFamily_reversal` | Three graded-stabilizer-compatible projector-supported seeds. Rates and coin stay free. |
| Directed hop | PMAction `WallRest.domainLink_nilpotent`, `directed_support`, `directed_projector`, `directed_rank` | Rank-four support. Local projector admission does not settle root covariance. |
| Exact light spectrum | PMAction `WallRest.light_eigenvalue`, `light_square_formula`, `PMAction.DetuningGap.light_gap_zero`, `PMAction.ConcreteFermion.zero_kernel_finrank` | Unit link: m = √(δ²+1/4)−1/2; four zero modes at δ=0. |
| Detuning law and Schur block | PMAction `WallRest.light_quadratic_bounds`, `light_quartic_error`, `PMAction.WallSeesaw.effective_light_block` | Quadratic unit-link law with controlled error. The Schur mass is a leading value. |

## Wall bridge

The canonical graded action and projector admission are separate tests.
The directed domain-wall link passes the local algebra test. It fails the
existing root-seed stabilizer test. Its conditional Hamiltonian identity
does not remove that obstruction.

| Test | Lean entry point | Result and scope |
| --- | --- | --- |
| Projector-supported links | PMAction `RootLinkSymbol.square`, `factor`, `factor_normalized`, `symbol_unitary` | Pi = c*cᴴ+cᴴ*c is a projector. The symbol squares to Pi. The rotation fixes 1-Pi and is unitary. Pi=1 recovers full normalization. |
| Directed wall link | `PMAction.WallRest.directed_support`, `directed_projector`, `directed_rank` | A = [[0,-beta*Pplus],[0,0]] has Pi = diag(Pminus,Pplus), rank four. |
| Graded transport | `WallBridge.directed_conjugation`, `odd_seed_stabilizer`, `directed_not_root_member` | Odd elements send A to A-adjoint. Generator 6 fixes all three orbit seeds, so A cannot occur at any root of the current covariant Family. |
| Conditional generator | `PMAction.WallRest.directed_generator`, `directed_light_eigenvalue`, `directed_seesaw_bounds` | With supplied generator delta*beta8 and R nonzero: G = R*H(0,beta,gamma,delta/R). For R positive, m = R*lightGap(delta/R) lies between delta²/[R*(1+(delta/R)²)] and delta²/R. This is a Hamiltonian statement, not finite-tick coin equality or KA mode admission. |
| General family | `SpinRootFamily.rest_matrix` | Ordered completed rotations around an arbitrary on-site coin. Three orbit seeds and rates remain inputs. |
| Retained normalized-member test | `WallBridge.weighted_generator_not_h2`, `idle_rest_not_h2` | The fully normalized full-swap member still does not force H2, even with a scalar identity offset. |
| Generation and workload | No derived Y or event-rate identity | The seed obstruction blocks the proposed KA instance. No generation entries, beta-attempt/classical-turn equality, kappa_O or finite Y parameter count is inferred. |

## Coin carries the wall

The gamma-preserving placement stops at its kinetic-link test. Identical wall
blocks and gamma preservation are separate conditions. With both conditions,
the existing seed stabilizers force every nilpotent coefficient to zero.
The zero family exists, but it does not describe a moving packet.

| Step | Lean entry point or status | Result and limit |
| --- | --- | --- |
| 1: within-wall family | `CoinWall.WithinWalls`, `within_walls_only_zero`, `no_nonzero_within_walls` | With F.link(r) = diag(L(r),L(r)) and L(r) commuting with gamma, all links vanish. Generator 6 and generator 0 (forward/backward seeds) or 1 (silent seed) force a normal commutant. Nilpotence forces zero. |
| 1: degenerate witness | `CoinWall.zeroFamily`, `zero_within_walls` | The literal equations admit zero projector support. This is not a nonzero kinetic solution. |
| 1: root rest sum | `CoinWall.root_symbol_sum_zero`, `symbol_is_onsite`, `walk_is_onsite` | The sum vanishes for every momentum and every rate, hence also when a0=a1 (`SpinRootFamily.reversal_rates`). Every root factor is identity and the full walk is I-space tensor the supplied coin. This is absence of spatial kinetics. |
| 2: on-site exponential | Construction stops at 1 | The existing PMAction exponential and light-gap results do not supply the missing moving root family. No new coin/walk spectrum identification is asserted. |
| 3: small momentum | Construction stops at 1 | No nonzero kinetic K or factor-order identification is derived. `DomainWallSpectrum.hamiltonian_square` and `energy_branches` remain conditional on their stated Hamiltonian inputs. |
| 4: cyclic generation link | Construction stops at 1 | No map from KA address keys to the class/wall flavour encoding is selected. No Y = cyc y instance follows. |
| 5: Economy zero mode | Not reached | The required moving kinetic and generation bridges are absent. No theorem here identifies an Economy-selected mode with the reference background or a charged-lepton catalogue entry. Its labels remain undetermined by this construction. |

Exclusion of the specific directed root hop in WallBridge does not prove
that on-site placement completes a physical model. The kinetic admission,
ordered update and the flavour/charge readout must be derived first.

## Wilson roots

**Wilson roots: KA's fermion is PMAction's domain-wall fermion on aligned roots**
is an exact additive-Hamiltonian identity. It is not a catalogue admission or a
claim about the logarithm of an arbitrary ordered unitary tick.

| Step | Lean entry point | Result and limit |
| --- | --- | --- |
| 1: all directions | `WilsonRoots.geometry`, `length_pos`, `direction_unit`, `root_data` | All 24 roots occur. The 6/6 axial orbits have spatial length 1; the 12 silent roots have length sqrt(2), in chart/2 units. No spatial projection is zero. |
| 1: Wilson coefficients | `along`, `along_formula`, `family`, `link_relations`, `link_covariant`, `coefficient_changes_chirality` | Import and transport PMAction's coefficient. The identical wall blocks are normalized and nilpotent, and covariant under gradedDoubled. They mix gamma chirality and evade the restricted CoinWall obstruction. |
| 2: rest | `rest_sum`, `rest_hamiltonian`, `rest_light_eigenvalue`, `massless_iff` | W = 6a0+6a1+12a2. With the on-site -m0 beta8 and unit domain-wall hop pair, delta = W-m0; the light gap is PMAction `DetuningGap.lightGap`. It vanishes exactly at m0=W. Rates and m0 are supplied. |
| 3: exact generator and axes | `root_hamiltonian_eq`, `energy_branches`, `axis_light_formula`, `axis_wilson_error`, `axis_massive_error`, `axis_defect_derivative`, `massive_speed_counterexample` | Reuse PMAction's Hamiltonian branches. At the Wilson point E_light^2 = v^2 t^2 + O(t^4), with v = 2(a0+a1)+4sqrt(2)a2 and an explicit error bound. Away from it, the quadratic coefficient is v^2-b*lightGap(delta)*delta/sqrt(delta^2+1/4), with b = 2(a0+a1)+8a2; it is not rate-only. The corrected massive expansion also has an explicit global fourth-order bound. No finite-tick factor-order identity is assumed. |
| Isotropy limit | `scalar_axis`, `vector_axis`; PMAction `D4Isotropy.fourth_moment` | All three cubic axes have the same coefficients. Root moment isotropy does not select rates or prove isotropy of all finite-update errors. |
| 4: corners | `corner_values`, `corner_gap`, `standard_twin_gap`, `silent_corner_counterexample`, `zero_rates_corner_counterexample` | For n pi components, delta = -4(a0+a1)n-8a2 n(3-n). If a0+a1>0 and a2>=0, every nonzero corner has gap at least lightGap(4(a0+a1))>0. Silent-only rates leave the all-pi corner ungapped. |
| 5: labels | `walk_preserves_keys`, `wilson_zero_not_reference`; PMAction `OtherWallFlipEvent.offset_zero_mode_iff` | Singularity of the separate cyclic light matrix does not supply its KA/EP mode map. The explicit Wilson zero mode is on the first wall with positive gamma chirality and is not the reference background. This is not an Economy-mode classification. The Economy mode's generation key and charge are undetermined by this bridge. Its reference-wall factorization has zero detuning on one wall, unlike the equal scalar detunings here; delta_O is not identified with W-m0. EP `GappedGluedCrossing` and `ChargedInsertion` give conditional label/control models, not that missing intertwiner. |

## Generation index

The three-element index sets have certified bijections. They are not the same
state label. The table follows the existing EP placement, not a mass order.

| EP index | KA glue key | Omitted native class index | Occupied native class indices | Placed native class labels |
| --- | --- | --- | --- | --- |
| 0 | (0,1) | 2 | {0,1} | {1,2} |
| 1 | (1,0) | 0 | {1,2} | {2,3} |
| 2 | (1,1) | 1 | {0,2} | {1,3} |

`GenerationIndex.index_table`, `index_bijections` and EP
`GenerationIndexBridge.table` join the existing tables. The internal-key map
of a native carrier class c is key(c+1) (`carrier_key_table`). Only the omitted
class has the packet key (`occupied_key_ne_packet`). Each actual carrier occurs
in two packet modes (`carrier_has_two_packets`); the index bijections do not
remove that distinction. The separate channel-placement root-key conversion
must not be substituted for this internal-class readout.

| Candidate | C1: three | C2: ordered roots | C3: wall hop changes it | C4: fixed reference label | Full Hamiltonian conserved? |
| --- | --- | --- | --- | --- | --- |
| KA key alone | Yes | Yes, including address transport | No | 1 in the supplied reference inventory | Yes |
| Carrier class alone | Yes | Yes in the class-sector support test; native operators are class diagonal | No | 0 | Yes |
| Wall/class incidence | Yes | Yes | Yes | 1 | No |
| Opposite balanced convention | Yes | Yes | Yes | 2 | No |

The support tests use supplied key/class sectors and ReferenceDetuning's actual
spin state. The reference internal key is a component-class readout, not a
proved occupied-packet generation. These tests admit no physical
carrier/spin/address intertwiner.
`root_survivors` and `no_unique_root_survivor` give two root-only survivors;
`balanced_choices` and `wall_exchange_symmetry` relate the conventions by wall
names. `kinetic_tick_preserves` checks the complete ordered root tick, while
`full_tick_preserves_iff_coin` states the exact boundary at the on-site coin.
`no_unique_tick_survivor` holds for every full tick matrix: the two incidence
readouts pass or fail together. `full_hamiltonian_preserves_iff` and `no_full_survivor` show that including the
wall hop in conservation leaves no candidate satisfying C3. The constraints
therefore select no unique physical index. Step 3 stops: no Economy zero mode
is relabelled as reference background or charged lepton. EP `retained_reference`
reuses the existing fixed-key-action theorem; `same_generation_different_charge`
shows that a generation coordinate alone cannot choose catalogue charge.

| Rate / isotropy test | Exact result | Lean entry point |
| --- | --- | --- |
| Nonzero-corner gaps | B, B+2a2, B+4a2 must all be nonzero, B=a0+a1. On B>=0,a2>=0 this is B>0. Negative axial rates refute the unrestricted positive-rate iff. | `corner_gap_exact`, `corner_gap_nonnegative`, `signed_rate_counterexample` |
| Reversal and unit speed | a0=a1; v=1 means 2B+4sqrt(2)a2=1. | `reversal_constraint`, `unit_speed_constraint` |
| Dirac cubic jet | sqrt(2)a2=B; with reversal a2=sqrt(2)a0. | `dirac3_formula`, `sine_jet`, `dirac_isotropic_iff`, `reversal_ratios` |
| Wilson quartic jet | 2a2=B; with reversal a2=a0. | `wilson4_formula`, `cosine_jet`, `wilson_isotropic_iff` |
| Both operator parts | Only B=a2=0; impossible at unit speed. | `simultaneous_isotropy`, `unit_speed_not_simultaneously_isotropic` |
| Leading light dispersion at the Wilson point | The mass term is order eight; quartic isotropy needs only the Dirac condition. The conditional unit-speed witness is (1/12,1/12,sqrt(2)/12), not a selected law. | `wilson_mass_ray_order_eight`, `kinetic4_isotropic_iff`, `wilson_point_light_isotropy`, `unit_dirac_witness` |
| Massive nonradial quartic jet | 8v(B-sqrt(2)a2)+G(delta)(2a2-B)=0, with G(delta)=2 lightGap(delta) delta/sqrt(delta²+1/4). Detuning remains free. | `light_jet_isotropy_iff` |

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
| Reversal eigenstate on outer walls | `reversal_both_outer`, `rest_reversal_both_outer` | Every nonzero reversal eigenvector has both outer components under the canonical graded reversal. This forces no nonzero rest phase. |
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
| Supplied kernel vectors are stationary | `NoGo.StationaryReference.exponential_fixes_kernel` | The exponential fixes a supplied kernel vector; no ticking clock follows. |

See [SCOPE](../../SCOPE.md#named-premises) for the remaining physical inputs.

## Geometry/physics ownership audit

| KA module | Shared PMAction owner | E8 or bridge content retained in KA |
| --- | --- | --- |
| WallRestPhase | `CyclicSpectrum.cycle_spectrum`, `cycle_phases`, `cycle_phase_lower`, `cycle_gap_attained`; `TwoStreamDispersion.flip` | Actual 43-clock marked walk, arc/conjugacy proofs, and classical-workload/phase comparisons. |
| SectorBudget | `PMAction.SectorBudget.energy`, `lattice_time_dilation`, `rate_antitone_central`, `sector_cKf`, `sector_response_budget` | Only the 43-refresh/capacity instance `PMKAutomaton.SectorBudget.refresh_bill`. |
| GradedWalls | `WallRest` with `DomainWallSpectrum`, `DetuningGap`, `WallDispersion`, `WallSeesaw` | PositiveCover, actual Clifford geometry and its covariance/locking bridges. |
| LinkCrossing / WallBridge | `WallRest.directed_generator`, `directed_seesaw_bounds`; `WallChiralCurrent.kernel_projector` | The actual KA coefficient map, 6/6/12 rate bridge and odd E8 seed-stabilizer obstruction. |
| RestWorkload | `GeneratorSelection.turnCost`; `RestPhaseBridge.frame_kac_error` is reused by WallRestPhase | Actual one-packet receiver rules, lifted 43-clock coordinate, return/marker workload and accounting placement. No duplicate Kac or selection law. |
| AlignedRootWalk / SpinRootFamily | `AlignedWalk.tick_unitary`, `tick_reverse`; `RootLinkSymbol.hop`, `periodicHop`, `rest_formula` | E8 root addresses/translations, glue-key sectors, 6/6/12 orbits and graded seed transport. |

Pure cycle, wall-spectrum and generic sector laws have one PMAction owner.
Removed exact wrappers use `Real.arccos_le_pi`,
`OperationalClock.no_disturbance`, and the existing current/carrier/charge
entry points directly. There are no compatibility copies in KA.


## Fixed walk

The values below follow from reversal, unit speed and leading light
isotropy at the Wilson point. These constraints fix the bare walk. They
do not fix the interacting carrier rates or the physical occupied mode.

| Quantity or test | Result | Lean entry point |
| --- | --- | --- |
| Orbit rates | a0 = a1 = 1/12; a2 = sqrt(2)/12. This solution is unique. | `GenerationIndex.rate_constraints_unique`; `FixedWalk.fixedRates`, `fixed_constraints`, `fixed_unique`. |
| Wilson sum W | 1 + sqrt(2), from 6a0 + 6a1 + 12a2. | `FixedWalk.fixedWilsonPoint_eq`. |
| Bare cancellation m0 | 1 + sqrt(2); the rest gap is zero exactly there. | `FixedWalk.fixedWilsonPoint`, `fixed_massless_iff`; exported by `Values`. |
| Constraints used | Reversal, unit axial speed and the Dirac quartic condition. The light Wilson mass term starts at order eight. | `FixedWalk.fixed_light_isotropic`; `GenerationIndex.wilson_mass_ray_order_eight`. The Wilson operator quartic condition is a different test. |
| Doublers | All nonzero zone corners have a positive gap. | `FixedWalk.fixed_doublers_gapped`. |
| Residual orientation | Exactly two (convention, reference-wall) classes under simultaneous wall exchange; crossings have opposite steps. | `FixedWalk.orientation_classes`, `fixed_reference_representatives`; `GenerationIndex.reference_crossing_direction`. |
| Weighted reversal | Reversing the entire product gives transpose and equal squared singular spectra. Reversing each arrow in the same factor order can give unequal spectra, even at the same Economy root. | `FixedWalk.whole_word_transpose`, `whole_word_mass_agreement`, `wall_relabel_massPolynomial`, `same_order_counterfamily`. A physical transport and ordering law is still needed. Matrix phases may differ; CP also needs the other sector and a current/readout map. |
| Economy nulls | Forward: (1, -k0/d, k0 k1/d²). Reverse: (1, k1 k2/d², -k2/d). All three labels are present when the cycle rates are nonzero; amplitudes depend on kappa. | `FixedWalk.orientation_nulls`, `reverseNull`; PMAction `OtherWallStationary.null_all_labels`; `FixedWalk.reverse_all_labels`, `carrier_support`. The resonance is d³ = -k0 k1 k2. Zero-product cases have zero-edge basis kernels (`zero_edge_nulls`). |
| Wall and chirality | The coherent right null is on the other wall. A supplied spin polarization embeds it with positive chirality, distinct from the physical reference background. The lazy offset retains an adjoint null on the reference side instead. | `FixedWalk.coherent_zero`, `polarized_chirality`, `polarized_not_background`; PMAction `OtherWallFlipEvent.offset_zero_mode`, `ReferenceDetuning.physical_form`. Neither wall support fixes a catalogue charge or identifies the background state. |
| Charge and native labels | The flavour kernel has no supplied native carrier/address/charge intertwiner. A generation coordinate still permits different EP charges. | EP `GenerationIndexBridge.economy_charge_unresolved`. Reference-background versus charged-lepton identity is not determined. |


## Sector charge

`SectorCharge` retains raw internal carrier readouts and antipodal geometry.
The physical operator construction is now the separate-factor `TypedModes`.

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Internal axis/sign readout | `SectorCharge.full_carrier_table`, `electric_from_carriers` | Triality carries each class to its vector chart; this selects no occupied carrier. |
| Raw odd geometry | `antipodal_readout`, `pure_type_odd_zero`, `charge_odd_iff_zero` | Coordinate identities only; no Dirac realization on these axes remains. |
| Canonical operator charge | `TypedModes.operator_preserves_charge_and_species`, `zeroMode_charge_and_type` | Spin/walls and internal type are independent factors; per-type Economy still has named incidence and event-law premises. |
| Reserved axis | `SectorCharge.reserved_axis_table` | Internal axis zero is the lepton axis; no carrier amplitude or wall rate follows. |

## Typed modes

This is a constructed mode space and transport extension. It does not identify
the retained internal-axis Dirac model with the new one, select an occupied
physical sector or derive its carrier rates.

| Factor or test | Carries or result | Lean entry point |
| --- | --- | --- |
| Sites (8) | Spacetime Dirac spinor and the two walls. Clifford ignores internal directions. | `TypedModes.clifford_internal_zero`, `clifford_ignores_internal`, `beta_alpha_internal_free`; existing `AlignedSpinLift.clifford_tests`. |
| InternalCarrier c (8) | Full minimal internal vectors, carried to the vector frame by existing triality. Internal axis/sign give colour/lepton and weak-partner labels. No odd-coordinate projection is imposed here. | `InternalCarrier`, `SectorCharge.toVector`; PMConstants `CarrierRepresentation.charges_from_carriers`. The class c is a frame parameter, not another generation count. |
| GenerationKey (3) | Existing nonzero aligned keys, in one common chart for all species. | `keyEquiv`, `requestedOrder`, `mode_card`: 192 finite basis labels per class frame. EP `TypedModesBridge.key_chart` relates the chart to the existing generation table. |
| Internal reference | The raw reference is (2,0,0,0), on internal axis 0, not a Dirac coordinate. Its aligned placement has zero Clifford image. | `reference_axis`; EP `TypedModesBridge.reference_placement`, `reference_classes`, `internal_clifford_zero`. |
| Transport and spin | Each constructed lift is A tensor 1 on internal carriers. Spin, beta/alpha, Wilson symbols/on-site terms, supplied coins and the address walk preserve internal labels and charge. | `onSites_entry`, `spinLift`, `wilsonHamiltonian`, `fixedHamiltonian`, `wilsonOnsite`, `coinLift`, `wilsonWalk`, `operator_preserves_charge_and_species`; unitarity is preserved by `lift_unitary`, `coinLift_unitary`, `wilsonWalk_unitary`. Root shifts have no internal displacement (`root_has_no_internal_step`). These are extensions of the listed spacetime operators, not all gauge/clock actions or the old native model. |
| Type interpretation | The conserved label is the internal right-species refinement u/d/nu/e, including its left partner component. A literal wall-dependent Q/L/u/d/nu/e label changes at a wall hop. | `typeProjector`, `displayed_type_not_conserved`. Electric charge remains T3 + Y_left/2 = Y_right/2. |
| Per-type carrier data | Different rates give a controlled sum M_t tensor P_t, rather than one common A tensor 1. It still preserves charge and species. | `controlledMass`, `controlled_commutes`, `controlled_on_type`. Carrier rates and the actual physical sector operators remain inputs. |
| Economy zero modes | Under `SameIncidence` and `EconomyPerType`, each occupied species restriction has determinant zero and a nonzero kernel. Zero is an attained lower bound of squared mass, so the lightest generation of each type is massless in this first-order model. | `per_type_economy`, `per_type_lowest_squared_mass`, `all_species_zero`; witnesses lie inside the type projector, not its excluded complement. `zeroMode_light_equation` places a witness on the other wall with positive chirality and independent internal charge. |
| Charges of the zeros | u: 2/3; d: -1/3; nu: 0; e: -1. The assignment follows from internal type, not the generation amplitudes. | `charge_table`, `zeroMode_charge_and_type`, `typed_coherent_zero`. Rates stay symbolic. |
| Flip and offset limits | Independent per-type Economy needs separate flip freedom and the stated stationary price contract. A shared flip requires equal cycle products. The real lazy branch needs a positive real product; an offset keeps an adjoint-null zero on the reference side, with the same charge. | `shared_flip_requires_equal_products`, `lazy_flip_value`, `typed_lazy_zero`; reuse `OtherWallFlipEvent`. No claim about the exact spectrum of the physical finite KA coin follows. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |

### Canonical typed placement

The internal-axis Dirac placement has been retired. Spin and walls act on
spacetime Sites; type and charge act on the independent internal carrier factor.
The [retirement manifest](PLACEMENT_RETIREMENT.md) lists every removed declaration
and each migration. Generic bank, observation and transport results remain.

## Shared flip test

| Test | Result | Lean entry point |
| --- | --- | --- |
| Bare beta direction | The other-wall beta matrix acts on Sites. Its bare lift is type blind. This does not fix the attempt-rate operator. | `SharedFlip.betaOther_blocks`, `TypedModes.onSites` |
| Type-controlled event | A symbolic positive rate a gives detunings -a on u/d/nu and -2a on e. All lazy attempts lie between 0 and 1/2. The native fibre split uses the existing beta coefficient. | `SharedFlip.attempts_admissible`, `delta_eq`, `native_fibre_split`, `rateMatrix_decomposition` |
| Admissibility checks | The generator is Hermitian, preserves charge and species, and kills reference-wall inputs. Its coherent evolution is unitary. | `flip_hermitian`, `commutes_charge_and_species`, `reference_wall_zero`, `coherent_evolution_unitary` |
| Shared-rate claim | False from factor placement alone: the controlled event is not A tensor 1. Its rates can be arbitrarily small. | `not_type_blind`, `arbitrarily_small_counter` |
| Economy consequence | Equal cycle products still need a shared-flip premise. The separate per-type pricing contract is retained. Closed-form spectrum and universality claims are not derived by this test. | `TypedModes.shared_flip_requires_equal_products`, `EconomyPerType` |

The counterprofile does not select the physical event law. The open input is
whether primitive attempts must be species blind, or how type-conditioned
controls are admitted and priced. Charge conservation alone cannot supply it.

## Per-type light spectrum

| Test | Checked result | Lean source and limits |
| --- | --- | --- |
| Forward spectrum | Zero lightest mass. The two remaining masses have product k^4 t^2 (t^4+t^2+1) and squared sum k^4 (t^8+2t^6+2t^2+1). | KA `LightSpectrum.scaled_invariants`, `plus_masses`, `plus_characteristic`, `plus_spectrum`; existing PMAction `DetunedWire.detunedWireOperator`. |
| Phase and root branch | Carrier phases and cube-root branches do not change the squared spectrum. | `phase_independent`, `cube_root_norm`. Equal carrier norms, swap/exchange order and Economy resonance are stated hypotheses; no reality premise is needed. |
| Forward bounds | For t >= 2, m2/|delta|^2 lies in [1,1+1/t^2]. The error of m3/|delta|^2 from t^2+1 lies in [-1/t^2,0]. Both errors vanish. | `plus_bounds`, `plus_small_limit`, `plus_large_error_limit`. |
| Same-order reverse | The proposed exact m3=|delta|^2(t^4+1/2) is false. The exact spectrum has trace k^4(t^12+t^8+2t^2+2) and product of squared masses k^8(t^14+2t^12+2t^10+t^8+t^4+t^2+1). | `reversed_exact_counterexample`, `reverse_characteristic`, `reverse_masses`. The t=2 witness satisfies resonance. |
| Hierarchy | The forward mass ratio grows as t^2; the same-order reverse ratio grows as t^5. In reverse, m2*t/|delta|^2 and m3/(|delta|^2*t^4) tend to one. | `reverse_bounds`, `reverse_small_limit`, `reverse_large_limit`, `hierarchy_laws`. Whole-word transpose is a different operation. |
| Conditional universality | With one supplied flip, forward types have second masses within the stated bounds of the same |delta|^2. | `SpeciesBlindFlip`, `conditional_universality`. `SharedFlip` shows that type/charge conservation does not supply this premise. |

The first-order spectrum still needs its physical mode map (`SameIncidence`),
coherent stationary pricing contract, carrier symmetry and per-type orientation.
Crossing normalization must be held fixed for a common physical mass conversion.

Forward t and 1/t have the same delta-normalized invariant pair (`LightSpectrum.reciprocal_normalized_invariants`). A large-t ratio fit does not select a carrier-ratio branch.

## Flip schedules priced by reads

| Question | Result | Lean entry point and contract |
| --- | --- | --- |
| Read price | An occurring read has positive price with positive occurrence probability and unit toll. No rate is set here. | KA `FlipReadPricing.positive_read_price`; PMAction `PersistenceSelection.event_price_pos`. The same execution-count rule underlies PMConstants `VevEntry.economy_one_insertion`. |
| Shared implementation | An accessible shared schedule is strictly cheaper than a nonempty conditioned-read schedule when their non-read bill is the same. | `shared_strictly_cheaper`. A zero-event schedule has no strict read saving. The internal read execution is a pricing contract, not inferred from a diagonal operator. |
| Exact conditioned types | For the exact target spectra and a supplied shared flip, the minimum reads each incompatible type-event once and reads no compatible type-event. | `LightSpectrum.Compatible`, `spectrumRequired`, `type_spectrum_selection`. Requires independent replacement/admission of the same-spectrum implementations and a common non-read bill. |
| Economy | Positive survival hazard selects exactly that read minimum. | `persistence_selects_reads`; reuse `RefreshSchedule.strict_if_extra` and `PersistenceSelection.survival_strictAnti`. |
| Limits | Positive read price alone does not order different non-read bills. | `total_cost_threshold`, `other_cost_counterexample`. Spectrum feasibility, carriers, event slots and other costs remain inputs. |
| Colour | Controls must have equal weights along each colour orbit. This does not force a common lepton/colour or up/down flip. | `colour_control_iff`, reusing PMConstants `ColourWallCrossing.weighted_equivariant_iff`. |

The conjugate up-type link (`SectorLinks.standard_links`) may require a different
flip or orientation. This is an open event-law question, not a conclusion of the
read-count selection theorem.

## Light-spectrum comparison interface

| Interface | Content | Scope |
| --- | --- | --- |
| KA `Values.lightPlusTraceQ`, `lightPlusProductQ`, `lightReverseTraceQ`, `lightReverseProductSqQ` | Exact rational evaluations of the proved invariant formulas. `light_invariants_degree` certifies their interpolation degree. | No fitted ratio or measured input is in these values. |
| [light-spectrum inverse diagnostic](../../tools/diagnostics/light_spectrum/LightSpectrumComparison.md) | Per-type inverse ratios, both orientations, reciprocal forward branches and the conditional shared-flip comparison. | Comparison only. Cross-sector interpretation needs common scale, scheme, mass conversion and crossing normalization. Carrier ratios and per-type orientation remain open. |

## Carrier ratio: what the tree supplies

For one type, Economy and equal small-carrier norms give
`t^3 = ‖K‖/k` (`CarrierRatio.economy_ratio`). For nonnegative real K this is
`K/k` (`economy_real_ratio`). The forward mass ratio is unchanged by reciprocal
t (`reciprocal_spectrum_ratio`); all masses scale together by `t^(-4)`.
The reversed operator has different reciprocal invariants
(`reverse_reciprocal_invariants_differ`). A class/wall-resolved carrier norm,
or a separately calibrated carrier scale and detuning, would tag the branch.
The mass ratio alone supplies neither datum.

The reference is the vector-class internal `(2,0,0,0)`, on internal axis zero.
The following inventory separates amplitude laws from counts and conditional
accounts. None selects a positive finite carrier ratio on its own.

| Existing object | Supplied or proved content | Consequence for K/k |
| --- | --- | --- |
| `ReferenceAxis`; EP `TrialityWalk.internal_classes` | Reserved internal axis zero; reference has vector class. | None: a label is not an amplitude. |
| `ReferenceDetuning.stationary_iff` | A stationary reference has zero reference-wall detuning. | None: the other detuning and carriers are free. |
| `PersistentBackground.persistent_background`, `NativeReferenceBackground.stationary_iff` | Stationary fields are uniform for the supplied update; common value remains free. | No class-dependent carrier law. |
| `ReferenceEconomy.servedCount`, `economy_selects_lepton` | Served gauge-index counts Q/u/d/L/e/nu are 3/2/2/2/1/0; colour-unbroken allocation is a named restriction. | Type allocation; no per-glue-class amplitude. |
| `ReferenceFrames.payload_count` | N minus the number of reserved slots, under its register contract. | Capacity, not a carrier ratio. |
| `ClassAdmission.all_classes_admitted`, `GenerationVacuumChoice.unbroken_class_freedom` | All three class copies of a supplied common spacetime generator; arbitrary class superpositions. | Symmetric copies, with no selected occupations or inter-class rates. |
| `CarrierEvents.carrier_card`, `active_card`, `uniform_activation` | Eight internal vectors per class, four active for the specified root reflection; probability one half under uniform sampling. | Equal primitive activation counts only; no timing-to-amplitude map. |
| `CarrierCost.primitive_trace_cost` | Expected cost under an explicitly admitted primitive and sampling contract. | No carrier rate without an event law. |
| EP `TrialityWalk.beta_fixed_counts` | Raw coordinate-swap fixed counts 0/4/0; changed fractions 1, 1/2, 1 under uniform sampling. | Coordinate certificate, not spacetime beta or kappa. |
| `NativeDetuning.coordinate_axis_crossings` | Raw coordinate reference-axis crossings 4/0/0. | No physical beta cadence or amplitude ratio. |
| `NativeDetuning.generator_split`, `RootTransferPhase.gap` | Centered lazy-transfer coefficient is minus half the gap; gap is `-2 log(1-2p)`. | Free attempt probabilities and clock calibration; no class ratio selected. |
| `CarrierAdmittance.uniform_hop`, `single_hop_anisotropic` | Equal-unit internal displacement sums are scalar with raw diagonal 16 (or 2 under the stated coordinate normalization); one displacement is anisotropic. | Equal-coordinate counts, not an admitted class-to-spacetime carrier rate. |
| `ChannelSymmetry.class_to_vector`, `CarrierTriality`; EP `GenerationOrbits`, `FullGenerationOrbits` | Triality coordinate isometries and supplied channel/stabilizer counts. | No amplitude scale or rate; chart relabelling does not select a carrier. |
| `ReadoutAccounting.selected_is_uniform`, `PreparationSelection`; `CarrierResponse.trace_cost` | Conditional uniform readout preparation and flagged repair accounts. | Prepared sampling weights and positive tariffs, not Hamiltonian kappa without an admitted execution. |
| `ReferenceSampling.ref_generators`, `ReferenceStiffness`, `SummedReference.sum_canonical_iff` | A supplied reference response index and refresh/continuum stiffness normalization. | The response index named kappa_R is not a class-resolved light carrier entry. No K/k follows. |
| `CarrierWeyl.word`; `PairedRootFlip`, `ClassBlindFlip`, `SplitClassBlindFlip` | Simple words have lengths 4/2/2/6/6/12; the first swap also has a two-root certificate (`CarrierRatio.coordinate_swap_words`). | Generating-set dependent certificates, not minimum prices. |
| `ReferenceClassHop.stationary_iff`, `out_of_reference_kills_light` | In its supplied common-spacetime model, first-order direct reference-wall light insertions touching the reference class vanish. | Conditional first-order `(K,0,0)`; no finite positive K/k until a restoring process is supplied. |
| `LightSplit.near_maximal`, `one_wall_flip` | Conditional wall-asymmetric carrier/flip laws and large-ratio inequalities. | No carrier magnitude selection. |
| `ReferenceWallFactorization.reference_wall_factorization`, `DetunedWire.detunedWireOperator` | Factorized light operator with supplied carrier and crossing entries. | K, small carrier magnitude and crossing normalization remain free. |
| `OtherWallFlipEvent.real_root_unique`, `lazy_root`, `attempt_probability` | Flip root is fixed given the carrier cycle product. | `t^3 = ‖K‖/k`; no separate equation for that ratio. |
| `NodeAmplitude.node_series`, `ReferenceNode.star_pair`, `restoring_series` | Equal-leg two-port admittance alpha/2; direct edge may be normalized to one by the network contract. | Conditional admittance ratio 2/alpha, not a derived Hamiltonian carrier ratio. |
| `ReferenceNodeBoundary.equal_floating`, `equal_clamped` | Floating equal legs give alpha/2; an equal clamped load gives alpha/3. | Conditional ratios 2/alpha or 3/alpha if the direct admittance is one (`CarrierRatio.equal_leg_ratios`). The boundary and duration/update map are inputs. |
| `PersistenceSelections.free_boundary_equal` | Free-boundary optimum under accessible alternatives and positive maintenance price. | Does not set the leg amplitude or its Hamiltonian-rate calibration. |
| `GenerationClock.histogram_table`, `silent_table`, `raw_orbit_sizes` | Key reading histograms; silent counts 2/8/0; raw key-orbit sizes 1/2/2, full-reading size one. | Key invariants, with no compulsory event, price or rate. |
| `FixedWalk.fixedRates`, `fixedWilsonPoint` | Kinetic root rates 1/12, 1/12, sqrt(2)/12; W and m0 equal 1+sqrt(2), under the stated symmetry/speed/isotropy constraints. | Root kinetics, not flavour carrier entries. |
| `TypedModes.mode_card`, `SharedFlip`, `FlipReadPricing.type_spectrum_selection` | Separate 192-label class charts; admissible typed attempts can vary by species; conditional read-price optimization. | No occupied-state law or t selection. |

`CarrierRatio.free_carrier_family` gives a continuous family satisfying Economy.
Counts do not become amplitudes without a primitive event, sampling law, update
map and common clock normalization. The conditional network alternatives above
are reported together; none is selected or fitted here. Experimental comparison
and the target ratio belong in tools/e8p and the open TODO, not in Lean statements.

## One mass currency

| Account | Lean | Result and input |
| --- | --- | --- |
| Principal rest phase | PMAction `MassCurrency.energy_events`; substrate `OccupancyCost.massEvents` | One canonical conversion to real event units. Energy unwrapping needs the stated branch and tick/vacuum identification. |
| Closed-form light spectra | `LightSpectrum.forward_event_invariants`, `reverse_event_invariants` | Exact event-currency invariants on the positive principal branch; the orientations retain their own polynomials. |
| Charged-lepton Economy zero | `TypedModes.charged_lepton_currency_tension` | Under typed per-species Economy, a nonzero charged mode is fixed for all times and has zero first-order event mass, not one priced event. |
| Unit calibration | [SCOPE](../../SCOPE.md#named-premises) | A substrate unit does not compute a particle mass. An electron-next-order reading needs a physical correction and calibration; neither reading is selected. |

## Rest schedule

The inventory is for a typed charged-lepton sector and its reference on a
**single shared serial resource**. That ownership/completeness contract is not
proved for KA. Algebraic coefficients are not occurrence counts, and a slot
operation is not one radian of phase. `RestSchedule.Kind` keeps these requests
separate; `total` sums a supplied whole-count profile, including the reference.

| Event or inventory | What existing Lean supplies | Per-refresh execution count or rate |
| --- | --- | --- |
| Root hops, each wall | `FixedWalk.fixedRates` gives generator weights 1/12, 1/12, sqrt(2)/12 under its kinetic constraints; `AlignedRootWalk.root_kind_counts` gives 6/6/12 roots. `fixedWilsonPoint_eq` gives the cancellation point. | Physical hop occurrences are free. These rotation coefficients are not primitive attempt probabilities or integer counts. Multiplication by a refresh length also needs the model-time/tick map. |
| Symmetric root word | `AlignedRootWalk.order_complete`, PMAction `AlignedWalk.tick`; `RestSchedule.root_factor_inventory` | 24 root factors in each half-word, 48 before the supplied coin. These are circuit factors, not a minimum execution price. `factor_serialization_obstruction` rules out assigning each to its own one of 43 slots, even before the coin. |
| Inter-wall hop/back | PMAction `DomainWallSpectrum.hop_relations`, `WallRest.hop_pair_admissible`; `ReferenceWallFactorization` | The unit-link Hamiltonian coefficient is not a hop frequency. General crossings and their pulse/event realization remain free. Hop and back terms do not force two separate executions. |
| Reference-wall beta flip | `ReferenceDetuning.stationary_iff` | Zero detuning under its stationary-reference premise; this does not prove zero maintenance or read executions. |
| Other-wall beta flip | `NativeDetuning.generator_split`, `OtherWallFlipEvent.attempt_probability`; KA `SharedFlip.not_type_blind` | Centered detuning is minus half the lazy-transfer gap for a supplied attempt probability. Economy relates it to the carrier product. Neither the primitive cadence nor a species-blind attempt law is derived. |
| Reference-wall carrier transfers, vector and two spinor classes | `FixedWalk.forward`, `CarrierRatio.economy_ratio`; PMAction `ReferenceClassHop` | K, r_s, r_c are supplied effective amplitudes. The conditional first-order direct reference-touching insertions vanish, but the restoring process and its event counts are not supplied. |
| Other-wall carrier transfers, same classes | `LightSpectrum.wire`, PMAction `DetunedWire.detunedWireOperator` | The swap/exchange subfamily uses K, r_c, r_s and equal small magnitudes k. No duration or amplitude-to-count law fixes their execution rates. |
| Reference maintenance | `PersistentBackground.persistent_background`, `NativeReferenceBackground.stationary_iff` | Uniform stationary minimizers under the supplied update; this does not give a complete physical primitive maintenance schedule. Count free. |
| Reference reads | `OperationalClock.necessary_response_positive`; KA `SectorDisturbance` | A mandatory interaction, occupied discrepancy contract, visits and deadline are missing. No per-type lambda or read count is derived or set here. |
| Carrier/channel geometry | `Channels.minimal_class_card`, `channel_total`; `RestSchedule.channel_inventory`; `TypedModes` | Eight minimal internal vectors per class and 32 substrate channels are state counts, not 32 sector/reference operations. The separate spin/type factors do not provide an operation schedule. |

| Scheduling result | Lean | Exact scope |
| --- | --- | --- |
| Shared slot window | `RestSchedule.slot_window`, `fits_iff` | A supplied combined count profile fits iff its total is 22 through 43. No adjacent idle slots is used for this entire active set, not asserted separately for each species. |
| Reconstruction | `reconstructed_fits` | The same criterion follows from the existing gap-only observation model. That physical observation model remains an input. |
| Labelled execution | `labelled_execution`, `serialization_budget`, `idle_budget` | Every supplied event label is allocated bijectively to an active slot; serialization bounds the total and the idle bound supplies the lower side. |
| cKf | `sector_cKf`, `normalized_cKf_iff` | For nonnegative resource toll c, operations K=total per refresh and f=1/Delta refreshes per tick give cKf at most c per tick. This is a slot-resource budget, not a phase/mass equality. |
| Missing execution | `overbooked`, `factor_serialization_obstruction` | Arbitrary counts do not automatically fit. Neither a complete physical count profile nor its amplitude-to-slot map is present. Step 5 is conditional, not a proved physical charged-lepton execution. |
| Carrier-ratio freedom | `carrier_ratio_not_narrowed`, `reciprocal_schedule` | For any supplied profile that fits, the current uncoupled scheduling and Economy equations allow every nonnegative carrier magnitude ratio (including the degenerate zero boundary); positive ratios retain both forward reciprocal branches. Physical admission of those profiles is not inferred. No narrowing of K/k follows yet. |

The missing object is an admitted, labelled rest execution: primitive events,
resource ownership/parallelism, durations and sampling/read semantics, the
reference's compulsory response, and a map from its amplitudes to those events.
Without it the physical admissible ratio set is undetermined. The uncoupled
mathematical constraints leave the nonnegative family, with a continuous positive interior, not a selected
value or a finite narrowed interval. No count has been chosen to obtain a ratio.

## Rest execution

Start with the substrate clock postulate's channel serialization and gap-only
reconstruction, then add reference ownership, then a physical sector update.
The numerical refresh is fixed within those existing premises. Neither a
specific active pattern nor a channel-to-primitive execution is thereby selected.

| Layer | Existing or new checked result | What remains free |
| --- | --- | --- |
| Forced substrate refresh | `SubstrateSchedule.execution_base`, `forced_refresh`: 43 slots, 32 active channel services, 11 idle, no adjacent idle. `Refresh.label` assigns every service to one active slot. | Active pattern and service ordering; the physical validity of the existing observation/clock premises. |
| Per-D4-sector channels | `service_card`, `carrier_addresses`, `direction_card`, `class_slots`: two distinct nonzero classes, eight services for each selected class and direction, zero for the omitted class. `GenerationEncoding` supplies the omitted-class pair convention. | Each D4 sector has three possible omitted classes (nine independent pairs of choices across two sectors); input/output names may be exchanged. The coding order selects no physical direction. D4 sectors are not KA outer walls. |
| Pair symmetry | `pair_relabel`, `choice_count`; existing `GenerationEncoding.pair_types_three`. | All pairs are related by class-label permutations in the count model. This is not an assertion that the interacting clock group preserves every such relabelling. |
| KA tick versus substrate slots | Existing `RestSchedule.root_factor_inventory`; `SubstrateSchedule.serial_duration`, `serial_rate_bound`. The symmetric tick has 48 root factors before its coin. If each has a distinct unit slot, its duration is at least 48 slots. | Neither that serial admission nor a parallel realization is supplied. No per-factor minimum price or one-slot parallel tick is derived. |
| Rate conversion | `rate_conversion`: expected work p per KA tick gives 43 p / tau per refresh under a supplied positive tau slots per tick. `timing_free` exposes the unselected clock annotation. | Tau and its physical factor-order/resource realization. Timing metadata alone is not an admitted walk execution. |
| Reference labels and stationarity | `SubstrateSchedule.reference_labels`, `reference_stationary`, `reference_beta_zero`; existing `ReferenceDetuning.stationary_iff`. The typed reference is internal vector class, axis zero, on the stationary reference wall. Identifying its detuning with the stated lazy beta law forces that beta attempt to zero. | This does not give its other repair, transfer or read counts. There is no D4-sector to outer-wall execution map. |
| Reference background and price | PMAction `PersistentBackground.persistent_background`, `persistent_in_family`; PMConstants `ReferenceEconomy.economy_selects_lepton`, `reads_reserved`. Uniform backgrounds minimize the stated excess price; the colour-preserving cheapest reserved type is L, serving two gauge sectors. A reserved read has zero extra price. | The reference value, accessible preparation and compulsory physical response. Zero extra price is not a zero event count. |
| Reference slot ownership | `SubstrateSchedule.reference_fits`, `booked_card`, `reference_booking_free`, `reference_frame_residual`. A supplied booking of active services occupies exactly that many slots and fits in the 32-service base. `ReferenceFrames.payload_count` supplies the complement count. | No booking is derived. The 172-cell static reference frame is not a 43-slot event schedule. Empty and full bookings are compatible accounting annotations, not physically admitted reference histories. |
| Reference-class eligibility | `reference_class_eligibility`: a nonempty booking confined to the vector class in a D4 sector requires that class to be included there. | The ownership and nonempty-service contract itself is missing; the stationary reference equations do not select the omitted pair. |
| Active charged-sector residual | `SubstrateSchedule.remaining_card`, `class_residual`, `residual_slots_split`: 32 minus the reference booking in total, eight minus its bookings in each selected class, zero for the omitted class. | A physical residual owner and its primitive operations. The eleven idle slots are not extra active opportunities. No per-wall carrier attempt count follows from these D4-sector quotas. |
| Transfer clock and amplitude | Existing `RootTransferPhase.heat_matches`, `NativeDetuning.generator_split`, `OtherWallFlipEvent.attempt_probability`. The exact heat identity is exp(-generator) = transfer squared: two primitive transfer ticks per logarithmic heat unit. | Its primitive tick is not identified with a KA tick or substrate slot. The centred coefficient is minus gap(p)/2 on that generator clock; absolute rates require this clock map. A common conversion factor cancels in a magnitude ratio. |
| Carrier rates and branch | `SubstrateSchedule.services_allow_lazy_identity`, `residual_does_not_fix_ratio`, `residual_reciprocal_branches`; existing `RestSchedule.carrier_ratio_not_narrowed`, `CarrierRatio.free_carrier_family`. The same booking admits scalar lazy probabilities for every nonnegative magnitude ratio and every positive small-carrier scale. Economy alone retains its continuous carrier family. | No physical K/k or branch is derived. The uncoupled scalar/accounting constraints leave the nonnegative family, with both branches for a positive ratio. The physical admissible set remains undetermined. |

The single missing object is an admitted joint labelled stochastic execution
of reference and charged sector on this fixed refresh. It must specify service
ownership, the D4-class/outer-wall/light-operator map, primitive opportunities,
the common clock, conditional attempts/reads and the reference's compulsory
response. A busy channel can still perform a lazy identity. Thus an opportunity
quota and the exact heat formula do not together select a carrier rate. No
carrier magnitude, reciprocal branch or incidence orientation has been removed
from the free inputs; only the global substrate service totals are fixed.

## Node carriers

The existing node results distinguish the reference wall from the other wall.
They therefore stop the proposed same-law derivation at step 1. They do not yet
fix physical carrier ratios, select a forward orientation or supply new Values.

| Test | Lean | Result and limit |
| --- | --- | --- |
| Class routing | `NodeCarriers.reference_class_direct`, `other_class_touches`; canonical `PMAction.ReferenceRouting.direct_iff` | The reference-class shift is direct on its wall. Every other nonzero shift has an admissible starting class touching the reference. These are class-incidence facts, not rates or event counts. |
| Internal-axis counts | `internal_axis_counts`, `vector_axis_counterexample`; canonical `PMConstants.ExchangeAxis` | Six vector displacements avoid axis zero and two touch it. All spinor and conjugate-spinor displacements touch it. The universal claim that every vector displacement avoids the axis is false. This axis count is not the class-incidence rule. |
| Typed reference | `reference_internal_axis` | The reference is vector class on internal axis zero. Spacetime Dirac components remain in Sites, separate from internal carrier axes. |
| Reference-wall direct exchange | `reference_wall_direct_zero`, `reference_wall_kills_light`; existing `ReferenceClassHop.stationary_iff` | A stationary nonzero class-zero reference forbids direct exchanges to the other classes on its light chirality. A process restoring the reference can contribute beyond this direct term, but its size is not fixed here. |
| Other wall | `other_wall_invisible`, `independent_other_wall_exchange`, `wall_asymmetry`, `unit_not_node_attenuation` | Every opposite-wall block annihilates the reference because it has no support there. A unit, conserving block is an explicit nonzero witness, different from both proposed node attenuations. This is a local algebra counterexample to imposing the reference-wall constraint on both walls; physical mode admission is not claimed. |
| Conditional scalar node laws | `calibrated_weight`, `one_leg_magnitude`, `two_leg_admittance`; `PMAction.NodeElimination`, `NodeAmplitude.node_series` | Given the stated calibration, the through weight is alpha; a leg magnitude is sqrt(alpha); a floating equal-leg admittance is alpha/2. These do not identify a Hamiltonian carrier ratio k/K on either wall. |

The missing bridge is the physical restoring process on each wall, its port
boundary conditions, direct-carrier normalization and common event clock.
`ReferenceWallFactorization` keeps the two walls' carrier inputs distinct;
`LightSpectrum`'s swap/exchange carrier family is an extra identification.
No equality of the two species pairs' spectral ratios follows from the node
routing alone. The later spectrum, Values and e8p steps are deferred under
the requested wall-specific stopping rule.

## Mass-unit fork

| Reading | Checked constraint | Open input |
| --- | --- | --- |
| F1: one principal-phase line | `LineCount.event_unit_fork`: a heavy/electron ratio above pi*Delta requires an electron phase below one event. Economy's first-order zero needs a next-order correction. | Physical electron phase and mode admission. Hadron/atom event ledgers need conversion to this electron unit. |
| F2: electron is one event | `electron_unit_line_count`, `sector_needs_lines`: at least ceil(m/(pi*Delta)) independent additive lines; at least two above capacity. | Occupied lines, additivity and the next-order one-event electron correction. Existing electron-unit ledgers still need their phase identification. |
| Unsuppressed link | Candidate y=1 at v/sqrt(2), using the existing VEV objects. | Physical scale and electron suppression. No values or unit convention are changed. |

## Sector pillars

Generic `PersistenceMechanics.PillarNecessity.six_necessary` applies within
its stated robust model class. `SectorPillars.RealizesGeneric` lists the six
application bridges; `sector_necessary` needs them. No physical instance is
asserted. Stage 1 contains survival predicates only, with no mass assignment.

| Pillar | Mechanism | Lean object | Status | Round |
| --- | --- | --- | --- | --- |
| Capacity | Principal rest-phase demand <= line intake piDelta per refresh | `SectorPillarsCPG.capacity_is_generic`, `principal_mode_capacity`, `wall_light_capacity`, `effective_light_capacity`, `excess_needs_lines` | Derived phase-budget inequality. `capacity_sustains_mode` sustains a reserve under the stated balance recurrence; actual resource execution and occupied/additive lines remain inputs. | 1 |
| Protocol | Unitary relative-phase locking of occupied wall components | `SectorPillarsCPG.nonzero_energy_both_walls`, `nonzero_mode_locked`, `remove_hop_breaks_relative`; generic `UnitaryPillars` | Closed for nonzero-energy rest eigenmodes of the unequal-wall Hamiltonian. The stationary single-wall reference is an essential zero-mode exception; coherence of eigenmodes is not relaxation of arbitrary states. | 1 + unitary round 2 |
| Governor | Unit norm gain, restricted forward crossings and gapped corner modes | `split_update_norm`, `split_update_governor`, `crossing_support`, `fixed_doubler_restriction`, `crossing_removal_cost` | Unitary amplitude norm is conserved. Generic Governor follows under the explicit norm-feedback reading; NetCost removal of forbidden events is the transition-restriction reading, with event admission still supplied. | 1 + unitary round 2 |
| Toll | Positive registered-tick duration and expected transition persistence price | `SectorToll.duration_floor`, `registered_not_zeno`, `calibrated_leg_price`, `two_leg_readings` | Duration closed for strictly advancing registered tick transitions. Node-leg price is conditional on the existing calibrated current/event contract; primitive registration, paths and other transition prices remain open. | 2 |
| Map | Correction toward a retained record reference under bounded disturbances | `SectorMapMargin.Identifications`, `ratio_is_viable_radius`; generic `MinimumMargin.persistent_iff`, `minimum_iff` | Conditional physical reading: flip norm is disturbance, normalized carrier amplitude is correction gain and paid rate. The admitted record/readout dynamics remain to be derived. Gauge Map stays a separate weaker screen. | 3 |
| Margin | Viable record radius bounds robust deviation W/k; Economy saturates the closed radius | `SectorMapMargin.ratio_is_viable_radius`, `disturbance_normalized_radius`, `carrier_ratio_of_radius` | Conditional t=R and K/k=R^3. No candidate selects a physical R per type. Closed-radius saturation does not prove uniformly positive pointwise metric Margin. | 3 |

### Capacity, Protocol and Governor: sector versus substrate

`SectorPillarsCPG` compares mechanisms, not prices. It does not instantiate the
full six-field lifetime model. Exact wall energies (`DetuningGap.lightGap`) and
effective `LightSpectrum.plusSmall`/`plusLarge` use the canonical principal-phase
conversion. An unwrapped effective energy is not automatically below pi. Excess
single-line demand fails Capacity; independent additive lines obey LineCount's
ceiling bound. `excess_depletes` is the failure theorem for a supplied reserve
balance. `substrate_capacity` puts the same piDelta phase intake beside
PMSubstrate `Capacity.capacity_is_max`'s maximal geometric boundary (module `CapacityBarbier`). Their physical
identification is not inferred from equality of the numbers.

| Mechanism | Sector result | Substrate counterpart | Per-refresh expected transitions |
| --- | --- | --- | --- |
| Capacity | Principal phase <= piDelta for one line | PMSubstrate `Capacity.capacity_is_max`, in `CapacityBarbier` | No transition count follows from a phase budget. Need primitive operation/phase and resource-execution identification. |
| Protocol | Conditional coherence of two real wall records; Hamiltonian hop does not supply its recurrence | `PersistenceEvents`: one selected successor among 167, probability 1/167 | With N admitted successor trials per refresh, N/167. N is not derived; 43/167 would require one trial per clock slot. No sector hop-event count is selected. |
| Governor | Forward h -> h+1 support (adjoint reverses it), fixed Wilson doubler gap; unitary total norm bounded | `PersistenceEvents`: two boundary slots out of 43, probability 2/43 | With N admitted trials, 2N/43. A complete clock traversal visits exactly two boundary slots; equating those visits to sector Governor events needs an event map. |

`substrate_probabilities`, `substrate_expected_counts` and
`substrate_boundary_count` prove these finite statements. The sums of marginal
probabilities need no independence. They do not select a sector attempt cadence
or a measurement instrument turning coherent amplitudes into counted events.
`unitary_feedback_governor` closes the generic Governor for a model whose feedback
is the norm of an admitted unitary execution. That feedback reading remains
explicit; it is not inferred from a support mask or a gap.
`cyclic_feedback_counterexample` concerns nonunitary cyclic matrices; it is not
an unstable admitted quantum walk. Restriction of support and the doubler gap
do not by themselves prove the generic capped-feedback law. No C/P/G event
price or new physical rate is assigned here.

### Physical Map and the colour-filter obstruction

`ColourMap.ReferenceRecord` attaches a candidate to the generic drifting-record
model. Its repair is a function only of the supplied reference-relative signal.
`PhysicalMap` is `PillarNecessity.Map`, separate from the weaker gauge screen.
`physical_map_necessary` reuses generic necessity; `no_signal_not_persistent`
reuses dissolution when every signal equals the reference's zero-correction
signal. No typed candidate is asserted to realize this interface yet.

| Proposed step | Existing result | Limit |
| --- | --- | --- |
| Reference stabilizer | PMConstants `ReferenceAxis.axis_stabilizer` | Characterizes Hermitian generators fixing the axis. It does not restrict every correction observable. `ColourMap.stabilizer_not_readout_blind` gives a traceless Hermitian stabilizer with different diagonal readings on two colour states. |
| Colour-free readout | PMAction `ColourRegister.readout_colour_free`; `ColourMap.equal_norm_readouts` | A tensor readout A tensor 1 is independent of colour at fixed norm. No theorem says all reference-relative readouts have this form. |
| Transport and fluctuations | PMAction `GaugeFluctuation.hess`, `CommonResponse.stateFlag`, `FlatPersistence.flag_zero_iff`; `ColourMap.transport_detects_moved` | Transport can be detected. The tree does not admit it as recurring drift of a typed record with only colour-blind correction. |
| Physical colour Map | `ColourMap.no_signal_not_persistent` | Conditional failure of an uncorrected drifting record. A physical drift law, viable tolerance and allowed correction algebra are missing. Singlet colour invariance alone does not prove the other Map duties. |

The derivation stops at this missing admitted colour-record evolution. A compact
colour rotation is not itself an unbounded scalar drift. The isolated-colour
premise is retained; nine locked colourless labels are not a derived survivor
count. The existing 90/45 upper screens below remain unchanged. Colour-singlet
composites have their separate many-carrier constructions in PMHadrons; this
check does not prove that only such composites persist.

### Typed enumeration and survival limits

`basisEquiv` identifies the 96 channel/key/outer-wall labels times two spin
polarizations with all 192 states of `TypedModes.Mode 0`. `carrierFrame`
transports other internal triality frames; it adds no generation multiplicity.
The sixteen channels already include colour multiplicities and a left/right
role. The independent outer wall is retained until an admitted lock relates it
to gamma chirality. `locked_type_agreement` proves the literal packet type
agrees with the typed outer-wall readout on that subspace. Antiparticles are
not an additional factor in this table.

| Screen (spin polarization suppressed) | Total | Colour components | Per key |
| --- | ---: | ---: | ---: |
| Raw typed labels | 96 | 72 | 32 |
| Declared gauge Map | 90 | 72 | 30 |
| Gauge Map plus optional vacuum lock | 45 | 36 | 15 |
| All six physical predicates | Not selected | Not selected | Not selected |

`screen_counts`, `generation_counts`, `class_counts` certify the finite rows.
The locked class multiplicities over all keys are 18,9,9,6,0,3; per key they
are 6,3,3,2,0,1. The total gauge singlet has six raw label copies, or three
under the lock, and is exactly what gauge Map removes. Restore the factor of
two for the displayed spin-blind label screens; a physical survivor count
additionally needs `SpinBlindAdmission`. It is not another species count.

`count_not_forced` gives formal completions with 0, 90 or 45 survivors, for
any supplied phase function. They witness logical underdetermination, not
admitted physical histories. `admitted_locked_count` gives 45 only with all
its named physical hypotheses. `survivor_upper_bound` gives 90; the additional
lock identification reduces that upper bound to 45. No unique full count is
forced by the current tree.

`coloured_survives_completion` retains every Q colour component at every key.
No checked screen excludes isolated colour. `coloured_exclusion_needs_input`
shows exclusion must enter a still-free Margin, coherence, Toll or cycle law.
A physical Margin against the disturbance of an isolated colour field is one
candidate; no pillar is proved to realize it yet. Catalogue's
`IsolatedColourPremise` is retained. The old receiver-only PMChecks predicates,
survivor enumeration and private toy Protocol are deleted; its root re-exports
the canonical typed layer.

Stage 2 must derive pillar COUNTS from admitted executions, not search integers
to match a target. `OccupancyCost.countable_costs_at_residual` proves a fixed
residual permits only countably many ledger prices; allowing arbitrary real
residuals or numerical matches does not establish an execution or its price.
The retained F2 execution target is the legacy decomposition Capacity
(sigma*Delta) - Map (chi) - Protocol (2*pi) + Margin feedback
alpha*(chi+sigma)/(1-alpha). It is not a derived occupied-line execution;
the pillar labels do not identify these terms with substrate coefficients.
This task supplies no new mass ledger.

## Texture-zero bridge

PMAction owns `TextureZero`: exact GST, bounded quadratic light mass and
cubic angle error, with a decoupled-spectator extension. The KA Economy kernel
supplies a zero first-order mode; it does not supply the required perturbation
in that mode's physical current frame. PMFlavor `TextureZeroReadout` supplies
the explicitly conditional literal-aperture comparison, exported through
`PMFlavor.Values.msOverMd`. No KA copy of the mass physics is introduced.

## Unitary sector Protocol and Governor

`SectorPillarsCPG.nonzero_energy_both_walls` proves both walls are occupied by
every nonzero-energy rest eigenmode of `ReferenceDetuning.Hw delta_O 0`.
`nonzero_mode_locked` gives its fixed cross-wall relative ratio under common
eigenmode phase. `remove_hop_breaks_relative` uses the existing beta rotation:
without the hop, the other wall changes sign at pi/|delta_O| while the
zero-detuning reference wall stays fixed, so an occupied cross-wall relative
phase cannot remain fixed. This is continuous-time phase winding, not loss of
norm; a sampled tick record can alias it.

The zero-energy exception is proved, not discarded:
`single_wall_reference_counterexample` is stationary on the reference wall
alone for every delta_O, even when it is nonzero. `hop_has_kernel` explains why
a nonzero matrix hop does not satisfy the scalar theorem's nonzero-coupling
hypothesis for every spin polarization. Thus the unrestricted claim that ALL
light modes must occupy both walls is false. Also `DomainWallSpectrum.H` has
equal detunings on the two walls; the required unequal-detuning instance is
`ReferenceDetuning.Hw` / `WallExchange.H2`. `economy_flip_nonzero` needs a
nonzero carrier product; Economy alone also allows the zero-product case.

`split_update_norm` supplies the actual `SplitUpdate.update_unitary` result to
generic unitary norm conservation. `split_update_governor` derives generic
Governor when feedback is that norm. Its gain is one for positive norm; no
artificial cap or gain is inserted. `allowed_crossing_count` counts three
forward support positions, not three executed transitions per refresh.
`crossing_removal_cost` reuses NetCost's removal rule on supplied uniform event
sets. Actual event histories and their probabilities are still inputs.
The older real averaging adapters remain explicitly conditional; they are not
the unitary coherence mechanism. No transition cadence or mass input changes.

## Sector Toll: duration and transition price

`SectorToll.RegisteredTransition` has strictly ordered integer tick endpoints.
`walk_tick_duration` proves that the walk's integer-indexed n -> n+1 update takes
exactly one tick. `duration_floor` proves at least one tick and `registered_not_zeno` reuses the
generic Toll mechanism. `discrete_toll` identifies the generic model projection
when its floor is one. These claims cover registered clock transitions; they
do not prove that every primitive inside a split/root word occupies a separate
tick. A physical primitive-to-clock registration is still required.

With unit primitive toll, an event probability contributes itself to expected
price, following `CommonResponse.responseCost` and the substrate's
`PersistenceEvents.toll_persistence`. Probability, duration and Hamiltonian
amplitude remain distinct quantities. `calibrated_leg_price` derives alpha
from the supplied node-current law; `leg_service_price` prices an admitted
number of such services linearly. No independence is needed for the sum.
The calibrated alpha is a through-event weight; the complementary stream has
weight 1-alpha. Routing alone does not identify a class exchange with either
measured event, so that event identification remains explicit.

| Transition type | Crosses reference node? | Legs | Transition-price status |
| --- | --- | --- | --- |
| Reference-wall spinor-class incidence exchange | Class incidence can touch the reference (`NodeCarriers.other_class_touches`); spinor displacements touch its axis. The measured passage still needs a path/event identification | Path/port dependent; one in an admitted one-leg passage | alpha per calibrated leg event at unit toll. Total path trials/leg count not selected. |
| Admitted two-leg reference-node path | Yes under its supplied path contract | 2 | Two leg services: 2 alpha expected price. A unique product-amplitude passage has squared magnitude alpha^2; a floating equal-leg network has admittance alpha/2. Neither is a replacement for the per-leg service price. |
| Vector-class direct incidence route on the reference wall | Direct in class routing | 0 node legs for that direct route | Zero contribution from these node-leg services; total bypass price is undetermined. This is not a claim that every vector displacement avoids the reference axis. |
| Opposite-wall carrier exchange | Not determined by reference stationarity | Undetermined | Undetermined; `NodeCarriers.other_wall_invisible` / `wall_asymmetry` leave its restoring process free. |
| Root kinetic factor, wall hop, or beta event without a node-passage identification | Not identified by the present routing theorem | Undetermined | No node-based price is derived. Supply its persistence event and trial count. |

`one_leg_readings` and `two_leg_readings` retain the existing amplitude and
network identities while separating them from transition prices.
`bypass_probability_not_selected` shows constant label-invariant probability
annotations can take any value in [0,1]; this is underdetermination of accounting
metadata, not admission of every physical bypass process. No price is fed into
LightSpectrum or used to select a carrier rate. Map and Margin remain round 3.

## Sector Map and Margin: viable-radius reading

`SectorMapMargin.Identifications` names the physical bridges: W is the
other-wall flip norm, the normalized small carrier is the dimensionless
correction gain, its paid correction rate is that gain, and the viable record
set is the closed radius R. The positive correction price is supplied by the
existing price account, not selected here. These identifications are not
consequences of coherent amplitudes or the light singular spectrum.

`ratio_is_viable_radius` derives t=norm(delta)/k=R from robust persistence and
Economy under those named bridges. `carrier_ratio_of_radius` reuses the existing
Economy relation to give norm(K)/k=R^3. In these equations R and W use matched
record units. If radius is instead normalized by one disturbance magnitude,
`disturbance_normalized_radius` gives R/W=1/k; it is not a second t. The open
boundary warning in `MinimumMargin.strict_radius_counterexample` remains:
closed-radius saturation is not uniform positive distance along the trajectory.
No numerical radius, physical failure set or correction instrument is chosen.

### Viable-radius candidates (existing objects only)

| Candidate non-viability reading | Existing Lean object / test | Lepton-axis radius (e, nu) | Colour-axis radius (u, d) | Does it give R_colour/R_lepton = sqrt(3)? |
| --- | --- | --- | --- | --- |
| Phase outside an admitted unwrapped principal branch, or excess additive line phase | PMAction `MassCurrency.principal_energy_events`, `AlignedRestPhase.line_phase_bound`; KA `LineCount.refresh_phase_le`, `additive_line_count`. Principal readings themselves always obey the bound; folding alone is not a persistence failure theorem. | No record-space R. Branch bound pi/tick, piDelta/refresh per line. Occupied independent lines per type, record-to-phase map and selected branch/reference are missing. | Same bounds; no type or up/down split, and no record-space R. | No. The common capacity numbers have ratio 1 (`common_aliasing_bound_not_sqrt_three`); equating capacity to record radius is not derived. |
| Read as another generation key | `GenerationClock.histogram_table`, `silent_table`, `reading_fixes_keys`; `GenerationIndex.readout`, `no_unique_tick_survivor`. Keys/readouts distinguish discrete labels but do not price separation. | None: no admitted record metric, tolerance or failure boundary at a key change. | None; no lepton/colour or up/down radius map. | No radius law. Silent counts 2/8/0 are key counts, not distances or type radii. |
| Outside reference correction reach | PMAction `ReferenceRouting.Direct`, `direct_iff`; KA `NodeCarriers.reference_class_direct`, `other_class_touches`, `other_wall_invisible`. Direct/touching class routes are not a distance-to-unreachable-set predicate. | None: physical restoring process, port path, record metric and reach threshold missing. | None; leg/network identities do not give a radius, and the opposite wall is not fixed by reference stationarity. | No radius law. One-/two-leg networks are not viable-radius bounds. |
| Outside a supplied typed viable set / beyond its record tolerance | `SectorPillars.MetricMargin`, `MarginAdmission`; `ColourMap.ReferenceRecord` / generic `PillarNecessity.Model.viable`, `recordBound`. The failure set or tolerance is supplied by the application. | Free until V, record/readout and disturbance admission are derived. | Equally free; type-dependent V/tolerances are not selected. | No forced ratio. The predicates accept supplied sets; they do not construct a type-dependent boundary. |
| Gauge-invisible total singlet | `ProgramClasses.invisible_iff`, `SectorPillars.map_observable_iff`, `total_singlet_iff`. This is a weaker finite gauge screen, separate from physical record Map. | No R: a Boolean label test, not radial correction failure. | No R; no isolated-colour failure follows from this screen. | No radius law. The isolated-colour premise is not removed. |
| Internal carrier support / available axes | PMConstants `CarrierRepresentation.one_axis`, `lepton_axis_split`, `sign_split`; `ReferenceAxis.axis_stabilizer`. Each minimal vector carrier occupies ONE axis; there is one reserved axis and three colour-axis choices. | No failure radius follows from having one available axis. | No failure radius follows from three available axes; no theorem identifies those choices with a simultaneously filled radius ball. | No. A sqrt(number of axes) law needs an additional norm/occupation/disturbance and viable-boundary argument absent from these counts. |

Thus every candidate leaves the physical R per type unselected, and none forces
the proposed sqrt(3) relation. This is not a theorem excluding a future physical
radius with that relation. `generic_radius_family` illustrates the generic
freedom: the same disturbance and price permit each supplied radius >=1 with
an adapted optimal gain. It is a model-family witness, not a sector admission.
SCOPE relabels the open coordinate t as viable radius only conditionally; the
number of free magnitude coordinates does not drop. Rounds 1-2 are reused.
