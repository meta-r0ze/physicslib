# ParticleSubstrate — checked results

`PhaseBilling` prices the mode visits of one record and derives the outstanding debt from its reserve trace.

## What ParticleSubstrate is

ParticleSubstrate defines the aligned E8 root walk, its clock symmetry and packet transport.
It supplies the spin lift, the covariant root-link family, the unitary walk and
the domain-wall fermion on aligned roots. It also supplies node registration,
records and decay interfaces. ParticleSubstrate does not select physical seeds, the coin, the
factor order or an occupied sector. ParticleAction identifies particles
([ParticleAction OVERVIEW](../ParticleAction/OVERVIEW.md)). E8Action owns the generic
wall, cycle and sector mathematics.

The Lean source is the ground truth. This file is a map. Working notes are in
module docstrings. Older round-by-round notes are in git history.

## Scorecard

| Target | Checked result | Open |
| --- | --- | --- |
| Amplitude propagation | Local unitary split, conserved norm (`SplitUpdate.update_unitary`, `update_population`) | Physical seeds, coin, factor order, sector admission |
| Fermion on aligned roots | Exact Wilson domain-wall Hamiltonian; bare rates fixed; doublers gapped (`WilsonRoots`, `FixedWalk`) | Interacting coin, occupied mode |
| Generations | Three keys; the clock reading separates all three (`GenerationClock`) | Branch order is in `ParticleAction.MassHop.ladder_order` and tier pricing in `ParticleConstants.MassHop.tierOf`; the frame map for the current is open (TODO, address intertwiner) |
| Mass and cost | Line bound pi*Delta per refresh (`LineCount`); one event currency (`MassCurrency`) | Occupied lines; next-order first-generation phase |
| Automaton pillars | Invariants proved; Causality test bites (48 > 43) | The six pillars of the automaton ("Six pillars of the automaton") |
| Sector pillars | Capacity and Toll mechanisms (`SectorPillarsCPG`, `SectorToll`); Protocol and Governor at rest in E8Action `RestProtocol` | Map and Margin executions; physical instance |
| Registration | What a tick counts: distinct (type, landing) steps other than the refresh (`PersistenceMechanics.TickRegistration`); a locked mode registers nothing beyond its refresh (E8Action `ModeRecord.mode_tick_registers_nothing`); one event has only forward routes (`PersistenceMechanics.RouteCount`); per-leg price `α`, two legs combine in series (`SectorToll`, ParticleTransfer `readout_quark_13`) | Applying it to multi-record events (composite wholes, E8Action TODO) |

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
| Root tick | `RootTick.serial_tick_exp`, `RootTick.root_tick_exp` | each product (serial or symmetric) is `exp(-iτH)` up to `Cτ²` for `0 ≤ τ ≤ 1`; `C` does not depend on `k` |
| 4D Euclidean kernel | `RootPropagator.kernel_limit`, `euclidean_limit`, `kernel_periodic`, `rootTick_unitary`, `kernel_isUnit` | `(e^{−iτz} − U)/τ → −i(z − H)` up to `Cτ`, uniform in `k`; at `z = −ik₀` the limit is `−k₀ + iH`; period `2π/τ` in real `z`; invertible at every `k₀ ≠ 0` |
| Fourier transport | `hop_plane`, `unitary_sector_intertwiner`, `homogeneous_sector_charpoly` | Equal spectra on a common homogeneous domain |

## Full clock-root symmetries

The clock root is `ClockPlane.cu`. The full 43-state reading also uses `cv`.
Check the second vector before applying a root-stabilizer statement.

| Object | Result | Lean |
| --- | --- | --- |
| Ambient group | Root reflections act as lattice isometries | `ClockSymmetry.Weyl`, `weyl_norm` |
| Clock-silent reflections | Reflection in a root that reads zero (22 roots) keeps every clock reading | `ClockSymmetry.reflection_preserves_clockReading`, `ClockRing.silent_roots` |
| Ten aligned placements | Each is the certified placement moved by a word of silent reflections; all aligned and distinct; no other aligned placement exists (all 960 aligned A3-chain + completing-root tuples have one of the ten internal D4s) | `ClockSymmetry.placementWords`, `moved_placements_aligned`, `moved_placements_distinct`, `aligned_placements_are_ten` |
| G+ | Keep both D4 factors, fix `cu` | `Gplus`, `projector_sectors` |
| G+- | Fix `cu` up to sign | `Gpm` |
| Glue image | Identity and the spinor-key swap; clock key (0,1) fixed | `full_generation_image` |
| Generators | Six D3 reflections and a glued word | `ClockSymmetryGenerators.positive_generators_exhaustive` |
| Clock limit | The swap does not preserve the `cv` reading | `swap_changes_clockReading` |

## Generation keys

ParticleSubstrate supplies the generation count: three nonzero glue keys. ParticleAction takes this as an
upstream input to the Tier Ladder (`CoefficientPremises`).

| Key | ParticleAction index | G+ orbit | Full-reading orbit | Root readings (+1, -1, 0) | Silent count |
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

| Index | ParticleSubstrate key | Omitted class | Occupied classes |
| --- | --- | --- | --- |
| 0 | (0,1) | 2 | {0,1} |
| 1 | (1,0) | 0 | {1,2} |
| 2 | (1,1) | 1 | {0,2} |

`GenerationIndex.index_table` and ParticleAction `GenerationIndexBridge.table` join the index
sets. They are not the same state label. `no_unique_root_survivor`,
`no_full_survivor`: the conservation tests select no unique physical index.

## Domain-wall fermion on aligned roots

| Result | Lean | Scope |
| --- | --- | --- |
| Wilson identity | `WilsonRoots.root_hamiltonian_eq`, `rest_sum` (W = 6a0+6a1+12a2), `rest_light_eigenvalue` | Exact additive Hamiltonian; light gap = E8Action `DetuningGap.lightGap` |
| Cubic restriction | `WilsonRoots.cubic_restriction` (`cubicRates` = (1/4, 1/4, 0)) | E8Action's cubic sine model is this Hamiltonian with the silent roots off, at reflected momentum; the fixed walk keeps the silent roots |
| Fixed bare walk | `FixedWalk.fixed_unique`: a0 = a1 = 1/12, a2 = sqrt(2)/12; W = m0 = 1+sqrt(2) | Under reversal, unit speed, leading light isotropy |
| Doublers | `FixedWalk.fixed_doublers_gapped`; `WilsonRoots.corner_gap` | Every nonzero corner gapped |
| Graded walls | `AlignedSpinLift.gradedDoubled`; `GradedWalls.cover_hamiltonian_covariant`, `graded_preserves_locking` | Generic algebra in E8Action `WallRest` |
| Light gap | E8Action `WallRest.light_eigenvalue`: m = sqrt(delta^2+1/4) - 1/2; m(m+1) = delta^2 | Detuning is an input |
| Directed hop is not a root member | `WallBridge.directed_not_root_member`, `odd_seed_stabilizer` | Blocks the directed-link instance |
| Within-wall coin family is zero | `CoinWall.within_walls_only_zero` | No moving packet from that placement |
| Scalar link | `LinkCrossing.no_scalar_repairs_directed_hop`, `domainwall_hop_map` | Common wall space; no scalar vertex defined by charges |
| Isotropy tests | `GenerationIndex.simultaneous_isotropy`, `light_jet_isotropy_iff` | Detuning free |

## How a record moves

Two Hamiltonians are in use. The admitted moving record is a mode of `RecordLabels.movingHamiltonian`. The electron's coin is a state of `WilsonRoots.hamiltonian`.

| Result | Lean | Scope |
| --- | --- | --- |
| Speeds of the moving record | `RecordMotion.speed_is_slope`, `speed_le`, `speeds_reached` | Exact. All speeds up to `√(1 + m²) − m`, and no more |
| What it counts | `RecordMotion.execution_clock` | Exact. The phase turns at the rate `E`, least at rest |
| Clock at a moving place | `RecordMotion.own_rate` | `m²/E` up to `κ⁴/2m`, long waves |
| Place | `RecordMotion.wave_everywhere`, `kept_is_one_wave` | Exact. A mode has no place, and a packet is not kept |
| A packet: slow, and with a place | `Packet.width_bound`, `sharp`, `slow_packet` | Exact. The width grows with time, and so does the distance. So the width stays below any chosen share of the distance. The place is read as `i d/dκ` |
| The clock of a slow packet | `Packet.clock_slow`, `packet_shift`, `light_speed` | Its phase runs slow by `v²/2`, as own time does. Against long waves without mass the shift is `1 + v + v²/2` |
| Motion and exchange | `RecordMotion.one_amplitude`, `record_shares`, `speed_is_lean` | `(ε/E)² + (m/E)² = 1` is the norm of one amplitude on two walls. The speed is the lean to one wall, up to `cos κ` |
| Spread of the velocity | `RecordWays.velocity_is_slope`, `record_spread` | Exact on the pair: the spread is `cos² κ · (m/E)²` |
| A wall is not a direction | `RecordWays.wall_hops_both` | Each wall hops to both sides |
| Current, count, phase | `RecordWays.wall_current`, `crossing_eq`, `crossing_blind`, `own_split`, `overlap_kept_iff` | The current is zero, a count of exchanges does not run slow, and the overlap can be read without disturbance only at rest |
| The pair in the walk | `RecordWays.walk_holds_record`, `lift_rest`, `walk_square`, `walk_mean`, `walk_differs` | Exact at a fixed detuning. In motion the detuning changes, and the spread is not the exchange |
| One state is no clock | `RelativeClock.phase_unseen`, `one_state_still` | No reading sees the phase of a whole state |
| Two masses, one momentum | `RelativeClock.mass_slope`, `mass_reading`, `mass_difference`, `near_masses` | `∂E/∂m = m/E`, the mean exchange. For two masses `(m + m')/(E + E')`, exact |
| No place needed | `RelativeClock.same_everywhere`, `compare_beats` | The phase between them is the same everywhere, and the comparison flag turns with it |
| Its cost | `RelativeClock.not_kept`, `drift`, `common_speed` | Two energies are not kept on one ray, and the two parts have two speeds |
| The pair of the walk | `RelativeClock.heavy_holds_record`, `pair_at_rest`, `pair_rate`, `pair_slow`, `pair_hidden`, `wall_shows`, `walk_rate` | Light and heavy differ by `1` at rest for each coin, less in motion. The weight of a wall shows it |
| Units of the coin | `ElectronAudit.coin_is_unit_step`, `tick_is_not_step` | Coin `1` is the lattice step `1`, and the tick as a step is `1/43` |
| Rest is safe against light | `ElectronAudit.no_light_decay` | The energy set free is less than the momentum |
| Fixed detuning | `ElectronAudit.flat_restores_doublers`, `speed_matches_iff`, `speed_needs_mass` | It brings back the wave at `π`. The speed of light asks for less, but not with the fixed rates |
| Speed on the root walk | `RecordMotion.walk_speed`, `walk_speed_massless` | `c² < 1` for each coin below the Wilson point |
| The electron's coin | `RecordMotion.electron_speed`, `electron_not_lowest`, `electron_clock` | `c² = (1 − 2√2)/9 < 0`. The state at rest is not the lowest |
| One tick for all | `RecordMotion.one_tick`, `record_tick` | Light at one hop and `1/43` of phase for each tick need the gap `1/43`, not the coin `1` |
| Hops in an update | `HopsPerUpdate.gap_is`, `unit_coin`, `one_hop`, `loss`, `fine` | The gap in hops is `1/(43 ρ)`, with `ρ` the hops of light in one update. The coin `1` is `ρ = 1/43`. For large `ρ` a record has the common speed. `ρ` is not derived, and it is smaller at a loaded place. What is measured asks for many hops ([E8Transitions](../E8Transitions/OVERVIEW.md)) |
| Fine lattice | `RecordMotion.speed_tendsto` | The speed of `√(p² + μ²)` in the limit |

## One timeline

| Result | Lean | Scope |
| --- | --- | --- |
| Slots and passes | `Timeline.passes_fit`, `passes_fit_with_reference`, `too_many` | If each root and the coin is registered, a refresh has room for one pass. A pass at each tick asks for 1075 of 43 |
| Pass and update | `PersistenceMechanics` `CompletedWord.round_word` | The clock goes 43 slots and the walk one update |
| Reach | `Timeline.pass_reach` | A pass moves at most 12 steps along an axis |
| Light and heavy | `Timeline.pair_on_tick`, `beat_per_refresh` | Exact on the ordered product: they differ by the argument, one radian for each refresh, for each coin |

Two readings of the pass are in the repo, and they are two operators. Numbers from `tools/serial_curvature.py`, at the coin `1`:

| | 43 passes, argument `1/43` (`RefreshCost`) | one pass, argument `1` (`TollBooking.ordered_count`) |
| --- | --- | --- |
| Registrations, if each factor is one | 1075 | 25 |
| Rest phase for each refresh | `0.9999` | `0.8612` |
| Light and heavy, for each refresh | `1` | `1` |
| `c²` on the axes | `−0.203` | `−0.54` to `−0.59` |
| Massless state | coin near `1 + √2`, `c²` near `0.999` | coin near `1.89` or `2.87`, `c²` near `0.1`, not the same in all directions |

## Reach and order of a pass

| Result | Lean | Scope |
| --- | --- | --- |
| A pass is not one hop | `PassReach.no_order_one_hop`, `tick_not_one_hop` | Each order, each axis, each coin, for the argument up to `1/2`. It includes the record tick `1/43`. The tick of E8 is a pulse with a soft edge (`E8Transitions.Reach.edge`), so this does not count the passes of a refresh |
| Why | `PassReach.one_hop_law` | A unitary product of reach one has a fixed first change with the momentum. The root rates give less |
| Stages | `PassReach.pair_merge`, `lines_in_order`, `stages_fit` | 20 stages are enough. Two such passes fit in a refresh and three do not |
| Rest | `RootOrder.rest_any_order` | The rest phase and the coin without mass do not depend on the order |
| Symmetry | `RootOrder.no_symmetric_order`, `swaps_are_clock_symmetries` | No order of the roots keeps the symmetry of space, for any start of the round |

| Different counts for one pass | Number |
| --- | --- |
| Factors | 24 roots and one coin |
| Stages of one hop | 11 to 20 (the 11 is numerical, `tools/pass_reach.py`) |
| Registrations | 25 if each factor is one. Not decided |
| Slots | 25 if registered. At least 11 if not |
| Passes in a refresh | 1 if registered. At most 3 by reach, 2 have a construction |

The order is supplied. It is the order of the table of roots. Over 200 random orders (numerical), `c²` on the axes:

| Passes in a refresh | Rest phase at the coin `1` | `c²` at the coin `1` | Coin without mass | `c²` there |
| --- | --- | --- | --- | --- |
| 43 | `0.9999` | `−0.2038` to `−0.2032` | `2.398` | `0.998` to `0.999` |
| 2 | `0.9608` | `−0.49` to `−0.21` | `2.093` | `0.47` to `0.79` |
| 1 | `0.8612` | `−0.83` to `−0.29` | `1.894` | `0.02` to `0.48` |

## The step of the forward ticks

| Result | Lean | Scope |
| --- | --- | --- |
| One sheet | `ForwardTicks.roots_even`, `one_twin_only` | Tick plus place is even on the root lattice. The wave with `π` in time and in each direction is the same wave. No other corner is |
| Stay | `ForwardTicks.still_ticks`, `still_internal`, `clock_vector_silent` | Up to the clock vector, one forward tick stays in place. It is a root of the internal D₄ and keeps the key. The clock vector takes no tick |
| Way back | `ForwardTicks.only_hops_return` | Two forward ticks end at the address of two opposite hops only if they are such hops. Two stays end elsewhere in the internal address |
| Six neighbours | `ForwardTicks.six_ticks` | The forward roots, once each |
| Wilson walk | `ForwardTicks.axis_line`, `end_not_null`, `no_family` | Its Hamiltonian is not the generator of a family of one-hop unitary steps from the identity |

| | Wilson walk (`WilsonRoots`, `FixedWalk`) | Forward step (E8Action `ForwardStep`) |
| --- | --- | --- |
| Roots in a tick | 24 and the stay | 6 forward |
| Unitary with one hop | no family | exact |
| Order of the roots | supplied | none |
| Wilson term | supplied, strength `(1 + 2√2)/3` | none supplied. The `β` part is fixed by unitarity |
| Massless waves | one, at a tuned coin | one, with no coin |
| Speed in hops for each tick | `1` asked | `1/√3` found |
| Electron curvature | negative at the coin `1` | positive for `0 < μ < π/2` |
| Mass | detuning of the coin, `1` | bridge angle `μ`, not derived. The stay tick is excluded as the bridge if the internal address is kept |

**The forward step is not the electron's.** It is a step for matter with no field: with links a forced hop keeps no bill (`E8Transitions.WhichHop.no_bill`), and the tick of E8 keeps one (`E8Action.MirrorTick.one_bill`). Its speed is not that of light either. No certified value reads it.

## The parts of the light and heavy clock

| Result | Lean | Scope |
| --- | --- | --- |
| Bounded distance | `ClockParts.near_forces_speed` | Free parts with a place need one speed |
| Common speeds | `ClockParts.common_range`, `two_momenta` | Exactly up to the limit of the heavy part, with two values of `sin² κ` for each |
| At one speed | `ClockParts.long_wave_clock` | `√(1 − v²)` for long waves. On the lattice it is less by about `7 v⁴/6` at gaps 1 and 2. On the walk at the electron's coin it starts as `1 − 1.75 v²` (numerical) |
| At one momentum | `ClockParts.common_momentum` | `1 − p²/(2g(g+1))` near rest, on the walk too: the detuning drops out |
| The reading | `ClockParts.no_passive_beat`, `wall_disturbs` | No reading that leaves the energy alone sees the clock |

## Typed modes and charge

Spin and walls act on spacetime Sites. Type and charge act on an independent
internal carrier factor. The generation key is a third factor.

| Result | Lean | Scope |
| --- | --- | --- |
| Factor construction | `TypedModes.onSites`, `liftInternal`, `clifford_internal_zero`, `mode_card` (192 labels per class chart) | Constructed mode space |
| Line additivity | `LineCount.independent_lines_add` | Lines that do not interact run under the Kronecker sum of their Hamiltonians; on the product of their modes the eigenvalue (so the phase per tick) is the sum. Interaction is the binding, priced as the interface overhead |
| Record labels (bridge (b)) | `RecordLabels.record_labels`, `lifted_mode`, `lifted_charge`, `charge_conserved`, `species_conserved`, `electron_label` | A E8Action record lifted as `A ⊗ 1` keeps its phase, carries its label's charge and conserves charge and species |
| Left label on full `Sites` | `RecordLabels.chiral_split`, `kinetic_keeps_left`, `flip_moves_left` | The left label is the charged-current projector `(1 - Gamma)/2` everywhere. The kinetic part keeps it; the `beta` part (detunings, wall hop) moves left to right. On the zero kernel the left label is wall 2 (`WallChiralCurrent.kernel_projector`), so wall 2 reads the left types |
| Scalar coupling on full `Sites` | `RecordLabels.massLink_scale`, `massLink_flips`, `massLink_moves_left`, `coupling`, `coupling_transport` | `massLink m = m · massLink 1`; it flips chirality and moves left to right everywhere; the coupling is `phi` times the inter-wall hop, and transporting the left doublet by `U` is transporting `phi` by `U`. The strength is the row (ParticleConstants) |
| Record reversal | `RecordLabels.reversal_hw`, `reversal_update`, `reversed_rest_mode`, `reversed_record_phase` | The graded reversal maps `Hw a b` to `-Hw b a`: the update at `tau` goes to the wall-exchanged update at `-tau`. The rest record goes to energy `-E`, phase `exp(+iE tau)`. The wall family's rest rate is the Wilson scalar `W`, the scalar part of the detuning `W - m0` (`wall_rate_is_detuning`) |
| Toll on refresh labels | `VertexTicks.tick_frequency`, `record_toll`, `service_card`, `target_card` | Each service is booked once per refresh, so the leg frequency is `1/32` for every labelling. With legs = active-tick services, orientation = input/output address, target = axis × tick cell, `tollTerm` is the keeping probability times the non-aliased fraction. From the update: the refresh reverses every port, so the record's valid returns are a reference and its reversal (`valid_returns_eq`, `toll_from_update`); Protocol is one successor among the `167` residual cells (`record_protocol`) |
| Charge and species conserved | `operator_preserves_charge_and_species`, `controlled_commutes` | Per-type carrier data allowed |
| Economy zero modes | `zeroMode_charge_and_type`, `charge_table` (u 2/3, d -1/3, nu 0, e -1) | Under `SameIncidence`, `EconomyPerType` |
| Raw carrier readout | `SectorCharge.full_carrier_table`, `reserved_axis_table` | Coordinate identities |

## Phase units, lines and the mass unit

One event is one radian of rest phase per refresh (Delta ticks). A classical
reversal is not one radian (`WallRestPhase.one_turn_to_phase`: pi per turn).

| Result | Lean | Limit |
| --- | --- | --- |
| Line maximum | `LineCount.line_maximum_in_events`: pi*Delta per refresh | Not a physical line state |
| Lines needed | `LineCount.sector_needs_lines`: n >= ceil(m/(pi*Delta)) | Additivity is an explicit hypothesis |
| Update inventory | 24 roots and 12 geometric lines per D4 sector; 64 roots per nonzero key | Not phase-carrying lines |
| One currency | E8Action `MassCurrency.energy_events`; `OccupancyCost.massEvents` | Branch and tick identification |
| First-generation zero | `TypedModes.charged_lepton_currency_tension` | Needs a next-order correction |

The F1/F2 mass-unit fork is resolved in ParticleAction by Rule 1 partitioning
(`SectorCapacity`); the electron is the unit and the Margin floor
(`UnitSubsumption`).

## Six pillars of the automaton

`AutomatonRequirements` applies Paper I §4 to the aligned root walk.
Each bound specifies the distinctions being preserved. The sector records below
have their own requirements. The 43-slot E8 refresh supplies an external
deadline only when a whole walk must finish in one refresh.

**Paper I hardware.** `hardware` connects the coordinate chart
(`ClockAxis.roots_match`, all 24 D₄ roots) and the spin fibre
(`ConcreteFermion.Sites`, two complex four-vectors, real dimension ν).
Two such widths equal the cardinality N of the existing
`SubstrateSchedule.Service`. This dimension check gives no preferred
identification of wall, chirality and service direction.
Indeed `ConfinedAxialCurrent.slice_not_chirality` separates the slice
sign from the chiral operator on the full space. The internal
carrier labels are the three eight-element classes. A sector services
two at a time (`carrier_addresses`, `class_card`, `carrier_overflow`).
`GenerationEncoding` already distinguishes a tagged mode from a bare carrier.

**Addresses versus states.** `phase_orbit` isolates a diagonal coin with
one component turning by 2π/n and an unchanged opposite component.
A record with the turning component occupied needs at least n distinct
decoded states for exact agreement. Taking n = N + 1 rules out even an
arbitrary update on Service (`service_obstruction`). Taking larger n
also defeats any fixed larger bound, including a fixed binary register.
This tests the entire allowed family via its zero-hop subcase. It does
not exclude a finite orbit for a selected transporting walk. If both
components are occupied the rotating phase is relative.

| Requirement | Pillar | Invariant and elimination | Remaining choice |
| --- | --- | --- | --- |
| Causality | Toll | `TollBooking.ordered_count` gives 25 registrations per ordered refresh, 12 roots per direction and one coin. Four separate axis visits leave three other addresses. | Which operations draw a charge belongs to the cost calculation. |
| Causality | Governor | `serial_candidates` forces one distinguishable payload per time slot. | Operations inside a service are not counted as additional payloads. |
| Conservation | Map | `same_orbit_iff`, `map_bound` and `direction_iff` give three orbit tags and a minimum of 12 reusable auxiliary labels for a lossless direction code (fibres 6/6/12). | Distinguish a directional input from a coherent sum. No extra history register follows. |
| Conservation | Protocol | `protocol` proves bijectivity by the adjoint and commutation with every generation projector on even tori. A merging update fails injectivity. | The ordered product is reversible too. Requiring the same word at negative time adds ordered_reverse_iff. |
| Finiteness | Capacity | N = 32 service addresses. `service_bits` gives exactly five bits per address. `address_bits` distinguishes spin labels from directions. | Service labels count hardware, not all possible amplitudes. |
| Finiteness | Margin | `service_return` specializes `bounded_return` to a permutation of addresses, giving period ≤ N for each address. | This is a recurrence bound. Paper I’s embedding load counts intrinsic information and two coordinate locations. This recurrence result makes no claim about a spectral gap. |

**Time alone identifies the payload.** Paper I §4 counts independent orthogonal
payload states. The timeline projection must be injective even after discarding
lane labels. Thus `barrier_width` describes a relaxation excluded for distinct
payloads. With one registration per occurrence and a one-refresh deadline,
`serial_iff` and `serial_candidates` leave only the ordered candidate among
these two words. Its minimum serial workload is 25 slots, one payload per
slot. Paper I's temporal container is still Δ.

**Toll booking.** The architecture counts one ordered word per refresh
and separate reference services. The 25 registrations occupy existing
active addresses (`service_budget`). They are never added to the 32.
`TollBooking.ordered_count` proves the count for every placement in the
28-address complement. It requires no preferred injection. A realization
of a particular matrix product is a different question.

`traffic` gives 16 addresses per direction. Forward and backward supply
six roots each. Splitting the silent antipodes adds six on each side
(`orientation_exists`, `paired_halves`). A clock symmetry exchanges each
silent pair, so any invariant weight agrees on the two members
(`silent_obstruction`). The direction choice drops out of the count.
`coin_freedom` establishes equal counts for all allowed coin positions,
without asserting that the clock group acts transitively on them.

**One relative direction bit.** Paper I §5 assigns input and output
locally. Only sector A carries the effective time axis. The coordinate
roots (`D4Gauge`) and the sector decomposition do not orient sector B's
local zero with respect to A's. The bare `ChannelSymmetry.gen 9` swaps
sectors without changing the carrier. Requiring it to preserve the traffic
label forces shared naming (`swap_test`). After clock selection,
`ClockSymmetry.fullGroup` preserves each sector. It imposes no such
comparison. The parity action in `WallExchange` also changes momentum
and is not a relabelling of these service indices.

Fix A's vector direction as zero. Both choices exist (`both_names`).
With the four signed axis visits of `VectorChart.least_hop_support`,
`directional_residue` gives the following exhaustive counts.

| Naming | Roots | Axis | Coin | Unassigned |
|---|---|---|---|---|
| Shared | 12 + 12 | 4 + 0 | side 1 | 0 + 3 |
| Opposite | 12 + 12 | 2 + 2 | either | 1 on coin side, 2 opposite |

**Pilot and cell.** Paper V §4 locks one vacancy per 16-channel packet
under its synchronization reading. Paper III §4B counts that flux reference
among the sixteen payloads. The unique gauge singlet is index 15 (zero-based),
a right-role channel with no base protocol. `TollBooking.pilot` retains its
hypercharge job under `TableConsequences.sterile_included`. The cheaper
colour-preserving reserved cell has type L. Neither ledger duplicates the
packet per direction. In the base internal vector chart the sterile coordinate
already occupies the positive axis key (`ChannelVectors.sterile_booked` in
ParticleAction). Charging a separate tone visit at that same key would
double count it. A distinct recurring lock operation would need its own
synchronization requirement and address.

`both_words` shows why reversibility alone cannot select the shorter word.
At rest `SpinRootFamily.wall_rest_coin` reduces both half-passes to the
same rotation A. `fuse_iff` shows that moving the coin to the end gives
the same product exactly when it commutes with A. Identity passes this test.
`slice_blocks_fusion` supplies a unitary counterexample at a quarter turn.
Thus Economy can prefer 25 over 49 equal-price occurrences only for an
equivalent task. Even agreement at rest leaves nonzero momentum to check.
The one-refresh condition compares candidate words. It does not prove
that the ordered update implements the existing symmetric product.

**Where the coin acts.** `SplitUpdate.onsite` and `SpinRootFamily.walk`
apply identity on positions and Q on spin and wall. In the typed lift
`coin_sector` gives Q ⊗ I on generation and internal carrier spectators.
A pure internal operation commutes with lifted hops by `TypedModes.lift_commutes`.
Paper I’s orthogonal A/B split and `OrthogonalExchange` concern operations
with zero pairing. The spin coin has no such assignment. For every mass
parameter `onsite_not_internal` proves the Wilson on-site generator fails
to commute with each rest root generator. This does not prescribe how to
exponentiate it. `RootFermion.root_wall_block` concerns the Hamiltonian.

**Which inverse?** PM Conservation and Causality give a bijection. With
Q(t)† = Q(−t), `AlignedWalk.tick_reverse` gives the stronger same-word
negative-time identity for the palindrome. `ordered_reverse_iff` tests
the extra intertwining needed for the ordered product.
`ordered_counterexample` uses the self-adjoint chiral involution and a
Wilson rest rotation. The ordered product is unitary but fails that identity.
This test is distinct from an antiunitary T symmetry. None of these
conditions singles out a unique factorization. Away from rest, even a
commuting coin leaves the reversed hop order to check.

**Discrete generators and coherent sums.** `CarrierWeyl.intertwining`
realizes β on the odd coordinate contrasts by a simple-reflection word.
On two copies, `coherent_rest_factor` realizes a rest pulse by the sum
cos(a) I + i sin(a) P with P the doubled lookup. These copies encode
spin. They do not act on the spectator carrier. `RegisterPrograms`
permits coherent sums. `RootMaintenance` certifies permutation words for repair.

**The rates are derived.** On the light branch saturating PM-2's
Kinematic Ceiling, speed is one. Together with reversal and leading light
isotropy, `FixedWalk.fixed_unique` fixes the three rates to
(1/12, 1/12, √2/12). Thus the ordered angles at duration t are t/12,
t/12 and √2 t/12. Symmetric half-pulses use half these angles.
The ceiling alone bounds speed. Saturation specifies the light branch.
For nonzero t a common period would force the silent-to-forward ratio
to be rational. `ordered_factors_outside` takes the kinetic conditions
directly and applies `periodic_factors_outside` at twice the duration.
The finite-group obstruction is a consequence of the derived coefficients
on every nonempty periodic grid, independent of the coin.
The obstruction concerns individual factors. A whole word can cancel.
It leaves open a representation by coherent sums for the full walk.

**Scope of the counts.** The three spatial factors and on-site coin
(`AlignedAmplitude`), ten aligned placements (`ClockSymmetry`), three
generation keys (`GenerationClock`) and two walls (`RootFermion`) describe
different objects. In particular `fixed_no_doubler` bounds a fixed walk by
a multiple of squared momentum, which vanishes at the origin. This does
not determine a code margin. The three orbit tags classify directions,
whereas generation projectors classify states.

Complex amplitudes can describe transitions
without each vector being a distinct record. If a continuum of records
survives, `no_continuum` excludes every real configuration cost by
covering the records with countably many finite sublevels. For a finite
set of amplitude records, `closed_register` proves forward closure alone
suffices to restrict a unitary to a PM permutation, at any configuration
price. `closed_step` gives exact agreement with the walk. An empty set
or the zero vector would satisfy closure vacuously or trivially. The
code must also represent the required distinct inputs.

**Architecture and sampling** (`AutomatonRequirements`). The 12 + 12 roots and one coin
cannot replace the 16 + 16 services under port reversal (`word_not_closed`).
Uniform roots give silent probability 1/2 and uniform orbit tags give 1/3
(`silent_trials`). The reversible 3 × 12 code uses 2/3 of its cells
(`code_occupancy`). None of these frequencies by itself counts a failed
record. The three spare service addresses carry no inferred price.
The mode readings are independent of direction numbering.

A calibrated through current on every root would cost 24α before the
coin (`SectorToll.calibrated_roots`). Every orbit also permits direct routing at
the reference key (`AutomatonRequirements.direct_at_reference`). Clock symmetry alone leaves
the three weights of `orbit_bill`. None of these schedule prices enters
the eigenmode booking.

## Set 2: the unit record

E8Substrate prices a vacuum cell at α⁻¹ events
(`OccupancyCost.cost_oneCell_eq_inverse_coupling`). ParticleSubstrate
carries a mode on a line of capacity πΔ events. ParticleConstants
specializes records to rows. These readings share the event unit.
The cell price is not a surcharge on the line.

The [Tier Ladder](../ParticleConstants/OVERVIEW.md#tier-ladder) owns
the price through `RowTemplate.row_e`. At tier zero A holds the unit,
B has no colour payload and C has no active interface terms.
The table separates execution readings from prices. Every higher
tier uses the same `RowTemplate.row` switches and `Coefficients` entries.

| Pillar | Unit execution or architecture | Tier-zero price and Tier Ladder source |
|---|---|---|
| Capacity | πΔ available on one line. Rest demand Δθ. | 1 held event at θ = 1/Δ. `Coefficients.capacity_reference` gives the ceiling, `leptonProvision 0` the provision. |
| Margin | `SectorDisturbance.site_envelope` gives W < ½ in site units under unit gain. | Floor included in 1 by `UnitSubsumption.ElectronIsMarginFloor`. No extra `margin P` at tier zero. |
| Map | `booking_identifies_energy` reads the phase from normalized Toll. `VectorChart.axis_card` and `reserved_bill` give four reference reads at zero read cost. | 0 extra. No B payload or C boundary credit. |
| Protocol | `SectorPillarsCPG.free_misses` tests the Wilson pair without exchange. `NetCost.vacuum_ledger_value` counts offers removed relative to that baseline. | 0. No tier-zero holonomy or carried return saving. |
| Toll | `serial_record` gives Δ sin²(θ/2) registrations per unit squared norm. `SectorToll.calibrated_roots` prices conditional transport at 24α. | 0 interface legs billed. The tier switch disables the candidate leg count in `eSwitches`. |
| Governor | `AutomatonRequirements.corner_offers` counts seven nonorigin corners. `FixedWalk.fixed_doublers_gapped` supplies the spectral filter. | 0 at minimal provision by `Coefficients.governor_price_reference`. No carried suppression. |

**Phase billing.** With one visit per tick at price θ, the work debt
is tπ minus trace reserve minus tθ already paid. `priced_visits` shows
that it vanishes and applies `Cycle.priced_phase`. Raw reserve grows
when θ < π (`raw_reserve_fails`). Comparison flags measure a different
quantity and are never added to this bill.

**Agreement with the unit.** `ParticleConstants.RowRecord.serial_unit_iff`
compares the actual reserve after Δ serial ticks at zero momentum with
the line coefficient. The difference is the electron row exactly when
θ = 1/Δ. Thus the line ceiling is `capacityTerm baseline`, the unit
consumes one event and leaves πΔ − 1. The floor lives in that one event.
The theorem tests a supplied ray. Finding a coin and occupied coherent
ray that realize this phase is a spectral question. It leaves the
Tier Ladder price unchanged.

**Electron coin.** `ElectronCoin.electron_state`: with on-site coin 1 the light mode of the walk at
rest has energy exactly 1, one radian per refresh. The coin cancels the twelve clock roots
(`clock_roots_unit`) and leaves the silent roots, √2. Premise: the coin is 1 (SCOPE, Serial realization
of the electron).

**The electron on the twelve silent roots.** `SilentElectron`: with no coin the wave at rest has the bill 1 at the price `√2/12` (`rest_unit`), but a wave with `π/2` along each axis costs nothing (`zero_wave`). So the twelve need a coin. With `2√2` the bill at rest is 1 as well (`mirror_unit`), and the rest wave is the lowest near it (`mirror_rises`).

**Total inversion (CPT).** `Inversion.total_inversion`: chirality, inverted sites and reversed links turn
the walk into itself run backwards, in every gauge field and for couplings that act on one wall only.
The inversion is four root reflections (`four_roots`).

**Exact automaton record.** `RefreshCost.serialTick` applies the
24 full-angle factors in the order product and the on-site coin.
`serial_unitary` proves unitarity. Supply an occupied eigenvector with
eigenvalue exp(−iθ), 0 < θ ≤ π, and a coherent Protocol reading.
With Δ = 43 and τ = 1/Δ, E = Δθ. `exact_orbit` transports
`ModeRecord` by equality on this ray at every iterate, using E times
identity only as a witness on the ray. `serial_record` gives the
actual trace, six pillars and booking. Unitarity alone does not select
an occupied eigenphase or its two-component Protocol. The stationary
and opposite phase branches are outside this positive-demand statement.

**Wilson comparison.** Put d = fixedWilsonPoint − m₀. At zero
momentum the two Wilson walls have equal detuning. On the even spin
slice the generator is `MovingRecord.recordGenerator (1/2) d` minus
half the identity (`RefreshCost.rest_slice`). This common shift leaves
the relative phase locked. The light energy is E = √(d² + ¼) − ½
(`aligned_light`). For d ≠ 0 and E ≤ πΔ, `aligned_record` instantiates
`ModeRecord.modeRecord_six_pillars`. At resonance E = 0 and the
positive-demand hypothesis fails. This family does not select m₀.

The serial and symmetric products have separate continuum estimates
(`RootTick.serial_tick_exp` and `root_tick_exp`). Neither estimate
selects a finite-product eigenvector.

## Sector pillars

`PersistenceMechanics.PillarNecessity.six_necessary` applies within its robust
model class. The record's six pillars are theorems of its execution (E8Action `Execution`, ParticleConstants `RowRecord`); `SectorPillars` keeps the label facts and the gauge-Map screen.
No physical instance is asserted.

| Pillar | Mechanism | Lean | Status |
| --- | --- | --- | --- |
| Capacity | Rest-phase demand <= pi*Delta per line | `SectorPillarsCPG.capacity_is_generic`, `excess_needs_lines` | Derived budget; occupied lines open |
| Protocol | Unitary locking of both wall components | E8Action `RestProtocol.restProtocol_coherent`, `nonzero_energy_both_walls`, `noHop_unlocks` | Closed at rest (`rest_record_persists`); `single_wall_reference_counterexample` at zero energy |
| Governor | Unit norm gain; restricted crossings; gapped doublers | E8Action `RestProtocol.split_update_governor`, `restRecord`; `FixedWalk.fixed_doublers_gapped` | Feedback read as the amplitude norm |
| Toll | Registered tick duration; alpha per node leg | `SectorToll.duration_floor`, `registered_not_zeno`, `calibrated_leg_price`; `PersistenceMechanics.TickRegistration` | Registration settled: distinct (type, landing) steps per tick |
| Map | Record correction toward the reference | `ColourMap.physical_map_necessary`, `no_signal_not_persistent`, `vacuum_reference_not_persistent`, `lone_colour_not_persistent` | No partner, no gauge-invariant colour readout, no Map; the drift is `UncorrectedWander`'s; `stabilizer_not_readout_blind` |
| Margin | Energy release to a cheaper final; an open channel leaves no room | Decay `SectorStability`, `MuonTransition.open_channel_not_persists`; E8Action `HandoffUpdate.Split.open_channel_drains` | Record thresholds from ParticleAction `CatalogueSelection` |

Typed enumeration (spin suppressed): 96 raw labels, 90 after gauge Map, 45 with
the optional vacuum lock (`screen_counts`). Survivors are records with executions, not screen
completions; isolated colour is excluded by ParticleAction `ColourConfinement.isolated_colour_records`.

### Clock-row accounting

Under the requirement table, `SubstrateSchedule.clock_account` restores the weak
clock resource once on the canonical minimum schedule. Its weight counts all 43
phase addresses. `ClockSites.directed_frame` identifies the grid successor with the receiver on every forward tick. By `refresh_counts`, 32 phases carry channel services
and 11 are channel-idle, for any choice of phase origin. These counts partition a
single period. The spatial row weight 129 belongs to the hypercharge frame ledger.
The table is needed because `ReferenceMaintenanceLedger.alternative_same_total`
permits another assignment at the same total cost.

### Reference record

**Closed, on the torus as well as the open lattice.** The reference is restored
at every scheduled visit by exchanging the two arriving streams. The
site needs no additional persistent register. The clock labels repeat
after Δ = 43 ticks while the records continue along the lattice.

Paper I requires the substrate to be a torus (bounded and closed), so every backward orbit
returns (`RecordSupply.ring_returns`, `HomogeneousRouting.torus_returns`) and exact restoration
forever needs an infinite domain (`HomogeneousRouting.forever_needs_infinite`). PM does not ask for
exactness forever; it asks for viability. The update only moves values
(`RecordSupply.run_preserves`): after the first loop the returning records are earlier live values,
each within the disturbance bound `W`, and the swap replaces rather than adds them. So the reference
is exact for one orbit and stays within `W ≤ R` at every tick after it. That is Margin
(`MinimumMargin`, closed radius), and `same_response_iff` already gives `W = R`.

| Former question | Result |
|---|---|
| Period and workload | `ClockSites.scheduled_repairs` gives four booked slots in each refresh and the restored value after every one. The trigger is the coupling swap on arrival. It also operates on other arrivals. Four bookings do not entail four nonzero errors or extra fees. |
| Controller | `ClockSites.gauge_stream_repair` identifies the embedded gauge update with the two-stream step. Its live output is `referenceDoublet`, its observed displacement is zero and its departing record is the full incoming live doublet. |
| Endpoints | `RecordLabels.lepton_channels`, `booking_iff_unique` and `channel_visit_iff` match table positions 13–16 to ν_L, e_L, e_R and ν_R once each. `sterile_visit` includes the weak-fixed label. There is no fifth slot. `VectorChart.reserved_bill` gives zero additional read cost. |
| Robust margin | `GaugeWalkBudget.exact` and `CoherentBudget.exact` cover every displacement. `ReservedRecord.free_radius` leaves the scalar radius unread at fixed clock and unit gain. The site window and the electron's included Margin floor remain as in set 2. |

**What repair holds.** The local swap in `ClockSites.gauge_stream_repair`
holds the live reference fixed. The arriving distinction leaves on the record
stream (`RecordSupply.disturbance_exported`). A function of the restored live
field alone therefore cannot recover both neutral offsets (ParticleAction
`NeutralCarriers.repaired_live_cannot_read`). A comparison can still access
an arrival or an exported record. Repair alone specifies no such read.

The channel role and outer wall use different coordinates. On the vacuum
kernel screen (`SectorPillars.lock_is_kernel`), the active neutral role maps
to the second wall at every key. ParticleAction `neutral_wall_iff` and
`coupled_promotion` distinguish wall support from route incidence. Class 2
starts on the coupled wall and has one leg as a transfer. This does not
specify incident traffic from a comparison.

PM-3 §2 budgets the interface of supplied parts. PM-5 Decay §4 reserves
the sterile slot. Neither rule adds an arriving packet to the held parts.
`NodeLaws.withReference` preserves the host interface. Even at fixed
transmission α, the same parts and binding admit zero or positive drive
with sufficient fixed reserve (`NodeLaws.reference_drive_free`). This is
a test of the interface ledger, not two implementations of neutral repair.
`SectorToll.calibrated_leg_price` still applies to a driven calibrated leg.

**Preparation and renewal.** `NativeReferenceBackground.stationary_iff`
on the connected finite clock admits a common doublet. The bridge uses
`referenceField referenceDoublet` for this chart and lifts its backward
labels through `ClockSites.site`. Stationarity alone leaves the common
value free. The forward field may be arbitrary. At a single site z
the live arrival comes from z − f and the record from z + f, where
the clock reading of f is one. As in `lattice_receiver_supply`, the
translation never returns. The payload-generic `RecordSupply.lattice_forever`
uses `open_orbit_forever` and `clean_supply` for these complex doublets.
`disturbance_exported` traces the other output. A closed ring would
return the disturbance (`ring_returns`).

**Why the swap matters.** `ReferenceAnchor.reference_charges` and
`electron_unique_charged_reference` identify the charged unit partner.
`VevHandoff.reference_length` counts one factor repair. The unit phase
alone preserves a charged error under a fixed linear readout
(`ReservedRecord.occupied_error_persists`). The stream carries a full
doublet, consistent with `no_right_copy` and `single_tone_insufficient`.
The right singlets and the sterile tone need not store a second copy.
`ReservedRecord.closed_readout_zero` and `routed_response` distinguish
closed reuse from open renewal. The normalized repair gain trace three
(`ReferenceRestoration.finite_restore_trace`) imposes no clipping rule.

## Sector response and disturbances

| Result | Lean | Limit |
| --- | --- | --- |
| No disturbance case | `OperationalClock.no_disturbance` | Idle rate zero allowed |
| Key transfers in root words | `SectorDisturbance.root_key_changes_zero` (0, 0, 0) | Not a count of state changes |
| State changes at every key | `key_conservation_not_state_invariance` | Key projector commutation is not state invariance |
| Background events per refresh | Undefined | Occupied state, interaction and schedule not supplied |


**Uncorrected colour.** `ColourMap.colour_step` implements a relative phase increment by a determinant-one diagonal rotation. `drifting` constructs a `ReferenceRecord` over any base reserve, clock and feedback. The two sign flips force an invariant linear probe to vanish. Under the Colour disturbance contract (SCOPE), `drift_fails` proves escape even for periodic viability. A compact angle need only enter the excluded arc.

`RequirementRows` aligns spatial and colour row labels. The two actions
remain separate. `TypedModes.root_has_no_internal_step` applies to silent
roots too. The lift of a relative external pulse acts as A ⊗ I.
`ColourMap.spectator_excludes_drift` proves this cannot advance a
faithfully encoded colour vector by any irrational turn on a live
product state. The irrational rate ratio belongs to the external
rotation. The internal disturbance still needs an acting operator.

## Static walls and reversal

| Result | Lean | Scope |
| --- | --- | --- |
| One static wall | `WallRestPhase.one_spectrum`: 86-cycle; lowest nonzero phase pi per Delta ticks | Zero mode remains |
| Two static walls | `two_wall_spectrum`; `phase_workload_width`: period phase x width >= pi*Delta | Walls are inputs |
| Reversal at rest | `RestReversal.rest_reversal_both_beta`, `rest_reversal_both_outer` | Both beta and both outer components |
| Zero phase vs rates | `cancellation_counterexample`, `zero_rates_no_transport` | Zero phase does not force zero rates |

**Holding directions.** ParticleConstants `LightPair.closed_stream_bill` applies the coherent `StreamBinding` reversal. Any nonempty fixed set closed under refresh contains both directions and costs 2π at `streamPrice`. A single moving direction needs the parity tracking in `tracked_direction`.

## Node registration, records and decay

These APIs state node processing with explicit inputs. They supply no particle
mass and no amplitude generator.

| Module family | Certifies | Input or open link |
| --- | --- | --- |
| `RingReceiver`, `LocalController` | Reversible streams, guarded operations (exact enumeration with orbit multiplicity: `tools/ring_receiver_check.py`) | Readout and record interpretation |
| `Interface`, `Components`, `Values` | Conditional exports, packet banks | Register ownership |
| `HandoffAdmittance`, `TwoSiteHandoff`, `OpenHandoff`, `OpenReferenceFlow` | Handoff and reference transfer identities | Source preparation, renewal |
| `RootClockCalibration`, `ClockedRootTrials` | Pulse and trial calibration | Supplied pulses |
| `BoundaryErasure`, `RecordSupply`, `OddReferenceSource` | Disposal, reference supply, seeds | Gross renewal |
| `RefreshSchedule` | Shared-job accounting | Node work; state identification |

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

## Ownership: ParticleSubstrate versus E8Action

| ParticleSubstrate module | E8Action owner | ParticleSubstrate keeps |
| --- | --- | --- |
| `WallRestPhase` | `CyclicSpectrum`, `TwoStreamDispersion.flip` | The 43-clock marked walk and workload comparisons; `coherent_held_const` (a refresh-reversed direction is not held: one value on both), `no_marker_direction_held` |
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
| Light-spectrum carrier ratio as Margin radius | Wrong identification | ParticleTransitions `SectorStability` owns Margin |

See [TODO](TODO.md) for open work and [SCOPE](../../SCOPE.md#named-premises) for premises.


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Clock/key actions, aligned geometry, key-preserving walk and indexed mode placement | GenerationKeys; E8Action.GenerationEncoding/Walls; generic wall algebra | ParticleAction generation identity; ParticleAction.MassHop geometry and ParticleConstants.MassHop pricing; ParticleTransfer transport | Check GenerationClock/GenerationIndex, then the ParticleAction pairing bridge. A silent count is not a mass or family. |

The light-spectrum / carrier-ratio mass route (E8Action `LightSpectrum`, `CarrierRatio`,
ParticleConstants `SharedFlip`) was retired 2026-12-17; masses are ParticleConstants rows. ParticleSubstrate keeps its
geometry and clock instances, with imports from the canonical owners.

## Named implementation premises

Required for resolving primitive timing inside a net update.

- Construct SubstrateSchedule's primitive slot/root-factor map. The substrate record tick's
  duration is known; the physical implementation of internal root factors and its timing are
  not. A serial 48-factor inventory and a parallel implementation need separate admission.

## Premise audit

A = PM rule or definition, B = proved substrate result, D = comparison convention (moved to SCOPE "Outside comparisons"), E = open choice. Numbers are SCOPE lines at baseline `97c61b17`. Each library keeps its own rows; open (E) rows are also in its TODO.
Summary and the recurring question: [E8Constants OVERVIEW](../E8Constants/OVERVIEW.md#premise-audit).

| SCOPE | Group and subject | Class | Evidence and remaining choice |
|---|---|---|---|
| 45 | Units · independent lines | E | `LineCount.sector_needs_lines` assumes additive unwrapped phases. A product phase fixes a sum only modulo a turn. |
| 54 | Clock · weight symmetry | A | Closure on the actual clock stabilizer, `ClockTickWeights`. A symmetry moving the reading needs an extra invariance hypothesis. |
| 66 | Execution · machine parameters | E | `ParticleSubstrate.Interface` takes a workload, detector and tariff. Distinct workloads on the same graph need not have equal price. |
| 73 | Execution · sector period | B | `ClockSites.scheduled_repairs` locates the four scheduled arrivals in every refresh. |
| 74 | Execution · controller | B | `ClockSites.gauge_stream_repair` couples the prepared backward stream at one site and exports the disturbance. |
| 75 | Execution · signed visits | B | `RecordLabels.channel_visit_iff` and `sterile_visit` give all four slots. Independent errors are unnecessary. |
| 79 | Execution · robust margin | B | `ReservedRecord.free_radius` and `GaugeWalkBudget.exact` dissolve the unread absolute scale. |
| 101 | Units · electron comparison | D | `TypedModes.charged_lepton_currency_tension` excludes a first-order unit phase. The observed anchor is separate from a correction theorem. |
