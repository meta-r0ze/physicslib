# E8Transitions — overview

Units: `8πG = 1`. `a` is the length factor, `H = a'/a` is the growth rate, `n = ln a`.

## What comes from PM and what comes from the lattice

| Question | Answer | Where it is proved | Uses |
| --- | --- | --- | --- |
| Can a history go on without repeating? | Only by growing without bound, in both directions of time | `PersistenceMechanics.Growth.repeat_or_grow`, `both_ends` | The three requirements only |
| Can a growing world obey PM? | Yes, with one direction bit | `PersistenceMechanics.Turning` | The three requirements only |
| Who wins as it grows? | The part that thins slowest | `PersistenceMechanics.Selection`, `Shares.slowest_wins` | PM selection, and three space directions |
| What does growth do to space? | The expansion law | `E8Action.CountedEvents`, `Growth.expansion_law` | Closure, and four directions |
| How does space grow? | By new sites. Empty space does not stretch | `Fill.empty_unit`, `Insert` | The count, and unit speed for unloaded light |

PM is the root. It says that growth is possible and what it must respect. The lattice says what growth looks like.

## The six pillars of growth

A growing system persists and has the six roles, if its region may grow with it (`Turning.persists`, `six_roles`).

| Requirement | Pillar | In a growing substrate | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | The number of sites. It must grow: every fixed region is left (`Turning.leaves`) | Proved |
| Finiteness | Margin | A reserve `R` against disturbances `W` needs the rate `W/R`. In empty space `W = 0`, so it adds no sites (`NewSite.empty_margin`) | Done for empty space. Under load `W` and `R` are open |
| Conservation | Map | Old sites keep their state. A new site starts at the reference (`Insert.old_sites_keep`) | Proved. The reference start is a reading |
| Conservation | Protocol | Each site knows only itself. A new node starts a zipper: a flaw that moves one site per tick and leaves whole lattice behind it. No bounded repair can remove it | `Protocol.local_obstruction`, `one_on_ray`, `Zipper.zip_run`. The reduction from unlabelled links is in the module header |
| Causality | Governor | `Turning.turn` supplies one sufficient direction register | `Insert.bare_escape` also permits direction encoded in size |
| Causality | Toll | The zipper runs free in empty space. All of its cost is at the start and at the healing, and the two are the same step seen in the two directions of time | `ZipperToll.free_in_empty`, `back_is_forward`. The number of events in one start, and how often a start is offered, are open |

## From survival to a growth rate

- `HazardForm` obtains exponential survival under common cost and multiplicative exposure.
  `TollAmplitude.unflagged_scale` calibrates the branch with no registered comparison.
  `DecayChannel` also needs channel factors. A successful write needs its own outcome law.
- `NewSite.share_iff_equal_prior` gives exactly when the two-history survivor share is
  1/(1+exp S). `share_pos` is conditional on offering both alternatives. `toll_of_share`
  inverts only that model. A survivor distribution alone supplies no repeated trials.
- `NewSite.prior_shifts_cost` absorbs unequal priors into the cost: `S` becomes `S − log (p₁/p₀)`. `no_offer`: with no offer
  there is no share at any cost. So the open question is whether a site write is offered at all, and how often.
- `NewSite.exposure_gap` distinguishes one trial per root update from one per refresh.
  `Insert.side_insert` doubles every side together. In three dimensions the volume
  multiplier is eight, so its yield differs from a single local addition.
- `NewSite.discrete_gap` separates fractional growth over one interval from instantaneous
  growth. `toll_gives_rate` assumes the volume derivative. If it holds throughout,
  `rate_small` bounds Λ at zero load.
- `Insert.bare_involutive` forces recurrence within two steps on the exact bare
  stay/insert/undo graph. `bare_escape` gives a reversible trajectory of empty boxes
  growing forever using side parity on a different graph. Neither proof assumes
  probabilistic detailed balance.

## Alike at every site

| Result | Theorem | Meaning |
| --- | --- | --- |
| Alike stays alike | `Alike.alike_stays` | An update that is the same everywhere keeps a state that is the same everywhere. |
| One clock, one length | `Alike.alike_form` | Lattice steps, flips and swaps leave one clock factor, one length factor and nothing off the diagonal. |

## Growth

| Result | Theorem | Meaning |
| --- | --- | --- |
| Curvature of growth | `Growth.einstein_growing` | A flat space stretched by `a` has `G⁰₀ = −3H²` and `Gⁱᵢ = −(2a''/a + H²)`. |
| Rule for the rate | `Growth.traceFree_growing` | Counted events fix only the change of the rate: `H' = −(ρ + p)/2`. |
| Expansion law | `Growth.expansion_law` | With a conserved load, `3H² = ρ + Λ`. `Λ` is one constant for all time. |
| Price of the vacuum | `Growth.vacuum_price_drops` | A constant price per cell drops out of the rule. It cannot set `Λ`. |
| Empty substrate | `Growth.empty_rate` | With no load the rate does not change. |
| Speeding up | `Growth.speeds_up_iff`, `Growth.balanced_iff` | Growth speeds up when `Λ` holds more than 1/3 of the budget. It coasts at exactly 1/3. |
| Count in a cell | `Growth.count_kept_iff` | A cell keeps its number of events only if a tick is worth `1/a³` as much time. |
| Volume per tick | `Growth.volume_per_tick` | In ticks that keep each cell's count, one tick adds the volume `3H`. |
| Steady record | `Growth.steady_record` | A volume that grows by the same amount `c` each tick gives `3H² = c²/3`, hence `Λ = c²/3` at zero load. |

## The parts of the budget

| Result | Theorem | Meaning |
| --- | --- | --- |
| Conservation | `Continuity.matter_continuity` | A kept count has density `N/a³` and obeys `aρ' + 3ρ = 0`. |
| Pressure | `Continuity.matter_w`, `radiation_w`, `vacuum_w` | Matter, light and a constant part have `w = 0`, `1/3`, `−1`. |
| A wave keeps its step label | `Waves.label_kept` | The step count of a wave does not change as space grows. |
| Phase rate | `Waves.onShell_iff` | The phase turns at `√(m² + (k/a)²)`. |
| Light and rest | `Waves.light_density`, `rest_density` | Light has density `Nk/a⁴`. A carrier at rest has `Nm/a³`. |
| Between them | `Waves.carrier_pressure`, `pressure_bounds` | The pressure is between `0` and `ρ/3`. |
| Thinning rates | `Shares.matter_thins`, `light_thins` | Matter thins as `e^{−3n}`. Light thins as `e^{−4n}`. |
| Logistic law | `Shares.share_logistic` | A share obeys `x' = (n₂ − n₁) x (1 − x)`. The rates are whole numbers. |
| One doubling | `Shares.doubling` | A constant part goes from share `x` to `8x/(1 + 7x)`. There is no chaos. |
| Eras | `Shares.slowest_wins` | The slowest-thinning part takes over. This is PM's selection principle. |
| Life of the substrate | `Shares.life` | Matter with a constant part gives the share `tanh²(3ht/2)`. |

## Repeat or grow

| Result | Theorem | Meaning |
| --- | --- | --- |
| Two histories only | `PersistenceMechanics.Growth.repeat_or_grow` | Under PM's three requirements a history returns to its start, or its cost passes every bound. |
| Decay forces growth | `PersistenceMechanics.Growth.decay_grows` | If one part is lost for good, the whole grows without bound. |
| Alike vacuum | `Alike.pattern_returns` | A state that repeats in space repeats in time, on a lattice without end. |
| No growth without a record | `Alike.return_stops` | If the length factor returns with the state, a constant rate is zero. |
| Exact repair forever | `Record.sites_used` | Exact repair for all allowed disturbances visits t distinct supply addresses in t ticks. They can already exist. |
| Steady record | `Record.steady_rate_iff` | Each event leaves the same new volume `c` exactly when `H = c/3`. At zero load this gives `Λ = c²/3`. |
| Full register | `Capacity.no_fresh_label_at_saturation`, `new_input_needs_extra_capacity` | A full register cannot take a new independent input and stay reversible. |
| Kept history | `Capacity.retained_history_capacity`, `retained_binary_history_cells` | `m` starting bits and one new bit per tick for `t` ticks need at least `m + t` cells. |
| Information adds | `Capacity.information_adds` | Independent cells add their information. |

## A region of the world

| Result | Theorem | Meaning |
| --- | --- | --- |
| Full site | `Region.full_stops` | A full site has no clock. It is a horizon. The vacuum has all its capacity free. |
| Fixed number of sites | `Region.fixed_no_decay` | On a fixed lattice that is alike on some scale, nothing is lost for good. |
| Decay adds sites | `Region.decay_adds_sites` | If one thing is lost for good, the number of sites in a region passes every bound. |
| Least growth | `Region.ticks_bound` | `t` ticks without a repeat need about `log t` sites. |
| Sign of `Λ` | `Region.lambda_nonneg` | Size without bound needs `Λ ≥ 0`. |

## When a site is needed

PM Causality supplies a predecessor (`Requirements.PMRequirements.causality`). Conservation makes it
unique. `Growth.reverse` in PersistenceMechanics satisfies the same requirements. By `both_ends` and
`orbit_minimum`, a nonreturning history escapes in both directions and attains a minimum, possibly
more than once. `nonshrinking_returns` excludes a globally nonshrinking closed growth rule.
Forward recurrence versus escape uses only injection and finite sublevels.

`Region.retention_iff` tests local storage. With q letters per site, n old sites and E distinguishable
outgoing or auxiliary states, at most qⁿ E histories can be kept. Above that, keeping every distinction
requires extra sites if export and alphabet are fixed. Below it an encoding exists, though the local
gate may restrict it further. `bit_budget` gives the exact binary tradeoff. Independent retained bits
per tick give additive storage pressure. Independent bits per site per tick give proportional pressure.
A deterministic closed update cannot multiply its initial alternatives by independent choices.

`TickRegistration.return_free` and `ReturnCoordination.no_new_events_iff` concern registration.
`HandoffUpdate` separates product slots. `Record.sites_used` counts distinct addresses on an open orbit.
None counts independent retained inputs. `Region.insertion_can_return` even allows an insertion followed
by immediate reversal. Lasting loss requires more than a local increase.

`Region.counter_orbit` shifts a signed counter and fixes unused configurations. `logarithmic_loss`
loses the initial state forever with just ⌊log₂(2t+1)⌋+1 binary sites. This makes `ticks_bound` sharp
in order for regional permutations. The code may rearrange a whole region. It supplies neither an E8
local rule nor the smooth expansion law. Identity on the same state space loses nothing.
Spatial recurrence assumes fixed geometry, finite letters and translation equivariance. A returning
length forces zero constant H, hence zero Λ in empty space. The requirements allow unequal initial
letters. They give no frequency of permanent vacuum records.

## The smallest state

| Result | Theorem | Meaning |
| --- | --- | --- |
| Clash | `Smallest.no_turn` | Positive differentiable size tending to infinity at both ends contradicts the flat quotient law everywhere with positive conserved dust. |
| Way out by bending | `Smallest.turn_needs_bend`, `turn_needs_lambda` | A turn needs bent slices, and then `ρ ≤ 2Λ` there. An alike world is flat (`Alike.alike_form`). |
| Way out by a first state | `Requirements.PMRequirements.causality` | Every state has a predecessor. A first state would be a boundary condition from outside, which Closure forbids. |
| What is left | `Smallest.room`, `Region.full_stops` | A load needs at least `N/ν` sites. Equality would saturate every site. The bound need never be attained. `Smallest.stopped_turn` permits a minimum under the cleared equation where the clock stops. |

## A signal on the refresh

1. PM serialization requires distinct slots (`Scheduling.lean`, `serialization_bound`).
   Under the sector and directional readings, `Channels.e8_two_d4_sectors`, `minimal_class_card`
   and `channel_total` give two sectors of 8+8 addresses. Clock uniqueness and Economy
   give the period (`Clock.least_unique_clock`). `Fill.labelled_clock` places all 32 labels
   in a 43-slot schedule. Eleven idle slots do not represent unused payload bandwidth.
2. `Fill.sector_share` applies `ChannelSymmetry.invariant_uniform` to unloaded weights
   before masking services. Removing K whole labels in one sector leaves the fraction
   (16−K)/16 there. The stabilizer of a loaded, clock-oriented state may be smaller.
3. `Fill.tagged_crossing` gates `OpenReferenceFlow.shiftEquiv` at a single assigned slot.
   An incoming bit moves one site per refresh irrespective of other labels on separate
   registers. This is a reversible transport example. `DiscreteCausal.causal_one_tick`
   bounds stencil reach, and `MaxwellLattice.lorentzian_plane_wave_light_speed` concerns
   continuum waves. Neither identifies that tagged bit with the light mode.
4. Alternatively suppose a signal pools 16 service units per hop. In units of unloaded
   hops per refresh, `Fill.speed_iff` uses PM `Service.persistent_cycle_service` to give
   16(f−v) = Σ(spare−served). Equality v = f requires every residual slot to serve the
   same stream. The time ordering can vary. The conversion to metric speed needs the
   same unit distance and time for the unloaded signal and the coordinate clock.
5. `Fill.service_floor` needs a positive whole service every refresh. `sparse_service`
   gives bounded debt with a registration every m refreshes if the phase can be retained.
   `progress_limit` needs only 16v ≥ 1 and the counted null cone, even with slack.
6. `LightShare.packet_cancels` rules out first-order propagation by odd projections of
   the carrier vectors on a smooth equal branch. In the actual reference walk, port direction
   sets travel. The unused components stay put and the coupling swaps arrivals (`port_arrival`,
   `moving_support`). This is one reference protocol. The 43-slot schedule supplies no
   unique operator on the 16 carrier amplitudes.
7. `class_constants` shows why class-local root phases are insufficient. A single held service
   in one class with all others advancing gives class means 7/8 and 1. The common derivative
   required by `block_speed` cannot exist, even though the overall mean is 15/16.
   The free-share route needs an update that resolves this obstruction and a field readout.
8. Under unit unloaded coordinate speed and count, `Fill.empty_unit` gives b = 1. With
   free-share speed and at most half load, `Fill.load_sets_length` bounds site volume
   between 1 and 1 + 2K/ν. These implications remain conditional.

## Conditional stretch bounds

| Result | Theorem | Meaning |
| --- | --- | --- |
| Geometry | `Fill.null_speed`, `Growth.count_kept_iff` | The isotropic null cone gives coordinate speed N/b. Unit count gives N = b⁻³. |
| Transport | `Fill.clock_and_length`, `stretch_fills` | Assuming speed equals free share f gives b⁴f = 1 and N⁴ = f³. The implied K is an effective deficit. PM-2 §7 uses expected structural complexity of the active payload. At K = 0 these rules require b = 1. |
| Free bandwidth | `Fill.one_doubling`, `continuous_budget` | At b = 2 the deficit is 15. Allowing any positive free share admits every b ≥ 1. |
| Site bounds | `Fill.stretch_limit`, `sites_follow_volume` | With at least one free unit, 1 ≤ b ≤ 2 and V/8 ≤ n ≤ V. Integer occupancy is sufficient. |
| Matter | `Fill.separate_reserve` | If K includes matter, the total cap is unchanged. Reserving M separately requires b⁴(1+M) ≤ 16. Counting both needs disjoint services. |
| Rate | `Fill.events_are_volume` | n/N = nb³ at a given volume. This does not construct an insertion or identify its time. |

## Whole-number rules

| Result | Theorem | Meaning |
| --- | --- | --- |
| Knitting | `Knit.knit_bijective`, `knit_run` | A reversible integer recurrence. Positive k and equal positive starting counts give a minimum. Arbitrary integer pairs need not describe sites. |
| Whole linear rules | `Knit.whole_rate` | They do not grow by a factor, or they grow by more than 5/2 per tick. |

## Protocol for adding sites

The neighbourhood includes the links among all 24 neighbours. Merely counting 24
incident edges would lose the triangle constraints. The graph remains connected,
old sites remain distinct, and a bounded edit preserves the exterior links.

- `Protocol.triangle_commute` uses the central simple root to commute steps even
  between two leaves. `local_obstruction` converts reversible triangle agreement
  into a translation action on frames. `no_bounded_addition` follows a frame from
  outside the edit. All exterior coordinates are fixed by detours around the box.
  The finite box must cover every old interior vertex, exhausting its addresses.
- `Protocol.one_on_ray` places one new record at the origin and moves the old
  records on a positive simple-root ray ahead by one link. Pull back adjacency
  through the placement. The resulting graph is exactly D₄. The changed links
  extend arbitrarily far along the ray, including links to its immediate neighbours.
  One is minimal in new vertices if such an unbounded edit is allowed.
- This addresses final neighbour agreement. It does not require all sites to act
  simultaneously, or select a ray. The box construction below is a separate example.

### The zipper

| Result | Theorem | Meaning |
| --- | --- | --- |
| The step | `Zipper.zip`, `zip_bijective` | One displaced node is in hand. Each tick it swaps with the next site. The step reads one site and loses nothing. |
| Whole behind | `Zipper.zip_run` | The sites passed are whole again. There is always one flaw, and it moves. |
| At a hole | `Zipper.zip_hole` | The new node has filled the hole. The hand is empty. |
| No quiet healing | `Zipper.no_quiet_heal` | The zipper cannot then vanish without a trace, or two histories would merge. |
| Free to run | `ZipperToll.writes_iff`, `free_in_empty` | A tick writes only where the node in hand differs from the node it meets. In empty space it never does. |
| Start and healing | `ZipperToll.back_is_forward` | A zipper undone is a zipper that runs the other way. So a start is a healing seen backward. |
| No nodes from nothing | `ZipperToll.keeps`, `pair` | A tick keeps the number of nodes. A zipper that starts from nothing leaves a hole behind, so it adds nothing on balance. |
| Hubble's law | `ZipperToll.moved` | With one new node in each `m` places, a node at the distance `k` moves by `k/m`. |
| A gap opens | `Gap.opens` | A zipper with an empty hand leaves a gap and moves every node beyond it up by one. |
| Filling it | `Gap.no_silent_fill`, `fill_gap` | The gap cannot be filled in silence. With one trace it can, and the rule is reversible. |
| The trace must go | `Gap.fill_undone` | A trace that comes back opens the gap again. |
| Growth that lasts | `Gap.trace_must_thin`, `matter_trace_stops`, `light_trace_grows` | On average, a trace that thins like matter stops all growth. One that thins like light leaves a quarter of it. |
| Toll of one fill | `GapToll.fill_start_unique`, `fill_involutive`, `fill_cycle_two`, `fill_one_event` | On a fixed site exactly one directed state starts a fill, `(none,false)`. `Gap.fill` is a two-state involution (period two, not the clock period `43`) and registers one local event under `TickRegistration`; it is not a chain of independent handoffs and has no layer, weight or clock coordinate. Open: a working-site criterion, a `DepthEvents` handoff identification/weight, and the lattice ray/start direction are open (SCOPE). |
| Working vacuum cell content | `GapVacuum.working_vacuum_cell_serves`, `working_vacuum_cell_two_pillars`, `working_vacuum_cell_components` | A concrete working cell: zero-mode background (`ModeRecord.stationary_fixed`, `VacuumCell.reference_persists`), Capacity lines/reserve (`VacuumCell.persists_iff`), Toll tick floor (`ClockScale.recordTick`, `two_pillars`), gauge ledgers (`VacuumCellService.gauge_lines_least`), and balanced sixteen-channel payload (`BalancedAvailability.vacuum_cell_serves`). Sixteen lines serve gauge plus payload jointly (`working_vacuum_cell_serves`). The fill supplies its bundled local reference content and one trace atomically (`Gap.fill_gap`, `GapToll.fill_event_count_one`). | Neighbour-supplied parts, the empty-site capacity/line identification, channel-label creation, `HandoffAdmittance` through weight, and any one-refresh handoff deadline are open premises (SCOPE). |

So an added node and a hole left by a decay are opposite flaws. A perfect lattice is not required while flaws move.

## A step that adds sites

| Result | Theorem | Meaning |
| --- | --- | --- |
| The step | `Insert.insert`, `old_sites_keep` | One new site in the reference state goes between each two neighbours. Old sites keep their state. |
| It obeys PM | `Insert.insert_injective`, `system` | Nothing is lost. With the direction bit it keeps all three requirements. |
| Empty space | `Insert.empty_grows` | Empty space becomes more empty space. |
| Where it turns | `Insert.empty_turns_iff` | A shrinking empty box halves until its side is odd. There it turns. |
| After the turn | `Insert.history_grows` | Every history ends up growing without bound. |

This step is allowed, not forced. It doubles the side in one tick, everywhere at once. PM allows any other rule that
loses nothing, so no rate follows.

## Even stretching

| Result | Theorem | Meaning |
| --- | --- | --- |
| Doubling the lattice | `Stretch.doubling` | It merges nothing, but new nodes have no node before them. It breaks Causality. |
| Doubling the circle | `Stretch.doubling_torus` | It reaches everything, but merges two phases. It breaks Conservation. |
| No even stretch | `Stretch.no_even_stretch` | A lattice map of determinant 1 that stretches space alike has stretch `±1`. Growth is not one repeated lattice map. |

## Differences between places

| Result | Theorem | Meaning |
| --- | --- | --- |
| Growth of a difference | `Differences.difference_growth` | `δ'' + 2Hδ' = (ρ/2) δ`, for a round patch with the same count and the same `Λ`. |
| Matter era | `Differences.grows_with_size` | `δ` grows in step with `a`. |
| Dark-energy era | `Differences.frozen` | `a²δ'` is fixed, so `δ` stops growing. |

## Premises

- The start is the same at every site, or repeats on some large scale (`Region`).
- A site has finitely many states.
- Lasting loss is assumed only for the escape implication. Identifying regional site count with volume requires a fixed volume per site.
- Volume counts events (SCOPE, Events are counted, not named).
- The rule at a site is linear in second differences. `E8Action.FreeFall` shows that a strong field at a site
  is then a ripple in falling names.
- Energy is phase per unit time.
