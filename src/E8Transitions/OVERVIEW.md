# E8Transitions — overview

Units: `8πG = 1`. `a` is the length factor, `H = a'/a` is the growth rate, `n = ln a`.

## In short

| Question | Answer | Where it is proved |
| --- | --- | --- |
| Can a history go on without repeating? | Only by growing without bound, in both directions of time | `PersistenceMechanics.Growth.repeat_or_grow`, `both_ends` |
| Can a growing world obey PM? | Yes, with one direction bit | `PersistenceMechanics.Turning` |
| What does growth do to space? | `3H² = ρ + Λ`, with one constant `Λ` | `Growth.expansion_law` |
| What wins as it grows? | The part that thins slowest | `Shares.slowest_wins` |
| How does empty space grow? | By new sites. It does not stretch | `Fill.empty_unit` |
| How can a site be added? | No finite repair can do it. Moving an endless ray can | `Protocol.no_bounded_addition`, `one_on_ray` |
| Does empty space add sites by itself? | Not at one place. An exact rule adds everywhere or nowhere | `Hole.empty_opens_none` |
| How large is `Λ`? | Open. `Λ ≥ 0` | `Region.lambda_nonneg` |

## The six pillars: two systems

The growing whole is one system. One addition of a site is another: a transition, with its own six pillars
(`PersistenceMechanics.DecayChannel`).

**The growing whole** persists and has the six roles, if its region may grow with it (`Turning.persists`, `six_roles`).

| Requirement | Pillar | In the whole | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | The number of sites. Every fixed region is left (`Turning.leaves`) | Proved |
| Finiteness | Margin | With no disturbance no reserve is needed (`MinimumMargin.optimalGain`) | Done for empty space |
| Conservation | Map | Old sites keep their state (`Insert.old_sites_keep`) | Proved |
| Conservation | Protocol | Neighbours agree on every triangle (`Protocol.triangle_commute`) | Proved from the frame hypotheses |
| Causality | Governor | One direction bit orders the ticks (`Turning.turn`). The size can also hold it (`Insert.bare_escape`) | Proved |
| Causality | Toll | One event for each tick | As in PM |

**One addition of a site.**

| Requirement | Pillar | In the addition | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | The states the new site opens. `N` free things on `n` sites favour it by `((n + 1)/n)^N` (`Room.free_movers`). In empty space it is not favoured (`unused_site`) | Proved for free things. It is a pressure and thins with them |
| Finiteness | Margin | What undoes it (`NewSite.undoing_must_thin`) | Conditional |
| Conservation | Map | The new site starts in the reference state | A reading |
| Conservation | Protocol | How it joins its neighbours. No finite repair does it (`Protocol.no_bounded_addition`) | The way to join is open |
| Causality | Governor | Where it may start. In exact alike empty space, at no single place (`Hole.empty_opens_none`) | Proved for empty space. A decay does not need one either: it needs empty states, not new sites (`DecayRoom`). Open for other loads |
| Causality | Toll | One event | Closure |

The barrier `S` in `NewSite` is the channel's `action`. It is not a pillar.

## Alike at every site

| Result | Theorem | Meaning |
| --- | --- | --- |
| Alike stays alike | `Alike.alike_stays` | An update that is the same everywhere keeps a state that is the same everywhere. |
| One clock, one length | `Alike.alike_form` | Lattice steps, flips and swaps leave one clock factor and one length factor. |
| Alike vacuum | `Alike.pattern_returns` | On a fixed lattice, a state that repeats in space repeats in time. |
| No growth without a record | `Alike.return_stops` | If the length factor returns with the state, a constant rate is zero. |

## The expansion law

| Result | Theorem | Meaning |
| --- | --- | --- |
| Curvature of growth | `Growth.einstein_growing` | A flat space stretched by `a` has `G⁰₀ = −3H²` and `Gⁱᵢ = −(2a''/a + H²)`. |
| Rule for the rate | `Growth.traceFree_growing` | Counted events fix only the change of the rate: `H' = −(ρ + p)/2`. |
| Expansion law | `Growth.expansion_law` | With a conserved load, `3H² = ρ + Λ`. |
| Price of the vacuum | `Growth.vacuum_price_drops` | A constant price per cell drops out. It cannot set `Λ`. |
| Empty substrate | `Growth.empty_rate` | With no load the rate does not change. |
| Speeding up | `Growth.speeds_up_iff`, `balanced_iff` | Growth speeds up when `Λ` holds more than 1/3 of the budget. It coasts at exactly 1/3. |
| Count in a cell | `Growth.count_kept_iff` | A cell keeps its number of events only if a tick is worth `1/a³` as much time. |
| Steady record | `Growth.steady_rate_iff` | Each event leaves the same new volume `c` exactly when `H = c/3`. At zero load `Λ = c²/3`. |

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
| Logistic law | `Shares.share_logistic`, `doubling` | A share obeys `x' = (n₂ − n₁) x (1 − x)`. There is no chaos. |
| Eras | `Shares.slowest_wins` | The slowest-thinning part takes over. This is PM's selection principle. |
| Life of the substrate | `Shares.life` | Matter with a constant part gives the share `tanh²(3ht/2)`. |

## A region of the world

| Result | Theorem | Meaning |
| --- | --- | --- |
| Full site | `Region.full_stops` | A full site has no clock. It is a horizon. |
| Fixed number of sites | `Region.fixed_no_decay` | On a fixed lattice that is alike on some scale, nothing is lost for good. |
| Decay adds sites | `Region.decay_adds_sites` | If one thing is lost for good, the number of sites in a region passes every bound. |
| Least growth | `Region.ticks_bound`, `logarithmic_loss` | `t` ticks without a repeat need about `log t` sites, and that is enough. |
| Room for records | `Region.retention_iff` | `n` sites with `q` values keep `H` histories exactly when `H ≤ qⁿE`, with `E` states sent out. |
| Exact repair forever | `Region.sites_used` | It visits a different site each tick. These sites may already exist. |
| Sign of `Λ` | `Region.lambda_nonneg` | Size without bound needs `Λ ≥ 0`. |

So lasting loss forces growth, but only logarithmic growth. A closed update never multiplies its own alternatives, so
keeping records does not force a steady rate.

## The smallest state

| Result | Theorem | Meaning |
| --- | --- | --- |
| Clash | `Smallest.no_turn` | Flat slices, a positive load and a clock that never stops do not allow a smooth smallest size. |
| Way out by bending | `Smallest.turn_needs_bend`, `turn_needs_lambda` | A turn needs bent slices, and then `ρ ≤ 2Λ` there. An alike world is flat. |
| Way out by the clock | `Smallest.stopped_turn` | A minimum is allowed where the clock stops. |
| Room | `Smallest.room` | A load needs at least `N/ν` sites. |

## Empty space does not stretch

| Result | Theorem | Meaning |
| --- | --- | --- |
| Count and light | `Fill.null_speed`, `clock_and_length` | One event per cell gives `N = b⁻³`. If light moves at the free share `f`, then `b⁴f = 1`. |
| Empty space | `Fill.empty_unit` | With no load `N = b = 1`. |
| Loaded space | `Fill.load_sets_length` | Up to half load, a site has a volume between `1` and `1 + 2K/ν`. |
| Events and volume | `Fill.events_are_volume` | A region has `V` events per unit of its own time, however it is divided. |
| Free share | `Fill.sector_share`, `speed_iff` | A signal that uses a whole sector moves at the free share exactly when every spare service advances it. |
| A channel of its own | `Fill.tagged_crossing` | Such a signal is not slowed by the load. |

Light on the reference walk (`E8Action.LightShare`): directions move and a load on one class does not slow the whole
(`packet_cancels`, `port_arrival`, `class_constants`). So the free share is still a premise for light.

## Steps that do not add one site

| Result | Theorem | Meaning |
| --- | --- | --- |
| Doubling the lattice | `Stretch.doubling` | It merges nothing, but new nodes have no node before them. It breaks Causality. |
| Doubling the circle | `Stretch.doubling_torus` | It merges two phases. It breaks Conservation. |
| No even stretch | `Stretch.no_even_stretch` | A lattice map of determinant 1 that stretches space alike has stretch `±1`. |
| Whole linear rules | `Stretch.whole_rate` | The number of sites does not grow by a factor, or it grows by more than 5/2 per tick. |
| Doubling a box | `Insert.insert`, `system`, `history_grows` | A site goes between each two neighbours. PM allows it. It doubles the side everywhere at once. |

## Adding one site

| Result | Theorem | Meaning |
| --- | --- | --- |
| No finite repair | `Protocol.triangle_commute`, `local_obstruction`, `no_bounded_addition` | If every triangle of neighbours agrees and the outside is unchanged, no node was added. |
| An endless shift works | `Protocol.one_on_ray` | Moving one ray up by one link adds one node, and the lattice is whole again. |
| In local steps | `Shift.shift_run`, `shift_bijective`, `keeps` | The ray can be moved one site per tick. Nothing is lost. This is an example, not a claim. |
| What it writes | `Shift.writes_iff`, `free_in_empty` | Only the places where two nodes differ. In empty space it writes nothing. |
| Hubble's law | `Shift.moved` | With one new node in each `m` places, the node at the distance `k` moves by `k/m`. |
| Growth that lasts | `NewSite.undoing_must_thin`, `matter_undoing_stops`, `light_undoing_grows` | If records of the additions can undo them, records that thin like matter stop all growth. Records that thin like light leave a quarter of it. |
| If a site is offered at a cost | `NewSite.share_eq`, `prior_shifts_cost`, `no_offer`, `rate_small` | The share that adds is `1/(1 + eˢ)`, and then `0 < Λ ≤ e⁻²ˢ/3`. The offer, its interval and `S` are not derived. |

## A hole and an empty node

| Result | Theorem | Meaning |
| --- | --- | --- |
| A hole shows | `Hole.shows`, `through` | A signal that heads into a hole is out after one tick. In a node it is still inside. What cannot be read is not a hole. |
| It has an edge | `Hole.has_edge` | Some site beside a hole has a step that leads nowhere. |
| Empty space opens none | `Hole.empty_opens_none` | A rule that is the same at every site opens holes everywhere or nowhere. |
| Filling a hole | `Hole.fill_needs_record` | It needs a record of the hole somewhere else. |
| A new empty node | `Hole.add_seen_iff` | It changes nothing, unless something loaded lies beyond it. |

So a hole is a difference from the reference, as a load is. New nodes are read only as a greater distance between loads.
In empty space the state before and after is the same state, so there is no event to pay for.

## The states of an empty site

Empty space favours a new site only if an empty site has more than one state (`PersistenceMechanics.Room.one_more_site`).

| Part | Theorem | States for each further site |
| --- | --- | --- |
| Reference | `EmptyStates.reference_shared` | None. A connected region shares one value. |
| Clock | `E8Action.ClockRing.clockReading` | None. The reading is a function of the address. |
| Idle carriers | `EmptyStates.still_count`, `one_more`, `idle_unread` | `|A|⁴`. The reference update moves four of eight carriers and cannot read the other four. |
| Refresh pattern | `EmptyStates.gap_words`, `gap_word_read` | Open. 11 idle slots among 32 services give 129024480 patterns. They can be read. No update law is known. |

## Differences between places

| Result | Theorem | Meaning |
| --- | --- | --- |
| Growth of a difference | `Differences.difference_growth` | `δ'' + 2Hδ' = (ρ/2) δ`, for a round patch with the same count and the same `Λ`. |
| Matter era | `Differences.grows_with_size` | `δ` grows in step with `a`. |
| Dark-energy era | `Differences.frozen` | `a²δ'` is fixed, so `δ` stops growing. |

## Premises

- The start is the same at every site, or repeats on some large scale (`Region`).
- A site has finitely many states.
- Volume counts events (SCOPE, Events are counted, not named).
- The rule at a site is linear in second differences. `E8Action.FreeFall` shows that a strong field at a site
  is then a ripple in falling names.
- Energy is phase per unit time.
