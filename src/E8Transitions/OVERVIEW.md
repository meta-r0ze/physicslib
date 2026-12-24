# E8Transitions — overview

Units: `8πG = 1`. `a` is the length factor, `H = a'/a` is the growth rate, `n = ln a`.

## In short

| Question | Answer | Where it is proved |
| --- | --- | --- |
| Can a history go on without repeating? | Only by growing without bound, in both directions of time | `PersistenceMechanics.Growth.repeat_or_grow`, `both_ends` |
| Can a growing world obey PM? | Yes, with one direction bit | `PersistenceMechanics.Turning` |
| What does growth do to space? | `3H² = ρ + Λ`, with one constant `Λ` | `Growth.expansion_law` |
| What wins as it grows? | The part that thins slowest | `Shares.slowest_wins` |
| What grows? | Proposed observable on fixed E8, the number of occupied addresses | `Split` |
| How does an address come into use? | A message of twice the least cost splits into two, for free, in 7 ways that are alike | `E8Substrate.Splitting.halves_card`, `alike` |
| When are the two nodes definite? | Selecting the first end gives a product. An unordered record can leave entanglement | `Split.split_entangled`, `recorded_plain` |
| Does free splitting go on? | A cost `E` bounds simultaneous nonzero messages by `E/2` | `Split.nodes_le` |
| Can exact, alike empty space pick a place to act? | No | `Alike.no_single_place` |
| How large is `Λ`? | Open. `Λ ≥ 0` | `Region.lambda_nonneg` |

## The six pillars: two systems

The growing whole is one system. One split of a message is another: a transition, with its own six pillars
(`PersistenceMechanics.DecayChannel`).

The assignments below are candidate readings. `Turning.six_roles` gives abstract safeguards assuming strict size increase. It does not identify these operations.

**The growing whole** persists and has the six roles, if its region may grow with it (`Turning.persists`, `six_roles`).

| Requirement | Pillar | In the whole | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | The number of addresses in use. Unbounded size follows from strict increase (`Turning.leaves`) | Conditional on a size law |
| Finiteness | Margin | With no disturbance no reserve is needed (`MinimumMargin.optimalGain`) | Requires zero disturbance |
| Conservation | Map | E8 is fixed. A node keeps its address | By the reading |
| Conservation | Protocol | Steps sum to the original displacement | Algebra only |
| Causality | Governor | One direction bit lifts an injection (`Turning.turn`) | No bound on local amplification shown |
| Causality | Toll | One event for each tick | As in PM |

**One split.**

| Requirement | Pillar | In the split | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | The room it opens. Two carriers that share a mode have one spin state (`E8Action.Entanglement.shared_mode`). More states favour the split (`Room.more_room_wins`) | Rule proved. The count for a split is open |
| Finiteness | Margin | Repeating the reflections restores the probe (`SplitRecord.meet_twice`) | Copy erasure and resistance to disturbance open |
| Conservation | Map | For a fixed sum, orthogonality characterizes equal cost (`Splitting.free_iff`) | No restoration law shown |
| Conservation | Protocol | The two ends stay entangled under moves of each end by itself (`Split.local_moves_keep`). A reflected probe can retain an unordered distinction | No coupled correction law yet |
| Causality | Governor | A split can start only from twice the least cost on (`Threshold.can_split`). One tick has none (`TickCount.one_tick_whole`). The specified rest vector has one (`RestTicks.rest_tips`) | Threshold only |
| Causality | Toll | One event by Closure. Its price on E8 is one minimum, the copy (`SplitRecord.record_price`). An isolated rest packet and probe fall short (`RestTicks.record_unpaid`) | Cost identity only |

The barrier `S` in `NewSite` is the channel's `action`. It is not a pillar.

## Growth as differences

E8 need not be a thing that nodes sit on. It is the pattern that the differences between persisting nodes follow. Here the state of two nodes
is their difference.

| Result | Theorem | Meaning |
| --- | --- | --- |
| PM holds | `Relative.pair` | The difference obeys the three requirements, whatever steps the nodes take. |
| In step | `Relative.together` | The state repeats at every tick. |
| Out of step | `Relative.apart`, `ticks_part` | The difference never comes back and grows without bound. The steps cost the same at every tick. |
| At rest | `Relative.rest_parts` | The two halves of rest part to opposite sides in space. |
| Hubble's law | `Relative.scaling`, `distance` | Nodes that start together and keep their steps part in proportion to their distance. The rate falls as `1/n`. |

This growth adds no node, and no step pays for it. The cost that grows is the cost of the configuration. The cost of the messages is kept.
These are two different costs (SCOPE, Growth inventory and balance).

## Alike at every site

| Result | Theorem | Meaning |
| --- | --- | --- |
| Alike stays alike | `Alike.alike_stays` | An update that is the same everywhere keeps a state that is the same everywhere. |
| One clock, one length | `Alike.alike_form` | Lattice steps, flips and swaps leave one clock factor and one length factor. |
| Alike vacuum | `Alike.pattern_returns` | On a fixed lattice, a state that repeats in space repeats in time. |
| No single place | `Alike.no_single_place` | An exact update that is the same everywhere cannot act at one place. |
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

## E8 itself does not grow

| Result | Theorem | Meaning |
| --- | --- | --- |
| Doubling the lattice | `Stretch.doubling` | It merges nothing, but new nodes have no node before them. It breaks Causality. |
| Doubling the circle | `Stretch.doubling_torus` | It merges two phases. It breaks Conservation. |
| No even stretch | `Stretch.no_even_stretch` | A lattice map of determinant 1 that stretches space alike has stretch `±1`. |
| Whole linear rules | `Stretch.whole_rate` | The number of sites does not grow by a factor, or it grows by more than 5/2 per tick. |

## Splitting a message

| Result | Theorem | Meaning |
| --- | --- | --- |
| Free | `Splitting.free_iff` | A split costs nothing exactly when the parts are at right angles. |
| The minimum | `Splitting.minimum_whole` | A message of the least cost does not split for free. It costs at least one more minimum. |
| Seven ways | `Splitting.class_card`, `halves_card` | Every message of twice the least cost has 14 halves, so 7 free splits. |
| The tipping point | `Threshold.can_split`, `releases`, `releases_minimum` | A non-increasing split exists from cost four. Above four some split releases at least two. |
| The reason | `Threshold.full` | Read a message modulo 2. Costs `0`, `2` and `4` reach all `1 + 120 + 135 = 256` patterns. |
| To the end | `Threshold.to_minima` | Every message comes apart into minima that together cost no more. |
| Meetings | `Threshold.narrow`, `right_angle`, `wide` | At less than a right angle nothing changes. At a right angle two minima join and split again, in 7 ways. At more, the sum costs less. |
| In between | `Splitting.midpoint` | The longitudinal projection is halfway. |
| Alike | `Splitting.alike`, `Split.even_split` | Reflections of E8 exchange the ways. If nothing prefers one, all have the same amplitude. |
| Entangled | `Split.split_entangled`, `local_moves_keep` | The two ends are then entangled, and moves of each end by itself keep that. |
| Recorded | `Split.recorded_plain` | Selecting an ordered first end gives a product. |
| Not the reference update | `SplitRecord.only_moves` | A permutation preserves value multiplicities. |
| A meeting | `SplitRecord.meet_eq`, `meet_cost` | A third message that meets both ends is reflected in their steps. |
| The record | `SplitRecord.odd_records`, `one_way_each` | If `p · x` is odd, the third message comes out different for each of the 7 ways. |
| Its price | `SplitRecord.record_price` | The third message gives off a copy of one end. The sum of the steps is kept. The cost is exactly one minimum. |
| Undoing it | `SplitRecord.meet_twice` | The probe alone returns after two meetings. |
| Empty space | `SplitRecord.empty_records_nothing` | A zero probe stays zero. |
| The end | `Split.nodes_le` | A total cost `E` allows at most `E/2` simultaneous nonzero messages. |
| If a split is offered at a cost | `NewSite.share_eq`, `prior_shifts_cost`, `no_offer`, `rate_small` | The share that splits is `1/(1 + eˢ)`, and then `0 < Λ ≤ e⁻²ˢ/3`. The offer, its interval and `S` are not derived. |
| Growth that lasts | `NewSite.undoing_must_thin`, `matter_undoing_stops`, `light_undoing_grows` | If records can undo the splits, records that thin like matter stop all growth. Records that thin like light leave a quarter of it. |

A split increases message count. Occupied addresses require a placement rule.

## Ticks as address steps

A tick is a step of the least cost that moves the clock reading by one. The reading starts again after 43. The address does not.

| Result | Theorem | Meaning |
| --- | --- | --- |
| E8 counts ticks | `TickCount.forward_one`, `ticks`, `count_least` | One address of cost 14 overlaps every forward tick by 1. Its overlap is the number of ticks, without end. |
| No way home | `TickCount.never_home`, `new_address` | A forward history never comes back to an address. This compares a single history with its own past. |
| Distance | `TickCount.cost_grows` | `n` ticks away costs at least `n²/14`. |
| One refresh | `TickCount.refresh_cost`, `refresh_reached` | One message across a refresh costs at least 134, and 134 is reached. The 43 ticks cost 86. |
| Nothing is supplied | `TickCount.symmetry_keeps` | Reflections of E8 keep every cost. |
| In step | `TickCount.in_step`, `out_of_step` | Nodes that take the same tick keep their difference, so the tick is no distinction. Two different ticks differ by at least one minimum and by no tick. |
| The untouched message | `TickCount.still_right_angle`, `still_internal`, `still_tips` | One internal minimum, with its opposite, is at a right angle to every forward tick. With any tick it is at the tipping point. |
| One tick, one node | `TickCount.one_tick_whole` | A message of one tick has no split into two forward parts. |
| Two ticks | `TickCount.two_ticks` | Two ticks at a right angle are one message at the tipping point. One node takes them one after the other. Two nodes take them side by side, apart in space. |
| Time limits parts | `TickCount.forward_parts` | There is at most one forward part for each tick. So a new node is paid for with a tick. |

## One node or two

Two ticks at a right angle are one node that takes both, or two nodes that take one each.

| Result | Theorem | Meaning |
| --- | --- | --- |
| Meeting both | `TickRecord.both_blind` | Exchanging the order of a fixed pair leaves the probe unchanged. |
| Meeting one | `TickRecord.one_tells` | A message that meets only one can tell, unless it is at a right angle to both. |
| In step | `TickRecord.in_step_blind` | A neighbour with the same tick records nothing. |
| Who records | `TickRecord.who_records` | Exactly a neighbour whose tick is one minimum out of step. |
| The record | `TickRecord.the_record`, `every_silent_root` | The probe retains the difference and emits a copy of the encountered tick. These are the 22 roots that leave the clock alone. |

The two-minimum equal-input meeting has only the original two minimum outputs.

## A node at rest

| Result | Theorem | Meaning |
| --- | --- | --- |
| Every tick hops | `RestTicks.every_tick_hops` | Each of the six spacetime ticks also moves one step in space. |
| Rest takes two ticks | `RestTicks.rest_ways`, `rest_still` | Among the six, two opposite spatial hops cancel. Outside them even one tick can be spatially still (`internal_still_tick`). There are three ways, one for each axis. |
| At the tipping point | `RestTicks.rest_tips` | Rest costs twice the least cost. So it always has a free split into two nodes that go to opposite sides. |
| Neighbours | `RestTicks.overlaps` | Of the six ticks, four are one minimum out of step with a given one. So neighbours that can record are common. |
| Not paid for | `RestTicks.record_unpaid` | The record costs one minimum more than the node and its neighbour have. This counts the isolated outputs only. |

`RestTicks.pool_short` rules out the silent residue of a spacetime copy from any closed rest pool. `wide_funds` balances it with extra forward inputs. `fair_backwards` excludes full nonzero fairness under forward support. `TickRecord.unordered_entangled` tests the unordered record on both live orders.

## The states of an empty site

Empty space favours one more address in use only if an empty site has more than one state (`PersistenceMechanics.Room.one_more_site`).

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

- A node is an address in use. Its message costs the norm of the address step.
- A message that meets the ends of a split gives off a copy of the end it overlaps (`SplitRecord`).
- The start is the same at every site, or repeats on some large scale (`Region`).
- A site has finitely many states.
- Volume counts events (SCOPE, Events are counted, not named).
- The rule at a site is linear in second differences. `E8Action.FreeFall` shows that a strong field at a site
  is then a ripple in falling names.
- Forward support is a separate reading (SCOPE, Forward split support).
- Energy is phase per unit time.
