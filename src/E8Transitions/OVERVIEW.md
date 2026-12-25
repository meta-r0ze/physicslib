# E8Transitions — overview

This page says what was asked, what the answer is, and how firm it is. The header of each module has its full list of results.

| Status | Meaning |
| --- | --- |
| **Settled** | Proved, on E8 or on PM alone |
| **On a premise** | Proved, if the named premise holds. The premises are at the end |
| **Ruled out** | Tried, and shown not to work |
| **Set aside** | Correct, but another result does the job |
| **Open** | In [TODO](TODO.md) |

## Three layers

| Layer | What it is | Does it change? |
| --- | --- | --- |
| Addresses | E8, the pattern of the differences | No. It is fixed |
| Nodes | What is at an address and takes a step at each tick | A node keeps its step until it meets another. The distance between two nodes changes if their steps differ in space |
| Records | Waves and groups on top of the nodes. Mass is here | Yes, smoothly. They drift at a mean speed |

## Two accounts of growth

Most of this library belongs to one of two accounts. They are two systems (`TwoAccounts.one_event`, `curvature_differs`). Read this before the tables below.

| | A. Nodes move apart | B. The measure of space changes |
| --- | --- | --- |
| What grows | The distance between nodes | The size `a` of a cell, for nodes that keep their places |
| Rests on | Steps that differ, and a kept sum | Volume counts events. This is the premise of the gravity law in `E8Action.CountedEvents` |
| Law | `a` in proportion to time | `3H² = ρ + Λ` |
| Modules | `Relative`, `Space`, `Spread`, `Quadratic`, `Volume`, `Observer`, `Flow`, `Ceiling` | `Growth`, `Continuity`, `Waves`, `Shares`, `Region`, `Smallest`, `Fill`, `Differences` |
| `Λ` | Has no place | Zero for each length that E8 offers (`Ceiling.lambda_zero`) |
| Weak point | It has no load, so nothing pulls | E8 does not supply the sites that it counts |

**One law holds both.** If nodes pull each other as the inverse square, a length between them obeys `3H² = ρ + Λ + 3E/x²` (`OneLaw.one_law`). `E` is what is left of the steps after the pull, and it is kept (`energy_kept`).

| Case | Account | Theorem |
| --- | --- | --- |
| No load, `Λ = 0` | A | `OneLaw.only_motion` |
| `E = 0` | B | `OneLaw.only_stretch` |

So two numbers are left to find: the load `ρ`, and `E`. With own clocks `E` shows as the bend of the slices (`TwoAccounts.own_clocks`). B has `E = 0` because its slices are flat and alike everywhere (`Alike.alike_form`).

**What moves apart has to be records.** Settled ticks have eleven steps in space. So single nodes from one place are at eleven places at most, however many they are (`OneLaw.eleven`, `few_places`). Packets have more speeds.

**What pulls?** The field of a load answers the load less its mean, since the lattice Laplacian adds up to zero (`E8Action.CapacityMetric.closed_background`). So an even load on all sites does not pull (`Pull.even_is_flat`). But that is not the case of nodes that move apart:

| Question | Answer | Theorem |
| --- | --- | --- |
| Do nodes that move apart stay neighbours? | No. A link joins two sites one hop apart, and does not go with a node | `Neighbours.link_ends`, `nodes_part` |
| Can a load be even on all sites and thin? | No | `Neighbours.even_is_fixed` |
| What does a closed lattice add? | A constant `Λ = N/(2X³)`. It makes the pull weaker and never pushes. It balances the pull when the lattice is full | `Neighbours.background_const`, `never_pushes`; `Pull.partly_filled` |

| Do gaps in the links weaken the pull? | No. What goes out of a region is the source inside, for each set of active links. Fewer links pull more, each | `ActiveLinks.flux_out`, `each_link` |
| Could gaps look like dark mass? | Yes, if the active links through a shell went as `r` and not as `r²`. Then things go round at one speed | `ActiveLinks.flat_iff`, `seems` |
| Does E8 have such gaps? | Not the machine of `E8Action`. A cell with no node is a record that refreshes, and the field law joins all sites | `VacuumCell.reference_persists` |

| Can the answer to single events change the law with distance? | No, for each answer. An event is there or not, so the mean goes as the chance | `RareEvents.rare_linear`, `burst_gain` |
| What would a flat curve ask for? | An answer that goes as the square root of the flow | `RareEvents.flat_needs`, `fourth_power` |

**So for nodes that move apart, a load slows the growth, and nothing found here speeds it up.** The rate times the age is between `2/3` and `1` (`OneLaw.age_between`), and it is `1` with no load.

## Status by question

### 1. Does E8 itself grow? — Settled: no

| Result | Theorem |
| --- | --- |
| A history that does not repeat grows without bound, in both directions of time | `PersistenceMechanics.Growth.repeat_or_grow`, `both_ends` |
| To double the lattice breaks Causality. To double the circle breaks Conservation | `Stretch.doubling`, `doubling_torus` |
| No even stretch, and no slow linear growth of the number of sites | `Stretch.no_even_stretch`, `whole_rate` |
| An update that is alike everywhere keeps an alike state, and cannot act at one place | `Alike.alike_stays`, `no_single_place`, `pattern_returns` |

### 2. Do nodes have to move apart? — Settled: no. It depends on the start

| Result | Theorem |
| --- | --- |
| Two still carriers are a closed world of two states that obeys PM | `ClosedStart.small_world`, `small_symmetric`; `Still.still_world` |
| The weakest start for growth is one relative step in space | `Still.lasting_iff` |
| With no preferred direction: still, or open in three dimensions. Cost does not decide | `Still.still_or_open`, `cost_blind` |
| Four carriers of one label at one site cannot wait, if the world is closed, the rule is symmetric and the sum is kept | `ClosedStart.uniform_must_open`; `mixed_waits` for two labels |
| The small world turns its labels by its own events. Four carriers cannot | `OwnTurn.runs_itself`, `uniform_cannot`, `mixed_cannot` |

**Open:** why a world would start with four carriers of one label. No more geometry of E8 is expected to give it.

### 3. How do distances grow? — Settled, for nodes that keep their steps or meet at one place

| Result | Theorem |
| --- | --- |
| Three directions, one hop at most for each tick | `Space.axis_right`, `one_hop`, `spread` |
| Nodes that start together part in proportion to their distance. This is Hubble's law | `Space.scaling_in_space`, `Relative.scaling` |
| Some differences grow in E8 and not in space | `Space.hidden_growth` |
| `size = I + 2nJ + n²K`. The rate `K` is kept, whatever turns there are | `Spread.spread_law`, `ticks_spread` |
| The steps settle after a finite time | `Spread.settles`, `never_again` |
| `a'' = D/a³` with `D ≥ 0`, and never faster than time for good | `Quadratic.bend`, `length_bound` |
| Volume grows as `n³` with four nodes. No new node is needed | `Volume.volume_law`, `events_thin` |
| The squared step in space is kept in E8. Each kind of tick has an address that counts it | `Space.charge`, `StepCharge.kinds_kept` |

**Premise:** nodes change their steps only where they are together (TODO 4).

### 4. What does an observer see? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| The shift depends on the relative motion only, and does not drift | On a premise: the clock is own time | `Redshift.relative_only`, `no_drift`, `echo_law` |
| Single ticks show `1/2`, `1` or `2` only | Settled | `TickSpeeds.single_ratios`, `Observer.no_slow_pair` |
| Slow records with a place: packets of the moving record. Their width stays a small share of the distance | Settled, for the moving record | `ParticleSubstrate.Packet.slow_packet` |
| Their clock is own time, to the order that is needed | On a premise: light is the wave without mass of the same Hamiltonian | `ParticleSubstrate.Packet.clock_slow`, `packet_shift` |
| The law of tick counts | Ruled out for packets, on the same premise | `Redshift.tick_law` |
| Brightness makes the distance look `K²` times as large, so `p = 2`. With no slowing an astronomer reads `q₀ = 0` | On the same premise, and a source that has no preferred direction at rest | `Brightness.weaker`, `spread_out`, `reads_zero` |
| The distance from brightness is `(K² − 1)/2` of the age | On the same premises, with no load | `Brightness.curve` |

Slow records from ticks alone were also tried:

| Attempt | Result | Status | Theorem |
| --- | --- | --- | --- |
| A ring that passes its steps on | It stays together and is as slow as we want. It has to be set at the start | Set aside | `SlowRecord.slow_as_wanted`, `grain` |
| Meetings at one place | No group with different steps stays together | Ruled out | `SlowRecord.must_reach` |
| A rule with no names that trades steps | Pairs form, hold and break. They are not slow | Set aside | `Trade.formed`, `broken`, `pair_grain` |
| A slow ring from one place, with no names | It cannot run | Ruled out | `Trade.ring_named` |

### 5. How fast, and does it speed up? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| Rate times age is `1`, slowing is `0`, from one place | Settled for the length. A premise for the sky | `Observer.growth_rows` |
| The unit of time does not matter | Settled | `Observer.units` |
| For free nodes the slowing is minus the scatter over the flow | Settled | `Flow.slowing_is_scatter` |
| Decay of records makes it speed up | Ruled out. The centres go on as before | `SlowRecord.break_up`, `centre_kept` |
| Held nodes that are set free make it speed up | Ruled out for a sky with one law. It would show as scatter | `Flow.one_law_no_slowing` |
| Trades at a distance make it speed up | Ruled out. They keep `K` | `Ceiling.trades_keep_rate`, `Flow.no_push` |
| New nodes make it speed up for good | Ruled out. They start one step from an old one | `Ceiling.births_no_faster` |
| With a load and `Λ = 0`, the slowing is between `0` and `1/2`, and it fades | On a premise: nodes pull as the inverse square | `OneLaw.slowing_between`, `slowing_fades` |
| Then the rate times the age is between `2/3` and `1`, from one place | On the same premise | `OneLaw.age_between` |
| The four corners of a seed keep their shape under this pull | On the same premise | `OneLaw.equal_pull`, `tetra` |
| The cost of an arrangement pushes | Ruled out. A load is the capacity that a site uses in a tick, and this cost passes each capacity | `Pull.cost_overflows` |
| A load pushes only with a pressure below `−ρ/3` | Settled for this law. Nothing here has it | `Pull.push_needs_tension` |
| New nodes push | Only if they are not paid for and their number grows faster than the length. In a fixed space they only pull more | `NewNodes.pushes_iff`, `kept_never`, `unpaid_pulls` |
| Something raises `K`, in one law for all distances | **Open** | `Space.rate_can_change` is the only lead |

`e8p` prints both numbers beside the measured values. The rows are not scored. The premises are in SCOPE (Cosmology).

### 6. How large is `Λ`? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| `3H² = ρ + Λ` with one constant | On the premise that volume counts events | `Growth.expansion_law` |
| A price of the vacuum cannot set `Λ` | Settled | `Growth.vacuum_price_drops` |
| `Λ ≥ 0` if the size passes every bound | Settled for this law | `Region.lambda_nonneg` |
| `Λ = 0` if `a` grows as a power of the time at most, and the load thins out | Settled for this law | `Ceiling.lambda_zero`, `no_steady_rate` |
| Distances, with births, are such lengths | Settled | `Ceiling.births_no_faster` |
| Counts of addresses are too, in all eight directions. In a lattice the order of the steps does not matter | Settled | `Ceiling.few_addresses`, `addresses_tame` |
| Rulers that shrink do not help. The shortest is `√3/2` of a hop | Settled | `Ceiling.ruler_tame`, `ruler_least` |
| Other clocks do not help, if they do not run slower without end | Settled | `Ceiling.clock_tame` |
| Speeding up for good without `Λ` | Possible for a length that counts more than distance: `tᵏ` has the slowing `1/k − 1`, and then the rate times the age is `k` | `Ceiling.power_slowing` |
| A filler whose total goes as `aᵏ` with `k < 3` gives a power of the time, so it is allowed. Only `k = 3` for good is not | Settled for this law | `CountScatter.thinning_is_power`, `Ceiling.no_steady_rate` |
| `Λ` from the scatter of the count, as `1/√N` | The count in a light cone does scatter as `√N` (numerical). But it is a steady term `c/t²`, so the growth is that of matter alone. Ruled out as a push | `CountScatter.steady_solves`, `as_matter`; `tools/cone_count.py` |
| An empty cell costs a little less as the world gets older | Ruled out. A cell has finitely many states, so its cost cannot drift. A patch cannot either | `EmptyCell.no_drift`, `patch_no_drift` |
| Whether an observer reads such a count | **Open** | |

### 7. What happens to what is inside? — On account B

All of this rests on `Growth.expansion_law` or on a factor `a`. That is the case `E = 0`. With `E > 0` the thinning stays the same for a given `a`, but `a` grows by the law above.

| Result | Theorem |
| --- | --- |
| Matter thins as `a⁻³`, light as `a⁻⁴`. The slowest wins | `Continuity.matter_continuity`, `Waves.light_density`, `Shares.slowest_wins`, `life` |
| Lasting loss needs more sites, but only as the logarithm of time | `Region.decay_adds_sites`, `logarithmic_loss` |
| Small differences grow with `a` in the matter era, and freeze after it | `Differences.difference_growth`, `grows_with_size`, `frozen` |
| Flat slices, a load and a clock that never stops allow no smooth smallest size | `Smallest.no_turn`, `stopped_turn` |
| Empty space has the factor `1`. A load changes it | `Fill.empty_unit`, `load_sets_length` |

### 8. How can a seed open? — On a premise

A seed is one sum that comes apart into the four ticks of a tetrahedron.

| Result | Status | Theorem |
| --- | --- | --- |
| The tetrahedron is the least frame with no preferred direction | Settled | `Seed.least_frame`, `Volume.four_even` |
| The sum fixes the picture | On a premise: all parts are forward roots | `Seed.forced`, `seed_opens` |
| With silent roots a line and a plane are possible too | Settled | `Release.line_tree`, `plane_tree`, `pm_permits_all` |
| The "released cost" is work | Ruled out. It is the overlap of the ticks | `Release.cross_terms`, `same_bill` |
| The cheap seed (cost `12`) opens by a symmetric rule to one frame | Ruled out. It has six frames | `Opening.cheap_cannot`, `counted` |
| All six frames at once | Possible as an entangled state. No known event makes it from one frame | `CoherentOpening.kept`, `cannot_reach` |
| The seed of cost `20` opens with no choice | Settled | `Opening.dear_opens`, `Seed.one_way` |
| The machine can part four channels of one site | Settled | `E8Action.SiteSeparation.tetrahedron_reached`; `OwnRoute.opens` |
| Rules that prefer no corner: all stand still, or all go their own way | Settled | `OwnRoute.rules`, `forced_iff` |

**Open:** why the four channels are at one site at the start.

### 9. Can one node become two? — Partly settled

| Result | Status | Theorem |
| --- | --- | --- |
| One tick becomes two | Ruled out, if the sum is kept | `Birth.one_stays_one`, `number_kept` |
| The machine copies from one cell to another | Ruled out | `Birth.native_cannot_copy` |
| The root event copies inside one address, at no cost | Settled | `Reproduction.root_writes` |
| A stored tick is used up: `rest` becomes two nodes, once, at no cost | Settled | `Birth.free_birth`, `RestTicks.rest_tips` |
| PM asks for more nodes | Ruled out | `Birth.closed_world` |
| PM forbids more nodes | Ruled out | `Reproduction.more_nodes_obey` |
| A new node is linked at its birth, since it lands on a site with its links. If it is paid inside a region, nothing changes outside | Settled | `NewNodes.born_linked`, `paid_inside` |
| An event of E8 on two addresses | **Open** | |

### 10. What happens when nodes meet? — On a premise

The premise is that a meeting keeps the sum of the steps, and that a carrier acts by the reflection in its own root.

| Overlap `r · s` | What can come out | Theorem |
| --- | --- | --- |
| `2` | They are in step and stay so | `TickRecord.in_step_blind` |
| `1` | The same two steps | `Threshold.narrow` |
| `0` | Two steps at a right angle, in 7 ways | `Threshold.right_angle` |
| `-1` | The same overlap, or one step for both. To join gives back one minimum | `Threshold.wide`, `Meeting.fuse_iff` |

| Result | Theorem |
| --- | --- |
| The relative step keeps its size. Two nodes do not fall in step by themselves | `Meeting.kept_rate`, `never_in_step` |
| Joining needs a step across both D₄s | `Meeting.fuse_needs_bridge` |
| Two nodes that trade at each tick hold each other | `Space.swing_returns`, `Trade.pair_holds` |
| What can form can break, and what lasts needs a loss | `PersistenceMechanics.Capture.no_entry`, `lasting_needs_loss` |
| A third message can record a split, for one minimum. The reference update cannot | `SplitRecord.odd_records`, `record_price`, `only_moves` |
| A neighbour records exactly if its tick is one minimum out of step | `TickRecord.who_records` |

### 11. What is a tick? — Settled

| Result | Theorem |
| --- | --- |
| One address of cost `14` counts the ticks, without end. No forward history comes back | `TickCount.ticks`, `never_home` |
| Of the 22 ticks two stand still in space, eight go `√3/2` of a hop, twelve go one hop | `TickSpeeds.speeds` |
| A node at rest needs two of the six spacetime ticks | `RestTicks.rest_ways` |
| Nodes in step have no distinction in their tick | `TickCount.in_step` |
| One tick stands still and is at a right angle to all of spacetime. Light on the spacetime D₄ passes it with no change on either side. No other tick has this. If each reflection is allowed it turns quarks into leptons. If a meeting must keep the charge, matter passes it with no event too, so it is a candidate for a dark record | `QuietNode.quiet_tick`, `light_passes`, `only_quiet`; `ParticleAction.DarkStep.quiet_changes`, `ParticleAction.ChargeMeeting.quiet_idle` |
| A rule that is the same for each half turn serves the three axes of space and never the axis of rest | `AllAxes.three_axes`, `own_axis`, `rest_stays` |
| Single vector carriers have no transverse wave along an axis, for any mixing at a site. Spinor carriers have two | `AllAxes.no_transverse`, `transverse` |
| A tick of spacetime that splits into two spinor carriers holds a message: their offset, one of four links at a right angle to the tick. With the sign of reading it has two free numbers | `LinkMessage.split_iff`, `four_messages`, `two_states` |
| The two carriers can pass or exchange. With the exchange they stay together, keep the message and go along the tick | `LinkMessage.only_two`, `goes`, `parts_go` |
| A place that keeps only the electric part of its messages cannot tell the two ways of a message. With the magnetic part all 24 are different | `PlaceRule.reversed`, `label` |
| Messages that meet can pass, or turn at the same price with the same two totals | `PlaceRule.crossing`, `head_on`, `same_price` |
| The two totals flow through each other with equal weight in all directions. This is the form of Maxwell's equations, with a quarter of a hop for each tick | `PlaceRule.moments` |
| A message is a jump from a line that goes back to a line that goes forward. A place has 16 lines for one label, so it holds eight messages. A full place has no electric part | `PlaceRoom.jump`, `full_dark` |
| Each message carries the two totals through each other, so the speed of light does not depend on how full a place is | `PlaceRoom.own_flow`, `flow_sum` |
| One message in an empty place makes light, if its state is an amplitude. The update loses nothing and keeps both totals | `PlaceWave.mix_twice`, `keeps_el`, `keeps_mag` |
| A node loads its place by the same amount at rest and in motion. Its field moves with it, and the correction for the travel time goes as `1/c²` | `MovingPull.same_load`, `field_moves`, `steady` |
| Charges of both signs cancel on a closed lattice, so the electric force does not act on the growth of the whole | `MovingPull.charge_cancels` |
| **A link has the six pillars.** Whatever roots its ends take, they meet at every second tick, and the message goes along `r`. Its two readings are opposite if its account stays finite | `LinkPillars.link_pillars`, `held`, `both_at`, `signed` |
| The two ends cannot part unless one more minimum comes in | `LinkMeeting.apart_costs`, `no_parting` |
| Two messages that change partners keep the sum of the messages and not always the sum of the areas | `LinkMeeting.sum_kept`, `area_change`, `turns` |
| A free carrier gives off no message. It can take the place of an end with the same label, and then the message goes on changed | `LinkMeeting.no_lone`, `three_others`, `takes_place` |
| A split of twice the least cost is free, in 7 ways that are alike | `Splitting.free_iff`, `Split.even_split`, `split_entangled` |

## The words

| Word | What it is here |
| --- | --- |
| Address | A vector of E8. Nothing has to be there |
| Root message | A step of the least cost. A tick is one that moves the clock by one |
| Channel, cell | One register `X × C` of the reference machine |
| Held record | An `AdmittedExecution`: a state, an update and a reading with six pillars |
| Persisting node | A held record with its reference |
| `I`, `J`, `K` | Over all pairs: the squared distances, the trend, the squared relative steps |
| `H`, `q₀` | `a'/a` and `−a a''/a'²`. Units `8πG = 1` |

## The six pillars

Candidate readings. The system is a set of nodes, and its state is their differences.

| Requirement | Pillar | Between meetings | In a meeting |
| --- | --- | --- | --- |
| Finiteness | Capacity | Finitely many differences cost less than a bound (`Relative.pair`) | The least cost is 2 (`Splitting.least`) |
| Finiteness | Margin | No reserve is needed with no disturbance (`MinimumMargin.optimalGain`) | Joined nodes are one minimum away from parting (`Splitting.minimum_whole`) |
| Conservation | Map | Each node keeps its step (premise) | The sum of the steps is kept (premise) |
| Conservation | Protocol | Different steps drift apart, which is `Pillars.decoherence` | The overlap is kept (`Meeting.kept_overlap`) |
| Causality | Governor | A tick is a forward step (`TickCount.forward_one`) | Only an overlap of `-1` lets two join (`Meeting.fuse_iff`) |
| Causality | Toll | One event for each tick | Falling in step costs at least one minimum (`Meeting.in_step_price`) |

## Premises

| Premise | Used in |
| --- | --- |
| Only differences are states. A step costs its norm | All of account A |
| The distance in space is what the slice roots of the clock-aligned D₄ see | `Space` |
| A meeting keeps the sum of the steps. Two nodes that join count as one | 3, 9, 10 |
| Nodes change their steps only where they are together | 3 |
| A carrier acts by the reflection in its own root, and gives off a copy | `SplitRecord`, `OwnTurn` |
| A record is where its phase is stationary, and a spectral line follows its phase | 4 |
| The field equation moves the wave, one hop for each tick | `Redshift.front`; `E8Action.TimeSign` |
| All nodes start at one place | 5 |
| Nodes pull each other as the inverse square. The static round load of `E8Action.CapacityMetric` has such a potential | `OneLaw` |
| Volume counts events | Account B, and the gravity law of `E8Action` |
| The rule at a site is linear in second differences | `Growth`; `E8Action.FreeFall` |
| The start is alike at every site, or repeats on some large scale. A site has finitely many states | `Alike`, `Region` |
| Energy is phase for each unit of time | `Waves` |
| Forward support is a separate reading (SCOPE, Forward split support) | `Seed`, `RestTicks` |
