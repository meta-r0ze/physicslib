# E8Transitions — overview

Units: `8πG = 1`. `a` is the length factor, `H = a'/a` is the growth rate, `n = ln a`.

## In short

| Question | Answer | Where it is proved |
| --- | --- | --- |
| Can a history go on without repeating? | Only by growing without bound, in both directions of time | `PersistenceMechanics.Growth.repeat_or_grow`, `both_ends` |
| Can a growing world obey PM? | Yes, with one direction bit | `PersistenceMechanics.Turning` |
| What does growth do to space? | `3H² = ρ + Λ`, with one constant `Λ` | `Growth.expansion_law` |
| What wins as it grows? | The part that thins slowest | `Shares.slowest_wins` |
| What is E8? | The pattern that the differences between persisting nodes follow. It is fixed. It is not a thing that nodes sit on | `E8Substrate.Main.persistence_selects`, `Relative` |
| What grows? | In E8, the difference between nodes that take different steps and keep them | `Relative.apart`, `scaling` |
| What grows in space? | The distance between nodes whose steps differ in space, while they keep them. Some differences grow in E8 only | `Space.scaling_in_space`, `hidden_growth` |
| How fast can space grow? | By at most two hops for each tick. So never faster than in proportion to time for good | `Space.spread`, `no_faster` |
| Who pays? | Nobody. The steps cost the same at every tick | `Relative.ticks_part` |
| Is that the growth of the expansion law? | No. One is motion in a space that does not grow. The other is a change of the measure of space | `TwoAccounts.one_event`, `curvature_differs` |
| What does a signal between two such nodes show? | For long waves, a ratio of clocks that depends on their relative motion only, and does not change with time. For one root each, `1/2`, `1` or `2` | `Redshift.relative_only`, `no_drift`, `TickSpeeds.single_ratios` |
| Can a meeting stop it? | A meeting of two ticks keeps the size of the relative step. It can turn it, so the distance can shrink | `Meeting.kept_rate`, `Space.rate_kept`, `swing_returns` |
| And if nodes meet only where they are together? | Then the mean distance grows in proportion to time, whatever turns there are | `Spread.spread_law`, `ticks_spread` |
| Do the steps settle? | Yes. After a finite time no step in space changes. From one place, none changes after the start | `Spread.settles`, `never_again` |
| Does volume need more nodes? | No. Four nodes are enough, and their volume grows as `n³` | `Volume.volume_law` |
| Must anything grow? | No. Two carriers at one site, under one symmetric rule, are a closed world of two states. It is smaller than each start that grows | `ClosedStart.small_world`, `small_symmetric`; `Still.still_world` |
| What is the weakest start for growth? | Two nodes that differ in one step in space. PM permits it and does not force it | `Still.lasting_iff` |
| Which start prefers no direction? | One that stands still, or one that opens in three dimensions. The least such frame is the tetrahedron | `Still.still_or_open`, `Seed.least_frame` |
| Can one message open space? | Its parts can. The sum alone fixes the tetrahedron. Only a seed of cost `20` can open without a choice. That seed cannot wait, if the world is closed | `Seed.seed_opens`, `Opening.needs_dear`, `ClosedStart.uniform_must_open` |
| Can the growth speed up? | The mean length can bend up. It never beats proportion to time for good | `Quadratic.bend`, `length_bound` |
| Can one node become two? | Not from one tick, and not by the known updates. A stored tick can be used up for it, once | `Birth.one_stays_one`, `native_cannot_copy`, `free_birth` |
| Does PM force more nodes? | No. A finite closed world with enough Margin lasts for ever | `Birth.closed_world` |
| Why is the squared step kept? | The sum of the steps is kept in E8, and an address can count each of the three kinds of tick | `StepCharge.kinds`, `kinds_kept` |
| Can two nodes stay together? | Yes, if they join. This gives back one minimum and needs a step across both D₄s | `Meeting.fuse_iff`, `fuse_needs_bridge` |
| Can exact, alike empty space pick a place to act? | No | `Alike.no_single_place` |
| How large is `Λ`? | Zero, if lengths are distances on E8 and the load thins out. Else open, with `Λ ≥ 0` | `Ceiling.lambda_zero`, `Region.lambda_nonneg` |

## Growth as differences

E8 need not be a thing that nodes sit on. It is the pattern that the differences between persisting nodes follow. Here the state of two nodes
is their difference.

| Result | Theorem | Meaning |
| --- | --- | --- |
| PM holds | `Relative.pair` | The difference obeys the three requirements, whatever steps the nodes take. |
| In step | `Relative.together` | The state repeats at every tick. |
| Out of step | `Relative.apart`, `ticks_part` | The difference never comes back and grows without bound. The steps cost the same at every tick. |
| At rest | `Relative.rest_parts` | The two halves of rest part to opposite sides in space. |
| All alike | `Relative.scaling`, `distance` | Nodes that start together and keep their steps part in proportion to their difference. The rate falls as `1/n`. |

This growth adds no node, and no step pays for it. The cost that grows is the cost of the configuration. The cost of the messages is kept.
These are two different costs (SCOPE, Growth inventory and balance).

## In three directions

The norm in E8 is not the distance in space. Space is what the twelve slice roots see.

| Result | Theorem | Meaning |
| --- | --- | --- |
| Three directions | `Space.axis_right`, `axis_ticks`, `space_points` | The slice roots span three directions. One hop is the step of a spacetime tick. The places are the points whose three numbers are all even or all odd. |
| No root preferred | `Space.slice_metric` | The squares of the twelve overlaps add up to the squared distance, eight times over. |
| Invisible | `Space.invisible_iff`, `clock_invisible` | Both clock vectors, the tick count and the internal D₄ do not show in space. |
| Never more than E8 | `Space.far_le` | The distance in space is at most the distance in E8. |
| Hidden pairs | `Space.hidden_pair`, `hidden_growth` | The 22 ticks give 11 steps in space. Two ticks with one step differ by the clock vector `cu`. Such nodes part without bound in E8 and never in space. |
| Hubble's law | `Space.scaling_in_space` | Nodes that start together and keep their steps part in space in proportion to their distance. |
| Kept in a meeting | `Space.charge`, `rate_kept` | One address reads the squared step in space of each tick, so its sum is kept. Ticks in and ticks out keep the rate of parting in space. |
| Not kept for others | `Space.rate_can_change` | Other forward messages of the least cost can change it. |
| Kept rate, bounded distance | `Space.swing_returns` | Two nodes that exchange steps at each tick return after two. This obeys PM. |
| Met once | `Space.contact_once` | Nodes that part from one place and keep their steps do not meet there again. |
| Speed limit | `Space.one_hop`, `reach`, `rate_limit` | A forward message of the least cost moves at most one hop. |
| Spread | `Space.spread`, `spread_reached`, `no_faster` | After `n` ticks a finite collection is at most `D + 2n` hops wide, whatever turns and meetings there are. Two opposite ticks reach this. |
| Jumps | `Space.jump` | The rate can go from nothing to the most in one tick. The limit is on the distance and the rate, not on the change of the rate. |

Growth faster than in proportion to time, for good, needs one of these to fail: the collection is finite and fixed, each step is one forward
message of the least cost for each tick (`tickless_faster`), the clock is shared, and the measure of space does not change. `Growth.expansion_law`
changes the last one.

## Two accounts of growth

`Relative` and `Space` have fixed nodes that move in a fixed space. `Growth` has nodes that keep their places while the measure of space changes.
They are two systems.

| Result | Theorem | Meaning |
| --- | --- | --- |
| If they were one | `TwoAccounts.linear_forces`, `linear_ratio` | A factor `C t` needs `ρ = 3/t² − Λ` and `p = Λ − 1/t²`. At `Λ = 0` this is `p = −ρ/3`. |
| The algebra allows it | `TwoAccounts.linear_allowed` | Such a load is kept. |
| Pressure of a ledger | `TwoAccounts.ledger_law`, `only_linear` | A total that grows as `tᵏ` fits only for `k = 1` and the size `3 C³`. |
| No ledger fits | `TwoAccounts.arrangement_work`, `no_carrier` | The steps have `k = 0`, the arrangement `k = 2`, new nodes at one price `k = 3`. Carriers have no pressure below zero. |
| Where they part | `TwoAccounts.one_event`, `not_one`, `nodes_needed` | Volume counts events in `Growth`. Then fixed nodes with one event for each tick give the factor `1`. The factor `C t` needs `(C t)³` times the nodes. |
| Two spaces | `TwoAccounts.relative_is_still`, `curvature_differs` | The space of `Relative` has no curvature. The factor `C t` on flat slices has `−3/t²`. |
| Own clocks | `TwoAccounts.own_clocks` | With a light-cone clock for each node, the motion reads as a factor `τ` with no load, on slices that are not flat. |
| What the law rests on | `TwoAccounts.carriers_expand` | For kept carriers the law of the load follows. The trace-free equation stays a premise. |

## The kept square of the step

`hop` overlaps each tick by the square of its step in space.

| Result | Theorem | Meaning |
| --- | --- | --- |
| What it counts | `StepCharge.kinds`, `hop_from_kinds` | Ticks are still, go `√3/2` of a hop, or go one hop. Each kind has an address that counts it. `hop` is `3` times the second and `4` times the third, up to `still`. |
| What is kept | `StepCharge.kinds_kept` | If ticks go in and ticks come out with one sum, the number of each kind is kept. |
| The freedom | `StepCharge.freedom`, `cost`, `least` | The addresses are `hop + n still`, at the cost `98 + 2n²`. Only `hop` has the least cost. |
| Its parts | `StepCharge.parts` | None in space, `2 rest` in the spacetime D₄, cost `82` in the internal D₄, trivial glue key. |
| Where it fails | `StepCharge.spacetime_only_forward`, `few_roots` | It works for 38 of the 240 roots. On the spacetime D₄ it is the clock step. |
| Paths | `StepCharge.charge_sum`, `repeat_step` | It reads the sum of squares from the end of the path. The square of the sum is `n²` against `n`. |
| Cross terms | `StepCharge.parting`, `parting_kept`, `square_le` | `n` times the charge less the square of the sum is the total rate of parting over all pairs. A meeting of any number of ticks keeps it. |
| Blind to speed | `StepCharge.blind` | `4` for each spacetime tick, at rest and at every speed. |
| Motion and inside | `StepCharge.same_motion`, `split_cost` | One motion can go with two internal parts. |
| No ledger | `StepCharge.grows`, `pairs_cancel` | It grows as the ticks along a path, but over all differences it adds up to zero. |

## The shift of a signal

Two nodes keep their steps. One sends fronts at equal steps of its own clock. The other counts them with its own clock. `K` is the ratio of the
time between arrivals to the time between emissions.

| Result | Theorem | Meaning |
| --- | --- | --- |
| Own clock | `Redshift.packet_speed`, `phase_at_place`, `own_slow` | The phase read at the place of a record turns at `m²/E` for each tick. A moving record counts less. |
| Two fronts | `Redshift.front`, `arrivals` | The ticks between arrivals are `(1 − u)/(1 − v)` times those between emissions. |
| On E8 | `Redshift.tick_arrivals` | The same, exact, with a tick as the message. |
| Measured ratio | `Redshift.relative_only` | `K² = (1 + w)/(1 − w)`. Only the relative speed `w` counts. |
| Tick counts as clocks | `Redshift.tick_clock_sees_rest` | The ratio then depends on who rests: `4/3` or `3/2` for one relative step. |
| Shift alone | `Redshift.in_step_none` | Records in step have no shift at any distance. |
| One start | `Redshift.family`, `no_drift`, `intervals` | Each pair has one `K` for all time, and every duration is stretched by it. |
| Shift and distance | `Redshift.echo_law` | Distance by echo is `(1 − 1/K²)/2` of the receiver's time. |
| The rival law | `Redshift.tick_law` | With tick counts as clocks and the receiver at rest it is `1 − 1/K`, and `K < 2`. |
| One root each | `TickSpeeds.speeds`, `one_hop_iff`, `single_ratios` | Two of the 22 ticks stand still in space, eight go `√3/2` of a hop, twelve go one hop. Only the twelve can be light. The ratio is `1/2`, `1` or `2`. |
| Two slow roots | `TickSpeeds.slow_no_shift` | Nodes of one root that can both keep time show no shift. |
| Words of ticks | `TickSpeeds.word_speeds` | Along an axis the mean speeds are the rational numbers from `−1` to `1`. |
| Motion or stretch | `Redshift.as_stretch` | `Waves` gives the same `K` if the factor is own time. The shift does not tell them apart. |

### What is exact

| Status | Theorems |
| --- | --- |
| Exact for E8 roots and words of ticks | `tick_arrivals`, `tick_clock_sees_rest`, all of `TickSpeeds` |
| Exact for paths, with no claim that a record follows one | `arrivals`, `own_sq`, `own_pos`, `family`, `no_drift`, `intervals`, `meets_back`, `echo_law`, `tick_law` |
| Exact algebra of `E² = p² + m²`, so long waves only for the records in this repo | `packet_speed`, `own_rate`, `own_slow`, `phase_at_place`, `speed_lt`, `stretch_eq`, `relative_only`, `in_step_none` |
| On the premise that the field equation moves the wave | `front`, and with it each reading of the above as a shift of light |
| On the premise of a kept step label | `as_stretch` |

No theorem in `Redshift` is exact for a maintained record. `ParticleSubstrate.RecordMotion` says how such a record moves: it is a mode with no place, it counts `E`, and
its speeds end below one.

## Meetings

Two nodes take the steps `r` and `s` and meet. The sum of the steps is kept.

| Overlap `r · s` | What can come out | Theorem |
| --- | --- | --- |
| `2` | They are in step and stay so | `TickRecord.in_step_blind` |
| `1` | The same two steps | `Threshold.narrow` |
| `0` | Two steps at a right angle, in 7 ways | `Threshold.right_angle` |
| `-1` | Two steps with the same overlap, or one step for both. To join gives back one minimum | `Threshold.wide`, `Meeting.fuse_iff` |

| Result | Theorem | Meaning |
| --- | --- | --- |
| The relative step keeps its size | `Meeting.kept_overlap`, `kept_rate` | If two come out, their relative step has the same norm in E8. It can turn. |
| Not in step by themselves | `Meeting.never_in_step`, `in_step_price` | To fall in step, a third message has to carry the difference away, and at least one minimum is paid. |
| Who can join | `Meeting.spacetime_never_fuses`, `fuse_needs_bridge` | Steps in spacetime alone never join. One of the two has to be a step across both D₄s. |
| Joined nodes stay joined | `Splitting.minimum_whole` | The joined step has the least cost, so it costs at least one minimum to part them. |

So nodes that step in spacetime alone never join. Whether their distance goes on growing depends on how meetings turn their steps. Nodes with a
step across both D₄s can join and stay together.

### Meetings at one place

A fixed finite collection. Only nodes at one place can change their steps. The sum of the ticks at each place is kept. Sums go over all pairs.

| Result | Theorem | Meaning |
| --- | --- | --- |
| A tick | `Spread.moves` | `size' = size + 2 trend + rate`, `trend' = trend + rate`. |
| A meeting | `Spread.meeting_keeps` | It keeps `trend` and `rate`, for any number of nodes and any number of meetings at once. |
| The law | `Spread.spread_law` | `sizeₙ = size₀ + 2n trend₀ + n² rate`. |
| For good | `Spread.not_bounded`, `linear` | With a relative step it passes every bound, and `size / n²` tends to `rate`. |
| On E8 | `Spread.tick_meets`, `ticks_spread` | Ticks that keep their E8 sum at each place meet both conditions. |

| Lag | `Spread.lag_kept` | The squared difference between the relative positions and `n` times the relative steps, over all pairs, is `size₀` at all times. |
| From one place | `Spread.from_one_place`, `never_again` | Each relative position is `n` times the relative step, and no step in space changes after the start. |
| Late meetings | `Spread.meet_bound`, `least_gap` | Nodes together at tick `n` have `2n² (relative step)² ≤ size₀`. Two different steps differ by at least `√3/2` of a hop. |
| They settle | `Spread.settles`, `late_separation` | No step in space changes at a tick `n` with `3n² > 2 size₀`. From then on all distances grow in proportion. |
| What stays free | `Spread.labels_swap` | Two nodes with one step in space can exchange their labels. |

| If this changes | What fails | Theorem |
| --- | --- | --- |
| Meetings act at a distance | `trend` is not kept, and two nodes can hold each other | `Spread.apart_changes`, `Space.swing_returns` |
| Two become one | The collection is not fixed. One node has no rate | `Spread.one_has_no_rate`, `Meeting.fuse_iff` |
| Motion goes inside, by other forward messages | `rate` is not kept | `Space.rate_can_change` |
| The measure of space changes | The rule for a tick | `Growth.expansion_law` |

So the steps are a result and not a premise, after a finite time. The first steps are still a premise. No start stays bounded if two steps differ in space.

This is elastic spreading in a space that does not grow. It says nothing on `Λ` or on the number of nodes. That nodes meet at one place only is a premise.

## Volume between nodes

| Result | Theorem | Meaning |
| --- | --- | --- |
| Smallest frame | `Volume.four_even`, `frames_open` | Four ticks to the corners of a tetrahedron: no total step, no preferred direction, a volume. |
| Six ticks | `Volume.six_even`, `six_one_orbit` | The six spacetime ticks have the same properties. |
| Allowed, not forced | `Volume.not_forced` | The slice reflections take a frame to itself. A collection of ticks that stay has the symmetry too, and no extent. |
| Growth | `Volume.vol_grows`, `volume_law` | `n³` from a common start, with the number of nodes fixed. |
| From inside | `Volume.from_distances` | The six distances fix it. |
| Between them | `Volume.empty_inside`, `address_there` | Addresses with no node. Nothing needs a record there. |
| Events | `Volume.events_thin` | `N n` events against a spacetime measure of order `n⁴`. |

| "Volume counts events", read as | Fixed nodes that part |
| --- | --- |
| Addresses in a cell of spacetime, which are possible events | Agree. The measure stays one for each cell |
| Events that take place | Disagree. They get ever thinner |
| Sites of a filled lattice, over time (Paper II, `CountedEvents`) | Asks for a population that E8 does not supply |

Nodes can measure distance, and from it volume, with messages. They cannot count events where no node is. So the relational account is the one that can be read from inside. `Growth` changes the measure of a cell, and needs a premise beyond differences of nodes.

## A world that does not grow

| Result | Theorem | Meaning |
| --- | --- | --- |
| No relative step in space | `Still.still_iff` | All nodes take one tick, up to the label `cu`. |
| What it keeps | `Still.still_keeps`, `label` | Each difference in E8, up to a multiple of `cu`. The label shows in the sector key only. |
| All in step | `Still.in_step_fails` | The differences do not change. As a closed world it is static. |
| Labels exchanged | `Still.still_world`, `still_persists` | It persists in two states and has the six roles. Nothing grows, in space or in E8. |
| Weakest start for growth | `Still.lasting_iff` | One relative step in space. All ticks have it or none has it. |
| Cost | `Still.cost_blind` | A difference in label and a difference in space both cost one minimum at least. |

**Growth in space is permitted. It is not forced, and cost does not select it.** With no preferred direction there are two cases: still, or open in three dimensions (`Still.still_or_open`).

## The seed

| Result | Theorem | Meaning |
| --- | --- | --- |
| The sum fixes the picture | `Seed.forced`, `seed_opens` | A message of tick count `4`, blind to `wall` and with no part in space, comes apart into forward roots in one picture only: one to each corner of the tetrahedron. |
| One way | `Seed.one_way` | The sum of `Volume.four` has one decomposition into forward roots. |
| Costs | `Seed.sixteen`, `no_stage_pays` | The sum costs `12`, `14` or `20`, the parts `8`. No stage pays. |
| From inside | `Seed.inner_seed` | A seed of cost `12` lies in the internal D₄. |
| Six ticks | `Seed.six_seed`, `six_not_forced` | Their sum is `3 rest`, and it can open on a line too. |
| Least frame | `Seed.least_frame` | Up to six nodes: four corners, six ends, and four corners with nodes that stand still. |
| Volume only | `Seed.cheap_volume` | With no demand on direction, a sum of cost `8` is enough. |
| Rate | `Seed.sum_decides` | The sum and the number of ticks decide if they part. |

### Where the cost of a seed goes

The seed `X = (0,1,0,2,3,0,0,0)` costs `12`. Its four ticks cost `8`.

| Question | Answer | Theorem |
| --- | --- | --- |
| Can silent roots carry the `4`? | Yes. Two of them, with a right angle at each split | `Release.trees`, `Tree.square_keeps` |
| Is the picture then still fixed? | No. The tetrahedron, a line, a plane and other volumes all occur | `tetra_tree`, `line_tree`, `plane_tree`, `other_tree` |
| Can the ticks all stay together? | No | `never_flat` |
| When is it the tetrahedron? | If the silent roots together do not move in space. A zero sum is enough | `resting_opens`, `closed_opens` |
| Does PM force this? | No. PM, the kept sum and the kept cost permit all four | `pm_permits_all` |
| What does force it? | The premise that all that carries a part of the sum is a node that takes one forward root. A clock alone is not enough | `residue_no_node`, `all_clocks_open`, `clock_not_enough` |
| Is the `4` work? | No. It is the overlap of the ticks. One node in turn and four nodes side by side pay the same bill | `cross_terms`, `same_bill` |
| Are silent operations needed? | Only if the quadratic cost is kept exactly. PM does not ask for it | `balance_needs_silent`, `pm_permits_loss` |
| Does a known update split the seed as one value? | No | `stays_whole`, `seed_kept` |

### Can it open without a choice?

| Question | Answer | Theorem |
| --- | --- | --- |
| How many labelled frames has a seed? | Cost `12`: six. Cost `14`: four. Cost `20`: one | `Opening.counted` |
| Which frames do all slice reflections keep? | Those with one label, so those of cost `20` | `same_label_iff` |
| Can the seed of cost `12` open by a symmetric rule to one frame? | No, in no symmetric background | `cheap_cannot`, `needs_dear` |
| Can a seed of cost `20`? | Yes. It has one way, and it is symmetric | `dear_opens`, `Seed.one_way` |
| And with two silent roots? | Two symmetric sets, one for each label. They have no right-angle tree, and the reflection in `cu` exchanges them | `only_two`, `no_right_angle`, `clock_swaps` |
| What does Closure give for the six? | Equal shares. It does not say if they are amplitudes or chances | `equal_amplitude`, `equal_chance` |

### Can the machine part four channels?

The kept number is the number of occupied **cells** (a site and a label). The number of occupied **sites** is not kept.

| Update | Sites from one site | Theorem |
| --- | --- | --- |
| One reference tick | Two for a live and a record channel, three at most | `E8Action.SiteSeparation.ring_separates`, `three_reached` |
| Any word of ticks | Three at most | `together`, `at_most_three` |
| Three ticks with root events between | Four, at any four places with the sum zero | `four_places`, `tetrahedron_reached` |
| A packet hop | One | `packet_together` |

The four ticks of a seed of cost `20` are four carriers of one spinor class, at right angles (`Opening.channel`, `one_register`). The label-dependent routing of the machine is for the vector class.

### Where does a spinor carrier go?

| Question | Answer | Theorem |
| --- | --- | --- |
| Which forward ticks do the symmetries of a carrier keep? | Those that stand still and those along its own place. The opposite way is not forward | `OwnRoute.own_or_still`, `never_back` |
| Which rules prefer no corner? | All four stand still, or all four go their own way, each with one of two labels | `rules`, `both_rules` |
| Does a forward clock mean a step in space? | No | `stay_facts` |
| When is the step forced? | If a difference of place has to change. For four carriers of one label this follows if the world is closed and not static, and the carriers stay forward roots with a kept sum | `forced_iff`, `ClosedStart.uniform_must_open` |
| Does triality give the routing? | No. Programs of the vector class send opposites to one site, and no relabelling keeps the clock | `not_relabelled`, `relabel_breaks_clock` |
| What does the step do? | One site becomes four, and the start site is empty. The inverse brings them back | `opens`, `opens_back` |

### All six frames at once

| Question | Answer | Theorem |
| --- | --- | --- |
| Is there a state that prefers none of the six? | Yes, with one tick at each corner in each of them | `CoherentOpening.normal`, `kept`, `one_each` |
| What keeps the six apart? | The labels of the ticks. Six levels at least, and three labels hold them | `six_levels`, `three_labels` |
| Can the known events make it from one frame? | No gate that permutes the six can | `cannot_reach` |
| Can space tell them apart? | No. The cost of a difference in E8 can | `space_blind`, `cost_sees` |

| Seed | Needs | Does not need |
| --- | --- | --- |
| Cost `12` | An entangled state of the labels at the start, or a coherent opening. It has to be kept | A label |
| Cost `20` | One label, which is one bit | Coherence |

**Open:** why the four channels of a seed are at one site at the start, and what makes a parted channel a record that lasts.

## Does a closed world have to grow?

**No. PM on E8 admits both.**

| Question | Answer | Theorem |
| --- | --- | --- |
| What does the paper ask? | That the system is not static. For a closed system that merges no states, one change means a change at each tick. For a part it does not | `CausalityReadings.once_is_always`, `part_can_wait` |
| Is the state the differences of place? | No. At one site they are all zero and they stay zero. The carriers are part of the state | `ClosedStart.zero_stays` |
| Does the rule need a program from outside? | No. Each node takes its carrier as its step | `move`, `move_injective` |
| What is the smallest closed world found? | Two carriers that stand still in space, with the two labels. Two states in turn. State and rule prefer no direction | `small_world`, `small_symmetric`, `small_changes` |
| Can one carrier do it? | Not if the sum is kept | `one_is_static` |
| Which starts to four corners can wait? | Those with labels of both kinds | `labels_can`, `mixed_waits`, `odd_hides` |
| Which cannot? | Those with one label, the seeds of cost `20` | `uniform_must_open`, `uniform_grows` |

| The growing world needs | Source |
| --- | --- |
| Something changes | The paper: not static |
| No corner is preferred by the rule | Closure |
| Forward roots with a kept sum | The premise of a meeting. PM does not give it |
| Four carriers of one label at one site | The start. **Not derived, and cost does not prefer it** |

### Can a world turn its own labels?

| World | Answer | Theorem |
| --- | --- | --- |
| By events inside one sector | No. They keep the sector key, and the two labels have different keys | `OwnTurn.sector_cannot` |
| Two still carriers | Yes. Three root events, and the roots are the carriers themselves. Either can go first | `own_turn`, `either_first`, `runs_itself` |
| Four carriers of one label | No | `uniform_cannot` |
| Four carriers, two of each label | No. It needs an event from outside | `mixed_cannot` |

**Premise:** a carrier acts on what it meets by the reflection in its own root (`SplitRecord`).

## The rate of growth as a number

| Number | Value of the law | Theorem |
| --- | --- | --- |
| Rate times age, `H₀ t₀` | `1`, from one place, at all times | `Observer.growth_rows`, `hubbleAge_eq` |
| Slowing, `q₀` | `0`. For any start `−D/(J + tK)²`, never positive | `deceleration_eq`, `slowing_general` |
| Does the first need the clock of a record? | No. Both clocks give `1` for small shifts | `either_clock` |
| Does the second? | Yes, and a law of brightness | `second_differs` |
| Does the unit of time matter? | No, for both. Only a clock that drifts against the nodes would matter | `units` |
| What does an astronomer read from brightness, if nothing slows? | `4 − 2p` with own time, `3 − 2p` with tick counts, where the shift makes the distance look `K ^ p` times as large | `brightness`, `read_values` |
| Which clock has a slow record? | Own time, to the order that is needed: its phase runs slow by `v²/2` | `ParticleSubstrate.Packet.clock_slow`, `packet_shift` |
| Are there pairs with a small shift? | Not among settled ticks. The least relative step is `√3/2` of a hop. Groups can have one, see below | `no_slow_pair`, `SlowRecord.slow_as_wanted` |

`e8p` prints both beside the measured values, as rows that are not scored. The premises are in SCOPE (Cosmology).

### A record that is slow as a whole

**The short way.** A packet of the moving record is as slow as we want, and its width stays below any chosen share of the distance (`ParticleSubstrate.Packet.slow_packet`). It needs no ring, no trade and no names. The rest of this section asks what ticks alone can do.

A node never slows down. A group can: each node is fast, and the group drifts at the mean of the steps. The rule is a ring: move by the step you hold, then take the step of the next node.

| Question | Answer | Theorem |
| --- | --- | --- |
| How does a node take a step? | Three root events of the two steps, if their overlap is one | `SlowRecord.hand_over` |
| Does the ring stay together? | Yes, for ever. Two neighbours differ by one difference of steps | `neighbours`, `together` |
| How fast does it drift? | The sum of the steps, once for each turn | `one_turn`, `apart` |
| Can it stay where it is? | Yes. Four corner ticks | `at_rest` |
| Can it be slow? | Yes. `4m + 1` corner ticks drift at `√3/2(4m + 1)`. The reach is `√2` hops | `slow_itself`, `corners_reach` |
| Can two records be slow beside each other, with a reach below one hop? | Yes, as slow as we want | `slow_pair`, `slow_as_wanted` |
| What is the least difference? | `√3/2N` for two records of `N` steps | `grain` |
| Can it be done with meetings at one place only? | No | `must_reach` |

**Premises:** a node can take a step from another across less than one hop, and the ring is set at the start. E8 admits such rings. Nothing here says that it makes them.

| If records break | Answer | Theorem |
| --- | --- | --- |
| Does the growth law bend up? | Yes, by `−ΔK/K` at that time | `break_up` |
| Do the records part faster? | No. The centre of the pieces goes on as before | `centre_kept` |

### Does a bound record make itself?

The rule: move, then trade steps with the one node within one hop, if there is exactly one for both and the overlap is one. It sees places and steps only.

| Question | Answer | Theorem |
| --- | --- | --- |
| Does the rule lose anything? | No | `Trade.trade_twice`, `rule_injective` |
| Does it need names? | No | `nameless` |
| Do two nodes hold each other? | Yes, for ever | `pair_holds` |
| Can a pair form? | Yes. Three loose nodes come from far, two stay together for ever and one goes away | `formed` |
| Can a pair break? | Yes, by a third node | `broken` |
| Can something new last with nothing going away? | No. This holds for each update that merges no states | PM `Capture.no_entry`, `lasting_needs_loss` |
| How long does a thing last that lets nothing go? | At most as many ticks as it has states | PM `Capture.visit_ends` |
| Are pairs slow beside each other? | No. The least relative speed is `√2/2` of a hop for each tick | `pair_grain` |
| Do the slow rings of `slow_pair` run without names, from one place? | No, under no nameless rule | `ring_named` |

**The trade rule is a premise.** It is one simple rule, and PM does not single it out. With three nodes in reach it does nothing.

## Is there room for a constant rate?

| Question | Answer | Theorem |
| --- | --- | --- |
| Do new nodes make distances grow faster? | No. A new node starts one step from an old one, so any two are at most `D + 2n` hops apart | `Ceiling.from_start`, `births_no_faster` |
| Can a distance on E8 keep a constant rate? | No | `no_steady_rate` |
| What is `Λ` then? | `Λ ≤ 0`, and `Λ = 0` if the load thins out to nothing | `lambda_not_pos`, `lambda_zero` |
| Can distances speed up at all? | Yes, for a time. The speed has a top | `speed_has_top` |
| Do trades at a distance add speed? | Not at late times. The sum of the squares is the same | `trades_keep_rate` |

**Premise:** the length `a` is a distance on E8, and each step is one forward message.

### Speeding up is scatter

The steps are one common flow and the scatter around it. `K` is the sum of the two squares (`Flow.split`).

| Question | Answer | Theorem |
| --- | --- | --- |
| What is the slowing of nodes that keep their steps? | Minus the scatter over the flow, as sums of squares | `Flow.slowing_is_scatter` |
| And if all distances follow one law? | Then there is no scatter, and it is zero | `one_law_iff`, `one_law_no_slowing` |
| Can nodes that were held and are set free speed up? | Yes, while their distances do not follow one law | `slowing_is_scatter` |
| Can a sky with one law speed up later? | Not if `K` is kept, for the whole collection | `flow_le`, `no_push` |

## What the spreading law says by itself

`D = I₀K − J₀²`, and `a = √I`.

| On the ticks | Theorem | Between the ticks | Theorem |
| --- | --- | --- | --- |
| `D ≥ 0`, and it is kept | `Quadratic.spare_nonneg`, `spare_kept` | `a'' = D/a³` | `Quadratic.bend` |
| Least size at the tick nearest to `−J₀/K` | `least_tick`, `tie`, `outward` | `H² = K/a² − D/a⁴` | `smooth_law` |
| `a` never bends down, `a(n) ≤ a(0) + n√K` | `length_convex`, `length_bound` | `t H → 1` | `smooth_limit` |
| `n J/I → 1` | `tick_limit` | | |
| From one place `a(n)/a(m) = n/m` | `common_start` | | |

| One factor for all distances | Theorem | Meaning |
| --- | --- | --- |
| In three dimensions | `Quadratic.three_open` | `D = 0`. No turn and no speeding up. |
| In a plane | `plane_turns` | A square can turn, grow and speed up in one shape. |

The sign of `J` tells in from out, so no direction bit is needed (`back_odd`). E8 can reverse the relative steps of the six axis ticks and not those of the four corners (`axis_back`, `corner_no_back`).

## Can one node become two?

| Word | What it is here |
| --- | --- |
| Address | A vector of E8. Nothing has to be there |
| Root message | A step of the least cost |
| Channel, cell | One register `X × C` of the reference machine |
| Occupied cell | A cell that holds a value. The machine keeps their number (`NativeCarrierState.occupation_preserved`) |
| Held record | An `AdmittedExecution`: a state, an update and a reading with six pillars. `restRecord` is one |
| Persisting node | A held record with its reference. It is a relation already: without the hop to the reference its Protocol fails |

E8 is selected by a form on differences (`Vacuum.Substrate` has a rank and a matrix, and no population). So the selection needs no filled lattice. The reference machine does: its state gives a value to each cell.

| Question | Theorem | Answer |
| --- | --- | --- |
| One node alone? | `Replication.alone` (PersistenceMechanics) | With differences as states it has one state only. |
| Can the machine copy from one cell to another? | `Birth.native_cannot_copy` | No. Each cell reads one cell. A write needs a cell that reads two. Inside one address the root event does this (`Reproduction.root_writes`). |
| One tick into two? | `Birth.one_stays_one`, `number_kept` | No, if the sum is kept. |
| How many at most? | `Birth.clocks_le` | As many as the ticks that the sum counts. |
| A way to two? | `Birth.free_birth` | `rest` counts two ticks and becomes two nodes, at no cost. They are not copies of one another. |
| A copy? | `Birth.copy_by_meeting` | Onto a node that is there. Two before, two after, one more message without a tick, and one minimum to pay. |
| Onto nothing? | `Birth.blank_stays` | No. |
| Price of a difference | `Birth.birth_price` | At least one minimum. |
| What is the clean supply? | `Birth.supply_is_map` | A store of copies of the reference. It is not empty capacity. |
| Is it needed? | `Birth.closed_world` | For exact repair at each tick, yes. To last within the Margin, no. |

| Can the root event copy? | `Reproduction.root_writes` | Yes, one coordinate into another of the same address, at no cost. It makes no second address. |
| Onto a second address? | `Reproduction.copy_has_price` | Not at a kept total cost. |
| Is a copy needed for a new node? | `Reproduction.known_setup` | Not for what is common to all nodes. The form of E8 has no free bit. |
| Does PM keep the number of nodes? | `Reproduction.more_nodes_obey` | No. `number_kept` rests on the premise that a meeting keeps the sum. |

| Growth | Status |
| --- | --- |
| Possible | More nodes, up to the kept tick count. More distance, for each relative step |
| Forced by PM | A history that does not return needs states of ever greater cost (`Growth.repeat_or_grow` in PersistenceMechanics). It does not have to be more nodes. A finite closed world returns |
| Selected by Economy | Not more nodes: a free birth costs the same and a copy costs one minimum more. This compares message costs only |
| Differences alone | Yes, with no new node and no payment (`Relative.apart`, `Spread.ticks_spread`) |

## The six pillars

These are candidate readings. The system is a set of nodes, and its state is their differences. A meeting is a transition of it.

| Requirement | Pillar | Between meetings | In a meeting |
| --- | --- | --- | --- |
| Finiteness | Capacity | Only finitely many differences cost less than a bound (`Relative.pair`) | The least cost is 2 (`Splitting.least`), so a sum has finitely many outcomes |
| Finiteness | Margin | No reserve is needed with no disturbance (`MinimumMargin.optimalGain`) | Joined nodes are one minimum away from parting (`Splitting.minimum_whole`) |
| Conservation | Map | Each node keeps its step (premise) | The sum of the steps is kept (premise) |
| Conservation | Protocol | Different steps drift apart, which is `Pillars.decoherence` | The overlap is kept (`Meeting.kept_overlap`). To fall in step needs a third |
| Causality | Governor | A tick is a forward step (`TickCount.forward_one`) | Only an overlap of `-1` lets two join (`Meeting.fuse_iff`) |
| Causality | Toll | One event for each tick | Falling in step costs at least one minimum (`Meeting.in_step_price`) |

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

A split increases the number of messages. It is a meeting read backward.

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
| Time limits parts | `TickCount.forward_parts` | There is at most one forward part for each tick. |

## One node or two

Two ticks at a right angle are one node that takes both, or two nodes that take one each.

| Result | Theorem | Meaning |
| --- | --- | --- |
| Meeting both | `TickRecord.both_blind` | Exchanging the order of a fixed pair leaves the probe unchanged. |
| Meeting one | `TickRecord.one_tells` | A message that meets only one can tell, unless it is at a right angle to both. |
| In step | `TickRecord.in_step_blind` | A neighbour with the same tick records nothing. |
| Who records | `TickRecord.who_records` | Exactly a neighbour whose tick is one minimum out of step. |
| The record | `TickRecord.the_record`, `every_silent_root` | The neighbour falls in step and gives off the difference. These are the 22 roots that leave the clock alone. |

The two-minimum equal-input meeting has only the original two minimum outputs.

## A node at rest

| Result | Theorem | Meaning |
| --- | --- | --- |
| Every tick hops | `RestTicks.every_tick_hops` | Each of the six spacetime ticks also moves one step in space. |
| Rest takes two ticks | `RestTicks.rest_ways`, `rest_still` | Among the six, two opposite spatial hops cancel. Outside them even one tick can be spatially still (`internal_still_tick`). There are three ways, one for each axis. |
| At the tipping point | `RestTicks.rest_tips` | Rest costs twice the least cost. So it always has a free split into two nodes that go to opposite sides. |
| Neighbours | `RestTicks.overlaps` | Of the six ticks, four are one minimum out of step with a given one. So neighbours that can record are common. |

`RestTicks.pool_short`: nodes at rest cannot pay among themselves for one to fall in step. `wide_funds`: two further ticks that join can. `fair_backwards` excludes full nonzero fairness under forward support. `TickRecord.unordered_entangled` tests the unordered record on both live orders.

## Differences between places

| Result | Theorem | Meaning |
| --- | --- | --- |
| Growth of a difference | `Differences.difference_growth` | `δ'' + 2Hδ' = (ρ/2) δ`, for a round patch with the same count and the same `Λ`. |
| Matter era | `Differences.grows_with_size` | `δ` grows in step with `a`. |
| Dark-energy era | `Differences.frozen` | `a²δ'` is fixed, so `δ` stops growing. |

## Premises

- The distance in space is what the slice roots of the clock-aligned D₄ see (`Space`).
- A record is where its phase is stationary, its fixed step is that speed, and a spectral line follows its phase (`Redshift`).
- The field equation is the rule that moves a wave, one hop for each tick (`Redshift.front`; `E8Action.TimeSign`). `E8Action.TriangleTime` and `LinkRate` do not give it.
- Only differences are states. A step costs its norm. Nodes keep their steps between meetings (`Relative`).
- A meeting keeps the sum of the steps. Two nodes that join count as one (`Meeting`).
- A third message that meets a split falls in step with the end it overlaps (`SplitRecord`).
- The start is the same at every site, or repeats on some large scale (`Region`).
- A site has finitely many states (`Region`).
- Volume counts events (SCOPE, Events are counted, not named).
- The rule at a site is linear in second differences. `E8Action.FreeFall` shows that a strong field at a site
  is then a ripple in falling names.
- Forward support is a separate reading (SCOPE, Forward split support).
- Energy is phase per unit time.
