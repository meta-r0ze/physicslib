# E8Transitions — overview

All results by question, and how firm each is. The chain from the clock to many records is in the [README](README.md). The header of each module has its full list of results.

| Status | Meaning |
| --- | --- |
| **Settled** | Proved, on E8 or on PM alone |
| **On a premise** | Proved, if the named premise holds. The premises are at the end |
| **By number** | A calculation with checks, and no theorem |
| **Ruled out** | Tried, and shown not to work |
| **Open** | In [TODO](TODO.md) |

| Layer | What it is | Does it change? |
| --- | --- | --- |
| Addresses | E8, the pattern of the differences | No. It is fixed |
| Nodes | What is at an address and takes a step at each tick | A node keeps its step until it meets another |
| Records | Waves and groups on top of the nodes. Mass is here | Yes, smoothly |

# Part 1. Records

## What a transition is

**Four counts, and none gives the next** (`Division`).

| | What it is | Can its number change in a closed world? |
| --- | --- | --- |
| Occupied cells | Full carrier labels | No (`E8Action.NativeCarrierState.occupation_preserved`) |
| Occupied sites | Sites with a full cell | Yes, up to the number of cells (`Division.sites_le_cells`, `E8Action.SiteSeparation.separates`) |
| Separate records | Readings that follow their own rule and do not limit each other | No, if nothing is lost (`PersistenceMechanics.Population.same_number`, `Division.records_room`) |
| Held records | States that turn at one rate under their own update, with two parts that this update couples (`PersistenceMechanics.HeldRecord.Held`) | **Yes.** Light goes over to two of them, by number. `AdmittedExecution` alone does not count them (`Division.definition_counts_nothing`) |

**What is known of a held record:**

| Question | Answer |
| --- | --- |
| Which one is worked out in full? | The rest record of the two walls of one site (`E8Action.Execution.RestProtocol.restRecord`). Without the hop between the walls it fails (`restProtocol_needs_hop`) |
| Which are there in the silent step? | Each wave of matter with a mass (`RootHop.matter_held`) |
| Does it stay at a place? | No. A state at one place has all momenta, and each has its own rate (`OneToTwo.walk_not_at_a_place`, `wall_not_at_a_place`). The place of the rest record is put in (`place_is_given`). What is held is the relation of its parts (`PersistenceMechanics.HeldRecord.never_moves`) |
| Can two be entangled? | Yes, and each is a whole record. This costs nothing and saves nothing (`JointEnds`, `E8Action.Execution.JointRest`). The two of a pair are entangled if the packet has more than one momentum (`MixedStep.entangled`) |
| What does it cost? | `√(d² + 1)` for one refresh at rest. This is not `Z = α⁻¹`, which is the price of a minimal defect. An empty node has no price above the background (`E8Action.Execution.NodeBill`) |
| When does it fail? | If its phase for each tick is more than its lines hold (`PersistenceMechanics.Upkeep.regimes`). A turn of the clock gives room and no work, and room that is not used is gone (`reserve_is_clock`) |

## Which step?

The clock asks that its reading goes on by one at each tick. It does not ask for a hop (`ClockStep`).

| | Hop by a forward root | Hop by a silent root |
| --- | --- | --- |
| Which roots | Six, one for each way along an axis | The twelve slice roots, `√2` hops each (`ClockStep.silent_moves`) |
| What moves the clock | The hop itself, so it is forced | One step that stands still and that all take. It costs nothing (`TickCount.in_step`) |
| Is a bill kept? | No, if light goes over to a pair (`E8Action.OnePulse.forced_or_kept`) | Yes, for one pulse (`ClockStep.on_e8`, `RootHop.matter_step`) |
| Limit of one hop for each tick | Strict (`Space.one_hop`) | Not strict. The speed is a rate. What gets past `n` places falls off as `(B t)ⁿ/n!`, so there is a top speed all the same (`Reach.far_pulse`, `edge`) |
| Results that rest on it | `PairBirth`, `PairRecords.both_last`, `LinkShift`, `FullTurn`, `WholeTurnSlip`, and the top on the speed of the spread in Part 2 | `RootHop`, `SilentLight` |

**The forced hop is out, if a bill is kept** (`WhichHop.no_bill`). Let the links be anything with finitely many states, with any rule and any bill of their own. If the sum with the phase of matter is kept, no state of the links moves matter. This takes no number.

**What is left beside the common tick:**

| | Exact clock | One root for each act | Round to the next order, by number |
| --- | --- | --- | --- |
| The twelve silent roots (`only_twelve`) | Yes | Yes | No |
| With forward and backward hops beside the tick (`MixedStep.mixed_step`) | Yes | No (`not_one_act`, `no_word`) | Yes |
| All 24 roots of spacetime (`spacetime_step`) | No | Yes | Yes |

The twelve alone keep the parity of a place, so they leave space in two halves that never meet (`parity`).

**The other two give matter a fourth direction to go** (`OwnCount`). A carrier goes out and comes back to its place at another address (`other_address`), and a record at rest in space still moves along the extra count (`drifts`). It is not the own clock of a record: its mean stands still beside the tick, however the record moves (`no_own_clock`). With the twelve the place is the whole address (`place_is_all`). **So E8 takes the twelve, if a hop changes only the place, or if two charges can act on each other** (`EvenCount`). Waves that are even along the fourth direction do not show it, but on a count with no end they do not act on each other (`EvenCount.gone`).

**Forward hops without force.** Beside the common tick a forward hop is a move that does not touch the clock, and so is its opposite (`MixedStep.beside_silent`). So forward, backward and silent hops fit in one pulse with a kept bill (`mixed_step`), if a hop and its way back have one price (`rates_equal`). `ParticleSubstrate.WilsonRoots` is of this form.

**The whole-turn slip.** A tick keeps the phase only up to `2π`. So an event can gain a whole turn from the clock, or lose one (`WholeTurnSlip.requirements_allow`).

| Step | What the slip does |
| --- | --- |
| A hop is forced at each tick | It happens much: each event has a mirror that is a slip with the same amplitude (`WholeTurnSlip.mirror`). A vacuum does not last |
| Ordered parts with small turns | It is rare, by number on a chain that is not E8 (`tools/one_pulse.py`) |
| One pulse | It never happens (`E8Action.OnePulse.no_whole_turn`) |

**The silent step:**

| Question | Answer |
| --- | --- |
| Do the roots act in an order? | No order of the slice reflections is fair, but for the one that does nothing (`ClockStep.only_idle`). For the prices of the links this is not shown |
| What is the even term of matter? | As large as the odd one, if a root that moves is still a reflection (`RootHop.even_forced`) |
| How many waves of light go to rest? | Two, and at long waves they have one speed in all directions (`RoundLight.flux_ratio`, `no_mixing`). Three of six numbers at a place cost nothing (`SilentLight.flat_iff`), and one of these is a change of frame. Three more waves do not go to rest |
| Do two waves of light go over to a pair? | For ±q on x with y and z polarization, `SilentPair.formula` gives −iγ times 2A²·4√2 sin(q)/ω² for the specified link amplitudes. The contact vanishes. The two mass terms cancel. For 0 < m < π the initial and promoted spin pass the wall test (`held_channel`). When sin(m) vanishes the pulse loses wall coupling (`half_turn`). The triangle eigenvalue is 4(1−cos(q/2)). The script’s light normalization gives m² = 64 times that eigenvalue on shell |
| Does the pulse do it, past second order? | **Yes**, in the four sectors of `LightMatter`, for each strength of the light but zero (`PulseShare.some_tick`). The third power of the total has the part exactly, with no higher power of the strength (`cube`). The rates have to be below `π` for each tick |
| Does the pair come back in the full pulse? | **A part of it never does** (`OutForGood.pair_leaves`). The pulse goes on all the time, the pair can have any momentum, and the result holds to all orders. By number all of the light leaves if it has enough for the pair, and it stays but for a small part if not (`tools/pair_leaves.py`). The light is one state there, with a given coupling |
| And if the light moves too? | **The same.** Light and pair each have any momentum in one pulse. There is light, with no matter, a part of which ends as a pair that never comes back (`MovingLights.light_waves_leave`) |
| What of the three waves that do not go to rest? | They have one rate at rest, `16 √2` times the price of a hop (`HeavyLight.heavy_cost`). **One of them has enough for a pair, and ends as one for good** (`enough`, `lifts`, `heavy_ends`), if there is a charge lighter than half of it |
| How strong are the couplings? | A hop has to write its link (`E8Action.LinkWorld.must_write`), and light has the speed of matter. **So one number is left, `α`** (`OneNumber.prices`). Two opposite charges save `4√2 c α` over the distance, and their bound pair lies `α² m/(4 + m)` below two free ones (`pair_level`), which is `α² m/4` for a light record. The value of `α` is not derived there |
| Is this the impedance `1/Z`? | **On a reading, and only for the pull far away.** While light goes across once the pull turns the phase by `α`, at each distance, so with `α = 1/Z` one event takes `Z` crossings (`TwoStrengths.crossings`, `as_impedance`). The full lower waves yield to a field, so the price on the links is stronger than the far pull (`yields`, `far_less`), and not both are `1/Z` (`not_both`). By number `1/α` far is more by `0.451 + (2/3π) log (1/m)` for one kind of light matter (`tools/link_screening.py`) |
| Where does the coupling of light to a pair come from? | **From one unit on a link, two times.** With new names for the states, that keep the norm, the total has no first power left (`SecondOrder.renamed`, `names_keep`). The second is the sum over the states between, each with the mean of one over its two gaps (`amplitude_is`). It goes both ways alike (`second_both`). On the links this holds for each momentum of light and pair, also where the bills do not agree (`onLinks`), and it is the known one where they do (`as_before`). What is left over has the third power |
| Is this a coupling that `light_waves_leave` can take? | **Yes.** Along one axis it is one number for each pair of momenta, the same for both spins of the pair (`LinkPair.coupling_is`). It is smooth (`pull_smooth`), and not zero for a pair near rest (`value_at_rest`). So there is light on the links a part of which ends as a pair for good, with only the size of the coupling given (`links_make_pairs`) |
| And in three directions? | **Yes**, for a packet around each momentum along an axis, with room in all directions (`InSpace.matter_leaves`). If the light can go over to several pairs, each gets a part that does not come back (`leaves_in_space`) |
| When is a state held if there is a way out? | **It is held if and only if the way is closed**, for a weak coupling. If it costs less than each product, there is a state with one rate for the whole, for each strength, and the overlap with it never fades (`OpenOrClosed.closed_held`, `never_fades`). At a rate that the products can have there is none (`open_none`), and below them there is none either, if the coupling is weak enough (`below_none`) |
| How fast does an open state go? | **By an exponential law, and only the products with its own bill set the rate.** The pulse loses nothing, and the state follows from its own past alone (`HowFast.memory`). For the coupling `f h` and the time `τ/f²`, what is left of it goes to `exp(−2π ρ τ)` as `f` goes to zero, with `ρ` the density of the products at its bill (`decays`). So at the end nothing is left (`all_goes`). At a fixed coupling the corrections are not bounded |
| What if a charge pulls one of the products? | **Its wave is higher at the charge, and the state goes faster.** For a pull of one over the distance the square of the wave is higher by `2πη/(1 − exp(−2πη))` (`PulledWave.wave`, `height`). It is worked out from the law of the wave, with nothing else put in |
| What light does a charge give when it starts to move? | **The empty wave gets `n` units with the part `exp(−m) mⁿ/n!`** (`SuddenLight.part_is`), and the parts add up to one (`parts_whole`), so nothing is lost. `m` is the mean number of units. Over all directions it is `(2α/π)(artanh β/β − 1) dω/ω` (`directions`). Put in: the size of the pull of a moving charge on light. For waves with a bill far below that of the charge |
| When do two stay together? | If their mean bill is below that of two free ones (`StaysTogether.stays`). Free sites give a term that acts on both, and it saves (`saves`). For a wide state the saving wins (`spread_wins`), since its mean goes as one over the width (`FieldOfOne.field_mean`) |
| What is the field of a source at rest? | **On open E8 there is one, and it fades** (`FieldOfOne.there`). It is nowhere below zero (`not_below`), and within the distance `L` it adds up to `q L²/24` at least (`near`). This comes from the law of the links alone. The silent hops keep the parity of a place, so the field is zero at each second place |
| What is the bound pair? | **A lowest state that is there, with one bill** (`BoundPair.lowest_is_there`, `wide_pair`). The pulse only turns its phase (`only_turns`), so it is a held record. For matter of any mass and in all three directions there is one, however small the saving is (`WidePair.matter_bound`). This holds for two opposite charges (`FieldOfOne.charges_held`), and for two records that take free sites from each other (`sites_held`). By number it is `(64/m + 16)/s` hops wide for a small saving `s/r` (`tools/bound_pair.py`). If it can end as light, it does so for good (`OutForGood.into_light`) |
| Is light counted as an oscillator counts? | For weak light. A link counts in whole numbers, so the weight of a step up is `n + 1` less the spring of the levels below (`LinkLadder.exact_weight`, `ladder`). By number it has a ceiling. On many links the loss is that of the light at a place, so a wave on twice as many places holds twice as much (`ManyLinks.exact_weight`, `per_place`, `room`) |
| What sets the speed of light? | **That things last.** If it is slower than matter, fast charges give it off (`LightSpeed.sheds_slow`). If it is faster, one wave of it breaks up into a pair (`long_breaks`). So in the limit of light matter the two are the same. At the same speed no wave of light breaks, for each mass (`equal_whole`), and a charge holds itself up to a momentum that grows as the third root of its mass (`equal_holds`). All along an axis |
| What does not hold? | Very fast charges. They give off light until they are slower. They are still there, and so is the bill |

`LightMatter` keeps light, matter and interaction together. At definite occupations the mean interaction vanishes. Absorbing one unit from each opposite wave at rate E(q) pays E(q)+E(−q). The reverse squared coefficient gains (n+1)(l+1) for distinct modes holding n and l units under the normalized oscillator rule. This compares emission into different initial occupations.

For 0 < m < π, `MovingLight.moving_parts` gives an interval above threshold with nonzero band transition. A smooth spectrum of incident momenta feeds that coefficient into `OpenRoom.parts` on the infinite axis. The squared amplitude remaining in the tail at each fixed separation tends to zero under free propagation.

## Which way does it go?

**A shared bill does not bring light in step.** Two links of one triangle can stay opposite in a free wave (`SilentReturn.opposite_links`, in the transverse gauge). In a finite closed world a mismatch that is there at the start never goes away for good (`no_thinning`). Agreement for a time is left open.

**Making and ending a pair are one event, run in two ways**, with the same share (`PairRecords.goes_up`, `goes_down`). What goes back and forth is no held record. The even mix of the two is one, and in it nothing goes either way (`PersistenceMechanics.Direction.mix_held`, `mix_still`).

| What decides (`PersistenceMechanics.Direction`) | What it does | Pillar, as a reading |
| --- | --- | --- |
| **Step with the neighbours** | The strongest, in first order. It can force each way, and the phase between them says which (`even_weights`). `n` neighbours in step drive `n²` times as much as one (`in_step`) | Protocol |
| **Room** | In second order. With no phase to go by, the flow is from the fuller part to the emptier one (`no_phase`). An empty part can only gain (`from_empty`) | Capacity |
| **Whether it comes back** | Two parts alone go back and forth without end, and so does each finite closed world (`SilentReturn.returns`). To go on in one way needs new room at each tick (`PersistenceMechanics.DecayRoom.one_slot_each_tick`). On open E8 a pair that moves has it (`OpenRoom.parts`), and so has the light of a pair that ends (`light_parts`) | Margin |

For light this adds up. A wave of matter that is taken takes no more, so full neighbours block and do not push.

**Light that starts from an empty vacuum does not fall in step by chance events** (`FallInStep`). Two waves with light gain more when a pair of matter ends, but they also lose more when one is made. The second wins as long as a place is not fuller than light can make it (`gains_iff`, `stays_under`). So the brightest waves never gain, and light goes over matter from bright waves to dim ones (`brightest_loses`). A place is never more than half full (`for_ever`).

**If the events keep the phase**, weak light does not fall in step either. No mix of waves ever holds more than the brightest mix held before (`Brightest.never_brighter`).

**With many full places that keep the phase, light does not run away either** (`RareBright`). There the waves are not linear, but the states of the whole world are, and nothing is lost. So a set of a few states never gets a great chance (`chance_kept`). Of all states with `k` units on `W` waves, the part with `b` or more in one wave is `r^b` at most, with `r = k/(k + W − 1)` (`bright_few`). So the chance for this is `s r^b` at most, at each time and each strength, and `s` says how special the start is (`never_runs`). What is left is in the start: for each bright state there is a start that leads to it, and it is as special as the bright state (`back`). By number: `tools/bright_states.py`.

## Can one become two?

| | Division of one | Separation of two | A pair |
| --- | --- | --- | --- |
| Before | One carrier | Two carriers in one place wave, with the two spins (`OneToTwo.two_at_one_place`) | All lower waves taken, and light |
| Is there an event? | **No, at no rate.** A full turn is `−1` for one carrier and `1` for two (`OneToTwo.one_never_two`) | **Not in the moves we have.** They do not read the spin and keep the two together (`same_move`, `Division.lines_never_part`) | **Yes**, by number. For links that are driven by hand it is proved (`PairRecords.goes_up`) |
| Who pays | – | – | The light. One wave has not enough (`PairBirth.one_light`), two have (`PairRecords.two_enough`), both for forward hops |
| What the two keep | – | All six pillars each | All six pillars each, in motion (`PairRecords.both_last`, for forward hops). A rate and a coupling (`RootHop.matter_held`, for silent hops) |
| Held records | Same | Same | Two more. The number of carriers is the same |

* **The empty place is a record of the many** (`PairRecords.vacancy`, `vacancy_wave`).
* **The way back** gives phase and momentum to the light, and the whole has lost nothing. That a record stays ended needs room without end (`PersistenceMechanics.DecayRoom.finite_no_law`). Open E8 has it: the two waves of light part for good (`OpenRoom.light_parts`), also while the pulse goes on (`OutForGood.into_light`).
* **If two become one**, a rest has to hold what is missing (`PersistenceMechanics.Population.fusion`).

**These are no births:** `Birth`, `Split` and `Meeting.fuse_iff` write one sum in two ways. `Reproduction.root_writes` acts inside one node. `Opening`, `OwnRoute` and `CoherentOpening` change which sites are taken. `Spread` and `ClosedStart` have a fixed number of nodes.

**From the study of cellular automata.** Reversible rules on changing networks do not make a node without help. Either new names are parts of the old name, or each node has a hidden store of blank nodes (Arrighi, Durbec, Emmanuel, arXiv 1805.10330). For E8 the lower waves are such a store (`PairRecords.goes_up`). It holds carriers and no phase.

**A closed flow** is the one record that stays at a few places (`E8Action.Circulation.square_held`). It does not move, flux ends it, and it needs a step that matter near a charge can not have (`square_iff`).

# Part 2. Distances

How far things are apart says nothing on how many they are, and the other way round. More records need more room, and the update makes none.

## Two accounts of growth

Most of this library belongs to one of two accounts. They are two systems (`TwoAccounts.one_event`, `curvature_differs`). Read this before the tables below.

| | A. Nodes move apart | B. The measure of space changes |
| --- | --- | --- |
| What grows | The distance between nodes | The size `a` of a cell, for nodes that keep their places |
| Rests on | Steps that differ, and a kept sum | Volume counts events. This is the premise of the gravity law in `E8Action.CountedEvents` |
| Law | `a` in proportion to time | `3H² = ρ + Λ` |
| Modules | `Relative`, `Space`, `Spread`, `Quadratic`, `Volume`, `Observer`, `Flow`, `Ceiling` | `Growth`, `Continuity`, `Waves`, `Shares`, `Region`, `Smallest`, `Fill`, `Differences` |
| `Λ` | Has no place | Zero, or the mean load of a closed lattice. Neither pushes (`Horizon.no_even_push`, `Neighbours.never_pushes`) |
| Weak point | It has no load, so nothing pulls | E8 does not supply the sites that it counts. With a kept load nothing stretches, and a stretch has the top `5.2` if each refresh keeps a free service (`Fill.kept_share`, `stretch_has_top`), which a share that is a chance does not ask for (`FreeShare`) |

**Why account A was taken, and why the reason does not hold.** Light goes a fixed part of a cell for each tick, and volume counts events. Then a cell keeps its length while its load is kept. To stretch, each site has to use more and more capacity, and a full refresh was said to end this at `5.2`, while the measured shifts go above `1000`. **But the free share is a chance and no count in one refresh** (`FreeShare`): already the depth at the sun is less than one service. So a refresh can be full, there is no such top, and **account B is open again**. The measured ruler and the supernovae are on its side ([Against the data](#against-the-data)). Its results hold for a factor `a` that is given.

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

**So for nodes that move apart, a load slows the growth, and nothing found here speeds it up.** The rate times the age is between `2/3` and `1` (`OneLaw.age_between`), and it is `1` with no load.

## Distances, by question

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
| Three directions, one hop at most for each tick | `Space.axis_right`, `one_hop`, `spread`. For silent hops: in proportion to time, with an edge that is not sharp (`Reach.edge`) |
| Nodes that start together part in proportion to their distance. This is Hubble's law | `Space.scaling_in_space`, `Relative.scaling` |
| Some differences grow in E8 and not in space | `Space.hidden_growth` |
| `size = I + 2nJ + n²K`. The rate `K` is kept, whatever turns there are | `Spread.spread_law`, `ticks_spread` |
| The steps settle after a finite time | `Spread.settles`, `never_again` |
| `a'' = D/a³` with `D ≥ 0`, and never faster than time for good | `Quadratic.bend`, `length_bound` |
| Volume grows as `n³` with four nodes. No new node is needed | `Volume.volume_law`, `events_thin` |
| The squared step in space is kept in E8. Each kind of tick has an address that counts it | `Space.charge`, `StepCharge.kinds_kept` |

**Premise:** nodes change their steps only where they are together.

### 4. What does an observer see? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| The shift depends on the relative motion only, and does not drift | On a premise: the clock is own time | `Redshift.relative_only`, `no_drift`, `echo_law` |
| Single ticks show `1/2`, `1` or `2` only | Settled | `TickSpeeds.single_ratios`, `Observer.no_slow_pair` |
| Slow records with a place: packets of the moving record. Their width stays a small share of the distance | Settled, for the moving record | `ParticleSubstrate.Packet.slow_packet` |
| Their clock is own time, to the order that is needed | On a premise: light is the wave without mass of the same Hamiltonian | `ParticleSubstrate.Packet.clock_slow`, `packet_shift` |
| The law of tick counts | Ruled out for packets, on the same premise | `Redshift.tick_law` |
| Brightness makes the distance look `K²` times as large, so `p = 2`. With no slowing an astronomer reads `q₀ = 0` | On the same premise, and a source that has no preferred direction at rest | `Brightness.weaker`, `spread_out`, `reads_zero` |
| Light on the links goes `√g` of a hop for each tick on long waves, in every direction | Settled, for each price `0 < g ≤ 1/3` | `LinkShift.ray_is_light`, `light_speed`; `light_pace` for `1/3` |
| With the laws of light and matter an astronomer reads `q₀ = 3g tan μ/μ − 1`, with `μ` the rest phase of the record that sends. In the window of prices this is between `cos² ν · tan μ/μ − 1` and `tan μ/μ − 1`, with `ν` that of the lightest charge. Both signs occur if the two are the same. The size is of the order `μ²`, below `0.0004` at one event for each refresh. So the law of light does not hide a speeding up | On the premises of `TickLight` and `ForwardStep.pair`, for free waves of both. A step of matter with a field is open (`E8Action.JointStep`) | `LinkShift.reads`, `seen_range`, `seen_own`, `both_signs`, `heavy_never`, `seen_small`; `never_speeds` for `1/3` alone |
| The distance from brightness is `(K² − 1)/2` of the age | On the same premises, with no load | `Brightness.curve` |
| **Matter makes a far light look brighter and never fainter.** The distance from brightness is at most that of an empty sky | On the same premises. For a source before the first focal point. Proved for an even sky, and for lumps if they only bend rays together and the speed does not fall along the ray | `LoadedLight.not_fainter`, `focus`, `ray_pulled`, `of_focus` |
| Such rays exist with no load and with each load. Each one ends: its length times the rate now is less than `1/2` | Settled | `LoadedLight.empty_ray`, `dust_ray`, `Pulled.short` |
| The size distance over `(1 − K⁻²)/2` does not bend up as long as it grows, for each amount of matter. Once it has stopped to grow it does not grow again. This tests the growth with no fitted slowing | On the same premises | `LoadedLight.never_up`, `falls_after`; `tools/supernova_test.py` |
| A ruler in the sky grows with it. Seen along and across, its length drops out, and the ratio is `(K² − 1)/2` with no load. Even matter raises it, up to `z = 4.8` | On the same premises, for even matter | `Ruler.scaled`, `length_drops_out`, `empty_ratio`, `matter_raises` |

### 5. How fast, and does it speed up? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| Rate times age is `1`, slowing is `0`, from one place | Settled for the length. A premise for the sky | `Observer.growth_rows` |
| The unit of time does not matter | Settled | `Observer.units` |
| For free nodes the slowing is minus the scatter over the flow | Settled | `Flow.slowing_is_scatter` |
| Held nodes that are set free make it speed up | Ruled out for a sky with one law. It would show as scatter | `Flow.one_law_no_slowing` |
| Trades at a distance make it speed up | Ruled out. They keep `K` | `Ceiling.trades_keep_rate`, `Flow.no_push` |
| New nodes make it speed up for good | Ruled out. They start one step from an old one | `Ceiling.births_no_faster` |
| With a load and `Λ = 0`, the slowing is between `0` and `1/2`, and it fades | On a premise: nodes pull as the inverse square | `OneLaw.slowing_between`, `slowing_fades` |
| Then the rate times the age is between `2/3` and `1`, from one place | On the same premise. Such growths exist for each load with `E ≥ 0`, and for no load with `E < 0` | `OneLaw.age_between`; `LoadCurve.falls_open`, `falls_flat`, `ends` |
| The four corners of a seed keep their shape under this pull | On the same premise | `OneLaw.equal_pull`, `tetra` |
| The cost of an arrangement pushes | Ruled out. A load is the capacity that a site uses in a tick, and this cost passes each capacity | `Pull.cost_overflows` |
| A load pushes only with a pressure below `−ρ/3` | Settled for this law. Nothing here has it | `Pull.push_needs_tension` |
| New nodes push | Only if they are not paid for and their number grows faster than the length. In a fixed space they only pull more | `NewNodes.pushes_iff`, `kept_never`, `unpaid_pulls` |
| Something raises `K`, in one law for all distances | Ruled out for births, meetings and steps that are not ticks, if the mean step at a place is kept. A kick would have to grow with the distance | `Flow.parts_at`, `same_rate`, `needs_kick` |
| The mean step at a place is kept | Settled for slow records, if the rule of an event is the same at each place and tick. The weight of a step is `tan μ`, with `μ` the rest phase | `KeptStep.kept_turn`, `weight`, `same_kinds` |
| The `43` ticks of a refresh do not spoil this. The momentum does not see them. A step with a kept bill reads no place in the refresh, so the phase is kept in full. If a rule did read it, the phase would be kept for changes of less than `6` events | Settled, for slow records | `KeptStep.no_slot`, `with_clock`, `kept_slot`, `kept_light` |
| Records that turn into lighter ones push the sky | True, but the gain is at most `tan μ/μ` in all. It is `1.0002` at one event for each refresh | `KeptStep.parts_push`, `push_bound` |

`e8p --growth` prints the curve beside the measured values. The rows are not scored. **It does not fit the data** ([Against the data](#against-the-data)). The premises are in SCOPE (Cosmology).

### 5b. What does a load do? — On a premise

**A term of the bill can act only if each site that it needs is free.** Loads that do not depend on each other then give each term the free share `f` once for each site.

| Result | Status | Theorem |
| --- | --- | --- |
| Rest needs one site, a hop two. So a clock slows by `f`, what moves slows by `f²`, and a hop is `1/f` long in own units | On the premise above | `LoadedHop.all_free`, `rest_needs`, `hop_needs`, `loaded_is`, `clock_slows` |
| This is the one alike stretch that bends light as measured. No direction is needed | Follows | `LoadedHop.two_ends`, `CellReadings.bend_one_iff` |
| **Light on loaded links slows as a hop does**, so it goes by the same metric. This asks that one site holds the number of a link. With none light breaks up, and with two or more charges shed it | On the premise above, in the limit of light matter, if charges and light are to last | `LoadedHop.one_owner`, `loaded_whole`, `no_owner`, `two_owners` |
| **The links follow the hop, and not the count of sites.** With the count (`f` for the number, `f³` for the flux) light has the right speed, but the pull `α` is `α/f` at a loaded place, and light is sent back where the load changes. Both are right exactly if the two have `f²` each. Measured: the count of sites asks for a change of `α` with the depth of the size `1`, and clocks allow about `10⁻⁸` | Follows, from light that lasts and one `α`. Or from light that passes a load with no loss, and its speed | `OneShare.links_follow`, `site_count`, `no_echo` |
| Shares of many loads multiply. So the depth `φ = −log f` adds up, and a site never gets full | On the premise that far loads do not depend on each other. That no order is preferred does not give it (`ClockAndLength.order_free`) | `ShareLaw.free_of_all`, `depth_adds`, `never_full`, `ledger_overflows` |
| **The field law at a site**: the sum of the differences of `φ` to the neighbours is the load there | Follows from the sum, alike hops, and that an even depth is no difference | `ShareLaw.rule_forced` |
| At first order it is the law of small ripples, found in another way | Settled | `ShareLaw.ripple_iff` |
| **A load at rest gives no push** | Settled for this law | `ShareLaw.depth_top`, `no_push`, `still_pulls` |
| An even sky of loads that move slows late, by the law of `OneLaw`. **While it is deep it speeds up** | On the premise that depths of moving loads add up too | `EvenDepth.speed_is`, `late`, `speeds_up_iff`, `starts_still` |
| In a strong field it is not General Relativity. The two part by `φ²/4` | Settled. The bill of clock and length, both free, is on the side of General Relativity (`ClockAndLength.product`) | `ShareLaw.parts_at_second` |

### 6. How large is `Λ`? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| `3H² = ρ + Λ` with one constant | On the premise that volume counts events | `Growth.expansion_law` |
| A price of the vacuum cannot set `Λ` | Settled | `Growth.vacuum_price_drops` |
| **`Λ` is the kept bill of the even sky, if a tick counts volume.** If it counts lines, this bill is no push | On the premise that the even sky moves by the cost of `CountedEvents` | `EvenSky.bill_kept`, `law`, `volume_count`, `line_count`, `pushes_iff` |
| `Λ ≥ 0` if the size passes every bound | Settled for this law | `Region.lambda_nonneg` |
| `Λ = 0` if `a` grows as a power of the time at most, and the load thins out | Settled for this law | `Ceiling.lambda_zero`, `no_steady_rate` |
| **A site has a finite capacity, so no field at rest pushes, for good or for a time.** On E8 a push is a used capacity that grows as the square of the distance, with no matter there | On a premise: the field law at each site, with one `Λ` for all sites | `Horizon.no_even_push`, `no_push_below`, `free_is_load` |
| A push of the rate `h` reaches no farther than `1/h` | Settled, on the cubic lattice | `Horizon.push_radius` |
| A field that changes with time does not help. The load fixes the pull at each tick | On the premises of `LinearGravity`, for small ripples. For an even sky the exact law has one `Λ` for all time | `MovingPull.load_now`; `Growth.expansion_law` |
| Tame distances alone do not exclude a push for a time. In our gravity a thing can go away at a constant rate of its own time on a fixed lattice, with a clock that has no floor | Settled | `Horizon.own_rate`, `tame`, `no_floor` |
| The slowing of clocks by matter is in the growth law already. Matter that thins out adds nothing | Settled, for the static metric | `Horizon.own_law` |
| Distances, with births, are such lengths | Settled | `Ceiling.births_no_faster` |
| Counts of addresses are too, in all eight directions. In a lattice the order of the steps does not matter | Settled | `Ceiling.few_addresses`, `addresses_tame` |
| Rulers that shrink do not help. The shortest is `√3/2` of a hop | Settled | `Ceiling.ruler_tame`, `ruler_least` |
| Other clocks do not help, if they do not run slower without end | Settled | `Ceiling.clock_tame` |
| Speeding up for good without `Λ` | Possible for a length that counts more than distance: `tᵏ` has the slowing `1/k − 1`, and then the rate times the age is `k`. Nothing says that an observer reads one | `Ceiling.power_slowing` |

### 7. What happens to what is inside? — On account B

All of this rests on `Growth.expansion_law` or on a factor `a`. That is the case `E = 0`. With `E > 0` the thinning stays the same for a given `a`, but `a` grows by the law above.

| Result | Theorem |
| --- | --- |
| Matter thins as `a⁻³`, light as `a⁻⁴`. The slowest wins | `Continuity.matter_continuity`, `Waves.light_density`, `Shares.slowest_wins`, `life` |
| Lasting loss needs more sites, but only as the logarithm of time | `Region.decay_adds_sites`, `logarithmic_loss` |
| Small differences grow with `a` in the matter era, and freeze after it | `Differences.difference_growth`, `grows_with_size`, `frozen` |
| Flat slices, a load and a clock that never stops allow no smooth smallest size | `Smallest.no_turn`, `stopped_turn` |
| The top does not come from the count of volume. For any count a cell stretches by `688` at most if each refresh keeps a free service, and by nothing if the rest phases and light are the same at each tick | `CellReadings.fixed_length`, `top_any_count` |
| The count of volume gives the measured gravity if a load stretches a cell along the radius only. Stretched alike in all directions with that count it bends light by `1.17″` at the sun, and the measured bend is `1.75″`. The rule of free sites does not count volume, and gives the measured bend with no direction ([5b](#5b-what-does-a-load-do--on-a-premise)) | `CellReadings.volume_iff`, `not_both`, `sideways`; `E8Action.CountedEvents.metric_of_count` |
| Empty space has the factor `1`. A load changes it, by `5.2` at most if each refresh keeps a free service | `Fill.empty_unit`, `load_sets_length`, `stretch_has_top` |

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

### 9. Can one node of the lattice become two? — Ruled out, or no event known

| Result | Status | Theorem |
| --- | --- | --- |
| One tick becomes two | Ruled out, if the sum is kept | `Birth.one_stays_one`, `number_kept` |
| The machine copies from one cell to another | Ruled out | `Birth.native_cannot_copy` |
| The root event copies inside one address, at no cost | Settled | `Reproduction.root_writes` |
| `rest` is the sum of two ticks that go to opposite sides, at no cost. No event is shown that parts them | Settled | `Birth.rest_splits`, `RestTicks.rest_tips` |
| PM asks for more nodes | Ruled out | `Birth.closed_world` |
| PM forbids more nodes | Ruled out | `Reproduction.more_nodes_obey` |
| A new node is linked at its birth, since it lands on a site with its links. If it is paid inside a region, nothing changes outside | Settled | `NewNodes.born_linked`, `paid_inside` |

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
| Two nodes that trade at each tick hold each other | `Space.swing_returns` |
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
| The clock does not ask for a hop. Twelve roots move in space and do not move the clock | `ClockStep.silent_moves`, `on_e8` |
| One tick stands still and is at a right angle to all of spacetime. Light on the spacetime D₄ passes it with no change on either side. No other tick has this. If each reflection is allowed it turns quarks into leptons. A meeting that is blind to the local frames keeps the charge, and then matter passes it with no event too. It keeps its place for ever, and no wave carries it. So it cannot go with a sky, and it is not the dark matter of galaxies | `QuietNode.quiet_tick`, `light_passes`, `only_quiet`; `ParticleAction.DarkStep.quiet_changes`, `ParticleAction.ChargeMeeting.quiet_passes`; `QuietNode.keeps_place`, `no_phase`, `no_sky` |
| A rule that is the same for each half turn serves the three axes of space and never the axis of rest | `AllAxes.three_axes`, `own_axis`, `rest_stays` |
| Single vector carriers have no transverse wave along an axis, for any mixing at a site. | `AllAxes.no_transverse` |
| A node loads its place by the same amount at rest and in motion. Its field moves with it. The load fixes the pull at the same tick, whatever moved before | `MovingPull.field_moves`, `load_now`, `two_potentials` |
| The pull has no wave of its own. Only the two waves across travel. A pull that travels by itself would be a third | `MovingPull.no_scalar_wave`; `E8Action.LinearGravity.null_waves` |
| Charges of both signs cancel on a closed lattice, so the electric force does not act on the growth of the whole | `E8Action.ResponseLaw.response_source_neutral`, `Pull.even_is_flat` |
| For forward hops: light is a phase and a rate on the links that ticks use, one hop along an axis, and not on the links of space. There it has the cone of matter, at the price `1/3`, which is the end of the prices that hold (`E8Action.ShortestWave`) | `E8Action.TickLight.same_cone`, `slice_falls_behind` |
| A split of twice the least cost is free, in 7 ways that are alike | `Splitting.free_iff`, `Split.even_split`, `split_entangled` |

## All the ways to grow

| Result | Theorem |
| --- | --- |
| A world comes back, perhaps at another place, or it spreads past every bound for good | `WaysToGrow.back_or_spread` |
| With finitely many contents at an address, nothing grows without end unless the spread does | `WaysToGrow.only_spread` |
| **Without finitely many contents there is a third form:** the cost at some address passes every bound. A top on that cost gives the old list back. The premise can not be dropped | `WaysToGrow.three_forms`, `with_top`, `needs_finite` |
| A model with the third form: a charge that goes straight on, on links with no top. It obeys PM's three requirements and Gauss, and nothing spreads. With a top on each link it does not | `E8Action.PortWorld.straight_grows`, `straightWorld`, `no_finite_code`; `E8Action.FiniteWorld.turn_returns` |
| The laws against a push say nothing about an even pattern | `MovingPull.even_wave_free`, `Horizon.even_load_free` |
| The spread is at most in proportion to time, and each total at most a power of it | `WaysToGrow.reach`, `totals` |
| What is read at one address has finitely many values, so it has a top | `WaysToGrow.few_readings`, `reading_top` |
| The common rest phase does not grow: it was never smaller, and it cannot drift | `RestScale.never_smaller`, `no_drift` |
| New records of matter are paid with phase, so their number has a top | `KeptStep.few_records` |
| Nothing fixes the amount of matter. It is a part of the start | `LoadCurve.any_load` |
| **The two numbers of the growth lie on one curve, whatever the load is** | `LoadCurve.one_curve`, `curve_point`, `curve_falls`; `e8p --growth` |
| The share of curvature is one less twice the slowing. A flat sky has the slowing `1/2` and the rate times the age `2/3` | `LoadCurve.curved_share`, `flat_iff`, `flat_age` |
| Heavy records that turn into lighter ones speed the spread up once and not for good | `KeptStep.only_once` |
| The spread has three directions in space and three that space does not see | `WaysToGrow.hidden_iff`, `hidden_reached`, `ticks_hidden` |
| A record that keeps its generation at each tick can take only the six hops and the stay. The other 15 ticks change it. No known step mixes hops and stays, so no such record spreads in the hidden directions | `WaysToGrow.label_ticks`, `one_hidden`; `E8Action.StayStep.one_sector_no_stay`, `addressed_iff` |
| What hops with the 24 roots of spacetime, as light, matter and the walk of the particles do, has no hidden spread | `WaysToGrow.matter_stays` |

**Premise:** an address has finitely many contents, and one of them is blank.

| What | Can it grow? | Top | Status |
| --- | --- | --- | --- |
| **The spread in space**, 3 directions | Yes | One hop for each tick, so in proportion to time | Closed (`Ceiling.births_no_faster`) |
| **The hidden spread**, 3 directions | Yes | In proportion to time | Closed for each record that keeps its generation at each tick (`WaysToGrow.label_ticks`, `one_hidden`). Single nodes can do it |
| Totals: nodes, volume, cost, history | Yes, only with the spread | A power of the time | The top is closed (`WaysToGrow.totals`). New matter comes in pairs, by the hop on a link (`PairBirth`), and is paid with phase, so its number has a top (`KeptStep.few_records`) |
| What is read at one address: load, length of a cell, rest phase | For a time | A fixed ratio (`WaysToGrow.reading_top`) | Closed for the length of a cell if each refresh keeps a free service (`Fill.stretch_has_top`), open for a mean over many (`FreeShare`), and closed for the common rest phase (`RestScale.never_smaller`, `no_drift`) |
| The cost at one address, if its contents have no top | Yes, in a model of a charge on links with no top (`E8Action.PortWorld`) | A top on that cost | Conditional. It is no stretch and no push, so it does not enter the growth below. The open part is in the [E8Action TODO](../E8Action/TODO.md) |
| How fast the spread goes | It can fall, or rise once | One hop for each tick | A load slows it, by `1/2` at most (`OneLaw.slowing_between`). Events leave it, or speed it up once (`KeptStep.same_kinds`, `only_once`). The amount is a part of the start (`LoadCurve.any_load`) |

**Forced or allowed?** Allowed. A small world that comes back obeys PM (`ClosedStart.small_world`).

**So the answer, for records that move:** E8 grows in one way without end. Things part in space in proportion to time, and a load slows this. The rate times the age is between `2/3` and `1` and the slowing between `0` and `1/2`, for each load (`OneLaw.age_between`, `slowing_between`). The two lie on one curve with no free number (`LoadCurve.one_curve`). This is the prediction of this account. If a tick counts volume, an even stretch is a second way, and it can push (`EvenSky`).

## What the answer rests on

These premises carry the growth of the distances, and each is in SCOPE:

1. **The rule of an event is the same at each place.** At each tick too: a step with a kept bill reads no place in the refresh (`KeptStep.no_slot`), so the phase is kept for heavy records as well.
2. **The state is the one of least phase** (`PairBirth.least_filling`), by selection.
3. **The count of the vacuum is the same at all times.** It fixes the size of an event (`RestScale.event_fixed`).
4. **What parted does not meet again.** Proved for a pair that moves on open E8 (`OpenRoom.parts`). In a finite closed world it comes back (`SilentReturn.returns`).
5. **The field law holds at each site, with one `Λ` for all, and a site has a finite capacity.** Then no field at rest pushes (`Horizon.no_even_push`), and the slowing is not below zero. An even stretch in time is not covered by this (`EvenSky`). A field that changes with time does not change this (`MovingPull.load_now`, for small ripples). A push of the rate `h` would need a site where the law fails within `1/h` of each place (`Horizon.push_radius`). This is the premise that the supernovae test. `ShareLaw` derives this law for loads at rest, for the depth `−log f`, and it gives no push either.

## Against the data

**The growth does not fit.** There are two kinds of test.

*Numbers that others fitted, with models that have dark energy* (`e8p --growth`). The slowing of the supernovae is below the range by `21` of its errors. This is an error of a fit with another model, and not a test of E8. A sky as flat as measured asks for the rate times the age `2/3` (`LoadCurve.flat_age`), and the measured value is near `0.95`.

*The measured distances themselves* (`tools/supernova_test.py`). A lower number is a better fit.

| | Supernovae, 1580 | Ruler of the galaxies, 13 | The same with no length, 6 |
| --- | --- | --- | --- |
| Standard model, one free number | `1386` | `11` | `6` |
| E8, empty sky | `1435` | `585` | `135` |
| E8, even matter, best amount | `1435`, with no matter | `232`, with `0.20` | `135`, with no matter |
| E8, best of every sky in which matter only pulls | `1418.5` | not done | not done |

* **For the supernovae the standard model is better by `48` with no matter or with even matter, and by `32` for the best arrangement that is allowed.** Matter helps by `16` at most, and not enough (`LoadedLight.never_up`, `falls_after`).
  * The best is the lowest value of the whole class: a knot at each measured shift, and each place of the widest `D`. An earlier value here, `1429`, was too high. It had `41` knots and did not let `D` fall.
  * **How sure is it?** The root of `32` is not a number of errors, since the two are not nested. So skies were made from the best allowed curve with the measured errors, and both were fitted. The gap was as large as the measured one in none of `1000`. It lies about `6` widths from their mean. With no matter it is about `7`.
  * **Taken alone the best curve is not a bad fit**: `1418` for `1580` numbers. The standard model is a much better one. This rests on the errors that the survey gives.
  * A drift of the brightness of the sources with age, by about a tenth of a magnitude, would remove the gap. If there is such a drift is disputed.
* **The ruler is the harder test, and it does not depend on what the ruler is.** The last column compares the ruler along and across at one shift. Its length drops out (`Ruler.length_drops_out`), also if it is not one length for all time. No brightness is used. With even matter E8 allows no less than `(K² − 1)/2` (`empty_ratio`, `matter_raises`). All six measured values are below this, by `1` to `8` errors.

**Where the misfit comes from.** The curve has no push because of `Horizon.no_even_push`. **That theorem is for a field at rest.** It says nothing on a change that is the same at all places and goes on in time (`Horizon.even_load_free`, `MovingPull.even_wave_free`). `EvenSky` has the law of such a change:

| A tick counts | Then the even sky obeys | Against the data |
| --- | --- | --- |
| Volume (`CountedEvents`). A cell keeps its number of events | `3H² = ρ + Λ` on flat slices, with `Λ` the kept bill (`EvenSky.volume_count`) | This is the law of the first row of the table above. It fits |
| Lines (`LoadedHop`). Rest needs one free site and a hop two | `3H² = ρ + C/a²`. No push (`line_count`) | With no matter these are the flat slices with even growth, `1491` and `194`. It does not fit |
| Nothing. Nodes move apart in a space that does not change (`OneLaw`) | `3H² = ρ + 3E/x²` | The other rows. It does not fit |

* The growth speeds up exactly if a tick counts more than lines (`EvenSky.pushes_iff`).
* A push that is even in time and the push of a field at rest are one thing in two sets of names (`same_push`). A full site at `1/h` belongs to the names that stand still.
* **So the claim "nothing pushes an even sky" was too wide.** It holds for fields at rest, for motion, and for a tick that counts lines.
* **This is no prediction of the push.** Its amount is a part of the start, as the amount of matter is. And the count is not derived: two readings of this library differ on it. `CountedEvents` was chosen for gravity near a mass, and `LoadedHop` for the bend of light. The sky was used for neither, and it is a test between them.
* **A weak point that is gone** (`EvenSky.lasts`, `far_enough`, `FreeShare`). If light goes at the free share of a site, and each refresh keeps a free service, the stretch is below `5.2` in all time. The measured distances need `3.33`, and then a site has `6` of its `688` services left at most today. Light that is older than `5.2` is seen. But the share is a chance, and then a refresh can be full and there is no such top.

**The even stretch as one number** (`OneShare`). Let the free share `f` fall alike at all places. No node moves, and no place is added. Records shrink against a hop.

| What is seen | Result | Theorem |
| --- | --- | --- |
| Old light | Red by `f(then)/f(now)` | `OneShare.red` |
| Atoms, and all rulers of matter | Shrink alike, so nothing shows here | `shrinks` |
| `α` | Stays, if the links follow the hop. With the count of sites it does not | `links_follow`, `site_count` |
| Gravity | Stays, if a load counts with its bill for each tick against all services | `pull_stays` |
| The rate of the stretch | The wait `1/f` that one tick adds at each site | `own_rate` |
| **A steady push, `Λ`** | **Each tick adds the same small wait** | `steady_iff`, `steady_wait` |

It is another set of names for an even stretch, so the sky does not tell it from `EvenSky`.

**What a loaded place does** (`FreeShare`):

| Question | Answer | Theorem |
| --- | --- | --- |
| What is the free share? | The chance that a site is free in a tick. The mean wait is `1/f`. It is no whole count in one refresh: the depth at the sun is less than one service | `mean_wait`, `weak_no_count` |
| What does the bend of light say about loads? | A hop is free with `f²`, as for neighbours that do not depend on each other | `apart`, `hop_range`, `block` |
| Can the links follow the hop by free sites? | No, for `f` above one half. A triangle needs three sites, and three are free less often than two | `three_less` |
| Does the far pull stay at a load? | Not with a kept price of the links, if the flow by number of `tools/link_screening.py` is right. **Open** | `bend_or_mass`, `far_drifts`, `price_follows` |
| What does an even share that falls do to matter that moves? | It slows it, by the same number by which it reddens light | `slows` |
| What does a change of an even share cost? | The bill of lines, if the pull between atoms stays, and if the bill of a depth counts the same for each own volume and time at each load. It then follows from `LinearGravity` (`LoadResponse.in_own_units`). So there is no steady push from the start. The other count makes the pull stronger as the square of the stretch | `pull_stays`, `lines`, `steady`, `pull_grows` |

**What an observer made of atoms sees** (`SeenByAtoms`), for a share that falls alike:

| Question | Answer | Theorem |
| --- | --- | --- |
| How does the line of an atom go with the share? | As `f²/(f + m/4)`. This is `f` for a light record. The part that differs is small only by what is measured: free fall limits `m` | `level_form`, `shift`, `shift_light`, `two_kinds` |
| What happens to light on the way? | Its turn from place to place and its units are kept, exactly, for each history of the share. A changing share is only another count of time for it | `light_goes`, `units_kept` |
| What is along over across? | `Δz/Δθ = H ∫ dK/H`. The size and the price of light drop out | `along`, `ratio_is` |
| With the law of lines and no load | `K log K`, with no free number | `lines_ratio` |
| With kept matter and light too, or any growth that only slows | Never below `K log K`. And no source is farther than in the coasting sky | `bound`, `kept_loads`, `distance_bound` |

Against the six ratios of DESI DR2 (`tools/seen_by_atoms.py`): `K log K` has `37`, the best of lines with matter and light `26`, and the best curve of any shape that obeys the bound `9`. So the ratios are against the law of lines, and by themselves not against each sky that only slows. The `1580` supernovae are: the best of **all** skies that only slow has `1490`, as the coasting one, and the law with a push has `1386`. **If the places stay and the share falls alike, the growth has to speed up, whatever its law is.**

**What pulls and what pushes** (`LoadResponse`):

| Question | Answer | Theorem |
| --- | --- | --- |
| Is a depth a wave that runs? | No. Its bill has one sign in time and in space, three to one | `scalar_cost`, `uniform_response`, `MovingPull.no_scalar_wave` |
| What does a load do to the depth? | Not its bill, but how its bill goes with the depth. At rest this is the bill, and for light it is twice the bill | `response`, `response_rest`, `response_light` |
| Can something that waits for free sites push? | **No.** A push needs a bill that goes up when a site gets busier | `free_sites_pull` |
| Which term is a steady push? | On fixed places only one that goes as the fourth power of a mass. The full lower waves of matter have one, next to far larger terms that fade | `power_response`, `power_density`, `steady_iff`, `tools/vacuum_bill.py` |
| When does the pull between atoms stay? | If the bill of a depth goes as the square of a mass, and not by the price of a hop | `stiffness` |
| What holds the share? | Nothing in the native machine can change it alike everywhere. No register is named for it | `even_kept` |

**A wait or a scale?** (`OwnScale`):

| Question | Answer | Theorem |
| --- | --- | --- |
| Does anything in the machine wait at a loaded site? | **No.** Each content goes its way at each tick, whatever else is there. Two records with no coupling move as if each were alone | `never_waits`, `side_by_side` |
| When can a step be refused, with nothing lost? | If a reading that has to stay would not stay. No module has such a step at a loaded site | `waits_iff` |
| What else gives the factors of rest, hop and links? | One premise: the bill counts the same for each own volume and own time | `number_factor`, `flux_factor`, `share_factors` |
| Why do both prices of a link go together? | **Because space has three directions.** In no other number do they | `together_iff`, `as_a_hop`, `alpha_stays` |
| What is not touched? | The drift of the far pull, and what holds the scale | `mass_grows`, `common_blind` |

**How often does a site count?** (`OneMeasure`). A site has the clock factor `N` and the length `b`, and its bill counts `μ` times in a tick:

| What asks | Answer | Theorem |
| --- | --- | --- |
| One record at rest, whose clock runs at `N` | `μ = N b³`. This is what the clock factor says of one record | `clock_fixes` |
| Light with the speed of matter | `μ = N b³` | `light_fixes` |
| Depths of loads that add up | `μ = N b³`, for the bill of the depth | `adds_fixes`, `adds_is` |
| A pull between atoms that stays | The same, so it stays if depths add up | `pull_fixes`, `one_measure` |
| Do depths add up where they are large? | **Not from the bill.** See the next table | `ClockAndLength.product`, `tied` |
| Who does the further work in a loaded cell? | Nobody. A record is smaller in sites and slower in ticks, so a site tick is a larger part of its update | `cell`, `native_count` |
| Can a record tell its scale? | Yes, by short waves and by its inertia. For fine hops nothing of it is left | `scale_seen`, `blind_when_fine` |

**The clock and the length of a site are two things** (`ClockAndLength`):

| Question | Answer | Theorem |
| --- | --- | --- |
| Is a sum of depths forced, since no order is preferred? | **No.** Two loads that take from one capacity have no order that matters, and their shares do not multiply. They are off by `a c/ν²` | `order_free`, `shared_defect` |
| Which operation uses up the capacity `K`? | None that is known. `E8Action.WeakField` takes `K` as given, and each later module does the same | No theorem |
| What does add up, by the bill of clock and length? | `√b` and `N √b`, at rest and with no load there. This is the exact round solution of General Relativity | `both_bill`, `product`, `round`, `chart` |
| Where does the sum of depths come from? | From `N b = 1`, put in by hand | `tied`, `parts` |
| Is `N b = 1` a premise near a load? | To first order it is an outcome, if clock and length are both free. The bend of light is then right | `outcome`, `bend_by_tie` |
| Can one rule `N b^n = 1`, for a site alike in all directions, give the bend of light and a steady push? | **No.** The bend asks for `n = 1` and the push for `n > 1` | `no_one_rule` |
| What does an even sky do if the clock is free? | `3H² = ρ`, with nothing kept from the start | `clock_free`, `even_bill` |
| What gives both? | The count of events with places that may shift (`E8Action.CountedEvents`). It is a premise, and hops near a load are then not alike in all directions | `EvenSky.volume_count` |

**Tried as a steady push on a fixed set of sites, and closed** (proofs in git, commit `2d29805f`): load that is added by a vacuum at rest, or in proportion to the loads that are there. A bill of the empty sites for each tick. More places at a load, which the further addresses of E8 do not give. A price of the links from matter alone. No list of all sources is claimed.

**Rest and inertia** (`RestAndInertia`):

| Question | Answer | Theorem |
| --- | --- | --- |
| Does a record resist a push by its rest rate? | **Not in the step of matter as it is.** The inertia is `m/(1 + m/4)`, with `m` in prices of a hop. So records of different `m` do not fall alike | `moving`, `resists`, `tools/spread_record.py` |
| How large is this? | Free fall asks for an `m` of the electron below about `10⁻⁹`. The tick of `ClockScale` with light at one hop for a tick at most gives `0.1` | By hand |
| Is there a way out in the same rule for a hop? | The even part of a hop can stand at a fifth matrix and not at that of rest. Then the inertia is the rest rate, exactly | `fifth_apart`, `fifth_undone`, `apart_square`, `moving_apart` |
| Does E8 allow it? | **Not if a mirror keeps both terms.** Each lift of a reflection keeps one of the two matrices and turns the other. The cover of the walk (`WilsonRoots.link_covariant`) has single mirrors in it | `first`, `second`, `one_line` |
| Then what is left? | **A hop that is far smaller than the wave of a record.** The one root update of `ClockScale`, `1/43` of the time of the electron, can then not be the hop of space. Light says so too: one wave on one line with a turn of `π` for each update has `69` MeV at most, and light of `1.4 · 10¹⁵` eV is seen | By hand, `E8Action.Execution.ModeRecord.single_line_iff` |

**What others have guessed, against the rules of E8:**

| Guess | On E8 | Why |
| --- | --- | --- |
| Atoms shrink, and masses grow (Wetterich) | **In part.** On the two conditions above it gives what is seen. The price of the links has to follow, and nothing on E8 is known that drives it | `OneShare`, `FreeShare` |
| `Λ` wanders by one over the root of the volume (causal sets) | **Does not hold** | It needs a count of events that scatters. A lattice has a fixed count in each region. What is left of the bill is kept (`EvenSky.bill_kept`), so it does not wander |
| The gap between the count on a surface and in the bulk drives the growth (Padmanabhan) | **Adds nothing** | It is the usual law in other words, with `Λ` put in. A site of E8 has its own capacity, so the native count is that of the volume |
| Distance is minus the logarithm of shared information (Cao, Carroll, Michalakis) | **In part**, by number | In the full lower waves of matter it grows along a line far beyond the size of a record, so it is a ruler of matter. For light records it goes as the logarithm of the distance |
| Clocks in voids and in walls run apart (timescape) | **Not tested** | A load at rest gives depths of `10⁻⁶` to `10⁻³`, far too small. It would need the share to fall at different rates in different places |
| Even coasting (`R_h = ct`) | **It is what E8 gives with the count of lines** | `EvenSky.line_count` with no matter. The measured ruler is against it |

**What was tried before this, on the account that things move apart.** That light follows the metric of own clocks is no longer a free reading (`LoadedHop`), and the field law at a site gives no push (`ShareLaw`). The depth of the whole sky is not small, and there the law of shares lets it speed up for a time (`EvenDepth`). This was tried too (`tools/share_sky.py`): the best is `1419` for the supernovae, and the ruler with one length is missed by more than in an empty sky. **May the ruler change?** Not on this account: nodes that keep their steps carry it, so its share of the sky stays (`Ruler.scaled`). The data would ask for a ruler that keeps its length within `3 %` up to the shift `0.9` and is `27 %` longer at `2.3`. In the standard model they ask for one length, within `2 %`. **May the nodes start at more than one place?** Not in an even sky whose nodes keep their steps (`OnePlace.even_is_one_law`, `one_place`). **Is it the bend of space?** No. Flat slices with the same growth give `1491` for the supernovae and `194` for the ruler, and no part of the bend fits both. So more work on the start, on the matter or on the ruler does not help this account. What is left is in the [TODO](TODO.md#distances).

## A start condition, not a task

A world that grows starts with a relative step in space. PM permits it and does not force it (`Still.lasting_iff`, `ClosedStart.small_world`). No more geometry of E8 is expected to give it.

## A lead that is not used

A length that counts addresses is not held to the line of a distance. By a numerical count the ticks open six directions at one tick count, so such a length would go as `t²`, with the slowing `−1/2` and the rate times age `2` (`Ceiling.power_slowing`). Nothing says that an observer reads it.

# Part 3. Lists

## What the modules are

No result here on growth, shift, brightness or rulers imports a model of a charge on links. Those models are in E8Action.

| Kind | Modules |
| --- | --- |
| PM on any world | `Growth`, `Alike`, `Differences`, `Smallest`, `Shares`, `Stretch` |
| E8 geometry of ticks, steps and splits | `TickCount`, `TickRecord`, `RestTicks`, `Relative`, `Meeting`, `Space`, `StepCharge`, `TickSpeeds`, `Split`, `Spread`, `Volume`, `Seed`, `Release`, `Opening`, `OwnRoute`, `CoherentOpening`, `ClosedStart`, `OwnTurn`, `AllAxes`, `QuietNode`, `RestScale`, `PortRoots` |
| What the clock asks of a step, light on it, and its matter | `ClockStep`, `SilentLight`, `RootHop`, `SilentPair`, `LightMatter`, `LinkLadder`, `PulseShare`, `MovingLight`, `SilentReturn`, `OpenRoom`, `MixedStep`, `WhichHop`, `OwnCount`, `EvenCount`, `Reach`, `RoundLight`, `OneWave`, `LightSpeed`, `ManyLinks`, `OutForGood`, `InSpace`, `StaysTogether`, `BoundPair`, `WidePair`, `OneNumber`, `TwoStrengths`, `SecondOrder`, `LinkPair`, `OpenOrClosed`, `HowFast`, `PulledWave`, `SuddenLight`, `MovingLights`, `HeavyLight`, `FallInStep`, `Brightest` |
| From one record to two | `OneToTwo`, `JointEnds`, `PairRecords`, `FullTurn`, `WholeTurnSlip` |
| Limits of the native machine | `Division`, `SplitRecord`, `Birth`, `Region`, `Reproduction` (from `NativeCarrierState`, `HomogeneousRouting`, `InBandRootReadout`) |
| Growth and the sky, on named premises | `WaysToGrow`, `Ceiling`, `TwoAccounts`, `Waves`, `Continuity`, `Observer`, `Redshift`, `Brightness`, `LinkShift`, `OneLaw`, `LoadCurve`, `LoadedLight`, `Ruler`, `OnePlace`, `Flow`, `KeptStep`, `PairBirth`, `Fill`, `CellReadings`, `Quadratic` |
| Loads and pushes, on the field law | `Pull`, `Neighbours`, `NewNodes`, `Horizon`, `MovingPull`, `LoadedHop`, `ShareLaw`, `EvenDepth` |
| What does not grow, or need not | `Still`, `ClosedStart.small_world`, `WaysToGrow.needs_finite` |

| What is concluded about the sky | Rests on |
| --- | --- |
| Rate times age between `2/3` and `1`, slowing between `0` and `1/2` (`OneLaw`, `LoadCurve`) | One start, kept steps of slow records (`KeptStep`), and the inverse square law of the load (`E8Action.CapacityMetric`) |
| No push (`Horizon`, `MovingPull`) | The field law at each site, one `Λ`, a site with a finite capacity |
| `q₀` with no slowing (`LinkShift`) | Free waves of light and matter, a price in the window |
| Brightness (`Brightness`, `LoadedLight`) | Energy is phase, a source with no preferred direction, light by the metric of own clocks |
| Along and across (`Ruler`) | Light and rulers by the metric of own clocks, even matter. **Not** on the length or on brightness |

## Tried and removed

These were closed and nothing uses them. The proofs are in git at `371d6d5a`.

| Attempt | Result | Module there |
| --- | --- | --- |
| Slow records from ticks alone: a ring that passes its steps on | It can be as slow as we want, but it has to be set at the start. Packets do the job (`ParticleSubstrate.Packet.slow_packet`) | `SlowRecord` |
| A rule with no names that trades steps | Pairs form, hold and break. They are not slow, and a slow ring cannot start by itself | `Trade` |
| Records that break up push the sky | No. The centres go on as before | `SlowRecord` |
| Gaps in the links weaken the pull, or look like dark mass | No. All links of the machine are active, and what goes out is the source inside | `ActiveLinks` |
| Single events change the law with distance | No. The mean goes as the chance, for each answer | `RareEvents` |
| `Λ` from the scatter of the count in a cone | It is a steady term `c/t²`, so the growth is that of matter alone | `CountScatter`, `tools/cone_count.py` |
| The cost of an empty cell drifts with the age of the world | No. A cell has finitely many states | `EmptyCell` |
| A pull that travels by itself | It has a third wave, and on a closed lattice it passes each capacity | `MovingPull.runs_away` |

## The words

| Word | What it is here |
| --- | --- |
| Address | A vector of E8. Nothing has to be there |
| Root message | A step of the least cost. A tick is one that moves the clock by one |
| Channel, cell | One register `X × C` of the reference machine |
| Held record | An `AdmittedExecution`: a state, an update and a reading with six pillars |
| Persisting node | A held record with its reference, read from its own update. See [What a transition is](#what-a-transition-is) |
| `I`, `J`, `K` | Over all pairs: the squared distances, the trend, the squared relative steps |
| `H`, `q₀` | `a'/a` and `−a a''/a'²`. Units `8πG = 1` |

## The six pillars

There are two systems here: the whole that grows, and one new pair of occupied waves. The first set, of 24 December 2026, was about new sites of the lattice. It was removed because E8 is fixed (git: `2a28737e`, removed in `f60b5be8`). These two take its place.

**A pair of occupied waves** is made by a transition (`PairBirth`). This table is for the step with forward hops. For the silent step see [Which step?](#which-step). The hop on a link takes a carrier from a lower wave to an upper one, and the empty place it leaves is the second. That each of them persists by itself, in motion, is in `PairRecords.both_last`. No carrier is made and nothing is copied.

| Requirement | Pillar | In the birth | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | An empty upper wave, one step away at most (`NewNodes.born_linked`) | Proved |
| Finiteness | Margin | The two have parted. The chance to be undone later goes to zero (`PairBirth.undone_tail`) | Proved, if a chance is at most one over the volume |
| Conservation | Map | The totals of charge, momentum and phase stay (`KeptStep.kept_turn`, `ParticleAction.ChargeMeeting.blind_keeps`) | Proved, if the rule is the same at each place and tick |
| Conservation | Protocol | The hop on a link. If the links change, a lower wave has an upper part (`PairBirth.joins`, `opens`). The share that goes up is `PairBirth.chance_eq` | Proved. The lower waves are taken, because that is the state of least phase (`PairBirth.least_filling`, `only_filling`), and it has no charge (`neutral`) |
| Causality | Governor | One wave of light has nothing to spare (`PairBirth.one_light`), two have enough (`two_lights`) | Proved |
| Causality | Toll | Two rest phases at least (`PairBirth.pair_least`). So the number of records has a top (`KeptStep.few_records`) | Proved |

**The whole.** Candidate readings. The system is a set of nodes, and its state is their differences. Its Capacity is the spread (`WaysToGrow.only_spread`).

| Requirement | Pillar | Between meetings | In a meeting |
| --- | --- | --- | --- |
| Finiteness | Capacity | Finitely many differences cost less than a bound (`Relative.pair`) | The least cost is 2 (`Splitting.least`) |
| Finiteness | Margin | No reserve is needed with no disturbance (`MinimumMargin.optimalGain`) | Joined nodes are one minimum away from parting (`Splitting.minimum_whole`) |
| Conservation | Map | Each node keeps its step | The sum of the steps is kept. Both are proved for slow records (`KeptStep.same_kinds`), and are a premise for single ticks |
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
| Light and matter move as free waves by `TickLight` and `ForwardStep.pair`. The price is in the window `cos² ν/3 ≤ g < 1/3` (`E8Action.LightPrice.gives_off`, `ShortestWave.all_held`) | `LinkShift` |
| All nodes start at one place | 5 |
| Nodes pull each other as the inverse square. The static round load of `E8Action.CapacityMetric` has such a potential | `OneLaw` |
| Volume counts events | Account B, and the gravity law of `E8Action` |
| The rule at a site is linear in second differences | `Growth`; `E8Action.FreeFall` |
| The start is alike at every site, or repeats on some large scale. A site has finitely many states | `Alike`, `Region` |
| Energy is phase for each unit of time | `Waves` |
| Forward support is a separate reading (SCOPE, Forward split support) | `Seed`, `RestTicks` |
