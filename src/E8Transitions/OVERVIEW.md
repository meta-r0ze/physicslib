# E8Transitions — overview

All results by question, and how firm each is. It starts with the chain, from one tick of the clock to two records. The header of each module has its full list of results.

| Status | Meaning |
| --- | --- |
| **Settled**, **Proved** | A theorem in Lean, on E8 or on PM alone |
| **On a premise**, **On a reading** | A theorem, if the named premise or reading of E8 or PM holds. The premises are at the end |
| **By number** | A calculation with checks, and no theorem |
| **Ruled out** | Tried, and shown not to work |
| **Open** | In [TODO](TODO.md) |

| Layer | What it is | Does it change? |
| --- | --- | --- |
| Addresses | E8, the pattern of the differences | No. It is fixed |
| Nodes | What is at an address and takes a step at each tick | A node keeps its step until it meets another |
| Records | Waves and groups on top of the nodes. Mass is here | Yes, smoothly |

# The chain

```mermaid
flowchart LR
  A[Clock ticks] --> B[Silent roots move]
  B --> C[A step with a kept bill]
  C --> D[Light on the links]
  D --> E[Two lights make a pair]
  E --> F[Two held records, entangled]
  F --> G[They part]
  F --> H[They stay together]
  F --> I[They end as light]
```

## From the clock to a step

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 1 | Each tick moves the clock by one, and no history comes back to its start | Proved | [`forward_one`](TickCount.lean#L49) [`ticks`](TickCount.lean#L52) [`never_home`](TickCount.lean#L101) |
| 2 | Nodes that take the same tick have no distinction in it. So a tick that all take costs nothing | Proved | [`in_step`](TickCount.lean#L159) |
| 3 | Twelve roots move in space and do not move the clock. So a hop does not have to be a tick | Proved | [`silent_moves`](ClockStep.lean#L50) |
| 4 | Their reflections have no fair order, but for the one that does nothing. So they act at once | On a reading: nothing from outside chooses an order | [`only_idle`](ClockStep.lean#L205) |
| 5 | A hop turns the spin and moves in one act, and the act undoes itself. This fixes the even term of matter (the Wilson term, which lifts the doublers) | On a reading: a root that moves is still a reflection | [`even_forced`](RootHop.lean#L104) |
| 6 | **So E8 has this step:** one common tick, and the twelve hops as one pulse `exp(−iH)`. The clock goes on by one, nothing is lost (the step is unitary, so it can be run back), and the bill `H` is kept | Proved | [`matter_step`](RootHop.lean#L160) |

## From a step to something

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 7 | The clock pays for nothing. An event that gains or loses a whole turn of the bill has the amplitude zero (no Floquet heating) | Proved | [`no_whole_turn`](../E8Action/Link/OnePulse.lean#L92) [`full_turn_zero`](../E8Action/Link/OnePulse.lean#L63) |
| 8 | The vacuum is the state with all lower waves taken (a Dirac sea). It has the least phase, and the weights of a tick leave no other | Proved, given that histories have weights | [`vacuum_left`](VacuumLeft.lean#L62) [`least_filling`](Filling.lean#L39) [`only_filling`](Filling.lean#L46) |
| 9 | Light is a phase on the links of the twelve hops (a lattice gauge field). Of six numbers at a place three cost nothing. This gives two polarizations of light, equally fast in all directions | Proved | [`flat_iff`](SilentLight.lean#L52) [`light_mode`](SilentPair.lean#L206) [`flux_ratio`](RoundLight.lean#L388) [`no_mixing`](RoundLight.lean#L402) |
| 10 | **Light has the speed of matter.** Slower light is given off by fast charges, and faster light breaks up into pairs | Proved | [`sheds_slow`](LightSpeed.lean#L133) [`long_breaks`](LightSpeed.lean#L86) [`equal_whole`](LightSpeed.lean#L185) [`equal_holds`](LightSpeed.lean#L117) |
| 11 | A pair costs two masses at least | Proved | [`pair_least`](RootHop.lean#L204) |
| 12 | **Two waves of light that meet head on turn into a pair** (pair production) | Proved | [`formula`](SilentPair.lean#L136) [`conversion`](SilentPair.lean#L160) |
| 13 | The light loses just what the pair gains | Proved | [`kept`](LightMatter.lean#L80) [`paid`](LightMatter.lean#L127) [`on_shell`](LightMatter.lean#L141) |
| 14 | **The pulse itself does it**, and not only its second order. At some tick both waves of light are gone and the matter is in the upper wave. This holds for each strength of the light but zero | Proved | [`some_tick`](PulseShare.lean#L211) [`cube`](PulseShare.lean#L173) |

## From something to two

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 15 | Each wave of matter is a held record: it turns at one rate, and the step couples its two walls | Proved | [`matter_held`](RootHop.lean#L280) [`held_channel`](SilentPair.lean#L260) |
| 16 | The empty place that a carrier leaves turns as a record too (a hole) | Proved | [`vacancy_wave`](Filling.lean#L89) |
| 17 | **The two are entangled.** They leave with opposite momenta, as one state that is no product | Proved | [`entangled`](MixedStep.lean#L76) [`moving_entangled`](MixedStep.lean#L86) |
| 18 | **The two part for good.** The sum of all chances to meet is finite, and what is left of it goes to zero. This holds with the pulse going on all the time: a part of the light ends as a free pair and never comes back (scattering state) | Proved | [`links_make_pairs`](LinkPair.lean#L259) [`light_waves_leave`](MovingLights.lean#L171) [`matter_leaves`](InSpace.lean#L202) [`pair_leaves`](OutForGood.lean#L458) [`moving_parts`](MovingLight.lean#L158) [`parts`](OpenRoom.lean#L155); [`returns`](SilentReturn.lean#L61) [`pair_leaves.py`](../../tools/pair_leaves.py) |
| 19 | **A slow pair can stay together** (bound state). Two opposite charges share their field, so the two cost less than two free ones. Then there is a lowest state, and the pulse only turns its phase | Proved | [`stays`](StaysTogether.lean#L74) [`lowest_is_there`](BoundPair.lean#L66) [`charges_held`](FieldOfOne.lean#L362) [`matter_bound`](WidePair.lean#L394) [`wide_pair`](BoundPair.lean#L272) [`bound_pair.py`](../../tools/bound_pair.py) |
| 20 | Making and ending a pair are one event (creation and annihilation). The phase to the neighbours says which way it goes, and then room does. **A pair that ends stays ended**: its light parts for good too | Proved | [`even_weights`](../PersistenceMechanics/Direction.lean#L55) [`no_phase`](../PersistenceMechanics/Direction.lean#L69) [`into_light`](OutForGood.lean#L467) [`light_parts`](OpenRoom.lean#L177) |

**The chain ends here.** One thing has become two, and the two part, stay together, or end as light. That is the question of this library.

## What follows for many

These are no steps of the chain. They say how far it goes when there are many.

| Claim | Status | Where |
| --- | --- | --- |
| The number of records has a top. It is the phase that is there over the least mass | Proved | [`few_records`](KeptStep.lean#L116) |
| `n` neighbours in step drive `n²` times as much as one (coherence) | Proved | [`in_step`](../PersistenceMechanics/Direction.lean#L78) |
| A wave with `n` units of light already in it gets about `n + 1` times the share (stimulated emission), and **this has a ceiling**, since a link counts in whole numbers | The exact rule for one link phase is proved: `n + 1` less the spring of the levels below. The ceiling is by number. On many links the exact rule holds for all steps up together, and the loss is that of the light at a place. So a large region can hold more | [`exact_weight`](LinkLadder.lean#L65) [`ladder`](LinkLadder.lean#L96) [`ladder_limit`](LinkLadder.lean#L166) [`exact_weight`](ManyLinks.lean#L63) [`per_place`](ManyLinks.lean#L88) [`stimulated`](LightMatter.lean#L165) [`link_ladder.py`](../../tools/link_ladder.py) |
| A free charge that is fast enough for its mass has enough to give off light. The border for its rate over its rest rate goes as one over the root of the mass | Proved along an axis, with an amplitude that is not zero. The border is by number. That it goes off, and how fast, is open | [`fast_sheds`](Emission.lean#L146) [`allowed`](Emission.lean#L69) [`recoil`](Emission.lean#L28) |
| **The current of a hop is the group speed of the wave**, in each direction | Proved | [`velocity`](Current.lean#L84) [`links`](Current.lean#L103) |
| **One field goes along with a charge at a steady speed.** When the speed changes, the old field less the new one goes off as light | Proved for weak waves and a source that is given, away from `ω = k·v`. That the two are held together in the whole pulse is open | [`steady`](Following.lean#L47) [`after`](Following.lean#L90) [`secular`](Following.lean#L75) |
| **Light does not run away**, so growth does not either. Bright waves feed dim ones over the matter that they make (no population inversion, so no laser). A bright state is one of very few, and an event that loses nothing never gives a few states a great chance | Proved, at each strength, for any number of full places and with all phases kept, up to how special the start is. For waves alike in their bill, in a finite part of the world | [`never_runs`](RareBright.lean#L142) [`bright_few`](RareBright.lean#L121) [`brightest_loses`](FallInStep.lean#L74) [`never_brighter`](Brightest.lean#L35) [`no_thinning`](SilentReturn.lean#L79) |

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
| Does it stay at a place? | No. A state at one place has all momenta, and each has its own rate (`OneToTwo.matter_not_at_a_place`, `wall_not_at_a_place`). The place of the rest record is put in (`place_is_given`). What is held is the relation of its parts (`PersistenceMechanics.HeldRecord.never_moves`) |
| Can two be entangled? | Yes, and each is a whole record. This costs nothing and saves nothing (`JointEnds`, `E8Action.Execution.JointRest`). The two of a pair are entangled if the packet has more than one momentum (`MixedStep.entangled`) |
| What does it cost? | `√(d² + 1)` for one refresh at rest. This is not `Z = α⁻¹`, which is the price of a minimal defect. An empty node has no price above the background (`E8Action.Execution.NodeBill`) |
| When does it fail? | If its phase for each tick is more than its lines hold (`PersistenceMechanics.Upkeep.regimes`). A turn of the clock gives room and no work, and room that is not used is gone (`reserve_is_clock`) |

## Which step?

The clock asks that its reading goes on by one at each tick. It does not ask for a hop (`ClockStep`).

| | Hop by a forward root | Hop by a silent root |
| --- | --- | --- |
| Which roots | Six, one for each way along an axis | The twelve slice roots, `√2` hops each (`ClockStep.silent_moves`) |
| What moves the clock | The hop itself, so it is forced | One step that stands still and that all take. It costs nothing (`TickCount.in_step`) |
| Is a bill kept? | No, if light goes over to a pair (`E8Action.OnePulse.forced_or_kept`, `WhichHop.no_bill`) | Yes, for one pulse (`ClockStep.on_e8`, `RootHop.matter_step`) |
| Limit of one hop for each tick | Strict (`Space.one_hop`) | Not strict. The speed is a rate. What gets past `n` places falls off as `(B t)ⁿ/n!`, so there is a top speed all the same (`Reach.far_pulse`, `edge`) |
| Results that rest on it | `WhichHop.no_bill`, which rules it out | `RootHop`, `SilentLight`, and all that follows |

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

**No event gains or loses a whole turn of the bill** (`E8Action.OnePulse.no_whole_turn`). A tick keeps a phase only up to `2π`, so the clock alone would not see such a slip. A step with a forced hop has it: each event has a mirror half a turn away (`WhichHop.mirror`).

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
| Does a hop write its spin on the link? | **Yes, if the link takes momentum.** The two parts across the way turn the spin (`SpinWrite.magnetic`). A second charge that reads the link makes spins alike cost more, for the colours of a baryon and of a meson, and two times as much in the meson (`exchange`, `colour`, `contact`). The size is small ([HadronAction](../HadronAction/OVERVIEW.md)) |
| Does the plane of light turn on its way? | **No, for light alone.** The bill of the triangles has no imaginary part at any momentum (`NoTwist.bill_real`), so a wave and its mirror wave have one rate (`both_hands`). The two waves with a plane have one rate too, at each momentum: the six links are the edges of a tetrahedron, and the rate does not see which of two waves is taken (`bill_is`, `two_waves`). In the step of all links the two differ a little at short waves (`E8Action.CoupledStep`, by number). Matter in the pulse is left out |
| What fixes the number of links that light goes over in a tick? | **Nothing in the clock, the held record, the speeds or `α`** (`Pace.family`, `held`). It is the mass of the electron in units of the links. The links have a clock of their own: light goes one link in each of its steps (`E8Action.CoupledStep.speed`). Counted in these steps the number drops out of the prices (`Pace.one_for_one`) |
| What sets the strength of a link? | **How many readers a triangle has in one step** (`Readers.light`, `colour`). The other five pillars of a reading are there, and none speaks of this number. One reader would give light `α = 1/(4π)` (`once_is_not_light`), so "read once" is no law for the strength. Light has `Z/(4π)`, about `10.9`. For colour one set is the least, so `g² = 2` is the most (`at_most`). If one set reads both, colour has `8/3 · α` at a link (`common`). The prices agree with those from the speed of light (`same_prices`) |
| How many readers has light, if slots read and not states? | With `k` slots in a step of light and one reading of each link for each slot there are `k/4` (`Readers.slots`). A whole refresh in a step gives exactly the Capacity term of `Z` (`is_capacity`). But in E8 a step goes on by one slot, and this is too few (`one_slot_fails`). With one clock for links and electron the vacuum can not make up for the rest either (`one_clock`, `tools/link_length.py`). So this is left only if the links have a refresh of their own |
| Can E8 count its readers? | **Yes, if each state that a link moves knows for itself if its triangle is flat** (`ChannelReaders.must_read`). A state is a channel and a spin, so there are `32`, with eight sets of three colours (`states`). Light then has `3/(128 π)`, `1/134.04`, at a link (`two`), and colour `g² = 1/4`. `e²/g² = 3/8` at a link (`ratio`), and the weak strength is that of colour (`weak`) |
| Do light and colour go with one length of a link? | **Two of three parts do.** Light is the left turn and the rest, and the two do not mix (`ThreeStrengths.two_turns`). A turn that swaps `N` states loses readers with `N/6` for a step (`loss`), and whole places of matter add to all alike (`matter_alike`). So light can get stronger on the way out (`stronger`). By hand, with a link as long as gravity says, 32 readers fit colour and the left turn at the mass of the Z to two parts in fifty. The rest fails, `73` for `59` |
| Does E8 swap the two signs on the right wall too? | **It allows it, and nothing asks for it.** No root swaps a sign (`BothWalls.not_one`), and two do, in six ways (`two`), on both walls alike. The left wall is picked by the reference, and the least change that moves it leaves the right wall alone (`left_only`) |
| How much of its spin does a moving record keep? | **As much as it holds.** Of the bill `E` the part `W` joins the two walls, and the spin kept is `(1 + 2 W/E)/3` (`HeldSpin.kept`). All of it with no motion, a third with no hold (`all_hold`, `no_hold`) |
| What is the hold of a quark in a whole, with no wave named? | **The slope of the bill.** The join is what the whole costs more if each quark gets a little more hold of its own (`JoinSlope.slope`). In a wave it is `W/E` (`joined`). A quark keeps `(1 + 2 J)/3` of its spin |
| What do the filled lower waves do to a record? | **They change its motion and its hold.** A trade of places with them leaves a record of the same form (`FilledHold.trade`). With positive weights the hold never gets less (`more_hold`). In a whole with no colour the weights have both signs, and by number most waves get hold and the few near rest lose some. They have no spin (`no_spin`) |
| How does a quark feel a pair with no colour? | **As a turn of its hold.** The motion does not see it (`WallTurn.motion_same`). A slope of the turn is read by the spin, with one half (`slope`, `half`). In standard terms this is how a pion couples |
| What becomes of the even part of a hop on a long link? | **It falls.** Beyond the mass it is less than the momentum times the motion (`EvenFalls.falls`), and `b` links together have one part in `b` of it (`grouped`). What a long link gets by reading places together is no hold: there is a turn that it keeps exactly (`blind`, `turned`, `turns_back`). By number a quark in a nucleon keeps its spin all the same, so its hold is from the price of a long link |
| What part of a hop sees the spin? | **One over two times the hold** (`SpinShare.writes`, `share`). So two records read each other's spin with one over the product of their holds (`pair`) |
| How many records go through a way in a tick? | **One at most** (`OneWay.one_for_a_tick`), at each speed. Filled waves that a field moves from one wall to the other are a count too (`flow`), and in standard terms this is the anomaly |
| And in three directions? | **Yes**, for a packet around each momentum along an axis, with room in all directions (`InSpace.matter_leaves`). If the light can go over to several pairs, each gets a part that does not come back (`leaves_in_space`) |
| When is a state held if there is a way out? | **It is held if and only if the way is closed**, for a weak coupling. If it costs less than each product, there is a state with one rate for the whole, for each strength, and the overlap with it never fades (`OpenOrClosed.closed_held`, `never_fades`). At a rate that the products can have there is none (`open_none`), and below them there is none either, if the coupling is weak enough (`below_none`) |
| How fast does an open state go? | **By an exponential law, and only the products with its own bill set the rate.** The pulse loses nothing, and the state follows from its own past alone (`HowFast.memory`). For the coupling `f h` and the time `τ/f²`, what is left of it goes to `exp(−2π ρ τ)` as `f` goes to zero, with `ρ` the density of the products at its bill (`decays`). So at the end nothing is left (`all_goes`). At a fixed coupling the corrections are not bounded |
| What if a charge pulls one of the products? | **Its wave is higher at the charge, and the state goes faster.** For a pull of one over the distance the square of the wave is higher by `2πη/(1 − exp(−2πη))` (`PulledWave.wave`, `height`). It is worked out from the law of the wave, with nothing else put in |
| How hard does a moving charge pull on a wave of light? | **With `v √(q/(2ω))`**, for the price `q` of a unit on a link, the rate `ω` and the group speed `v` (`UnitPull.pull`, `units`, `Current.velocity`). This is the usual `e v/√(2ω)` with `e² = q`. For weak waves, with no recoil |
| What light does a charge give when it starts to move? | **The empty wave gets `n` units with the part `exp(−m) mⁿ/n!`** (`SuddenLight.part_is`), and the parts add up to one (`parts_whole`), so nothing is lost. `m` is the mean number of units. Over all directions it is `(2α/π)(artanh β/β − 1) dω/ω` (`directions`). Put in: the size of the pull of a moving charge on light. For waves with a bill far below that of the charge |
| When do two stay together? | If their mean bill is below that of two free ones (`StaysTogether.stays`). The field of two opposite charges is a term that acts on both. For a wide state the saving wins (`spread_wins`), since its mean goes as one over the width (`FieldOfOne.field_mean`) |
| What is the field of a source at rest? | **On open E8 there is one, and it fades** (`FieldOfOne.there`). It is nowhere below zero (`not_below`), and within the distance `L` it adds up to `q L²/24` at least (`near`). This comes from the law of the links alone. The silent hops keep the parity of a place, so the field is zero at each second place |
| What is the bound pair? | **A lowest state that is there, with one bill** (`BoundPair.lowest_is_there`, `wide_pair`). The pulse only turns its phase (`only_turns`), so it is a held record. For matter of any mass and in all three directions there is one, however small the saving is (`WidePair.matter_bound`). This holds for two opposite charges (`FieldOfOne.charges_held`). By number it is `(64/m + 16)/s` hops wide for a small saving `s/r` (`tools/bound_pair.py`). If it can end as light, it does so for good (`OutForGood.into_light`) |
| Is light counted as an oscillator counts? | For weak light. A link counts in whole numbers, so the weight of a step up is `n + 1` less the spring of the levels below (`LinkLadder.exact_weight`, `ladder`). By number it has a ceiling. On many links the loss is that of the light at a place, so a wave on twice as many places holds twice as much (`ManyLinks.exact_weight`, `per_place`, `room`) |
| What sets the speed of light? | **That things last.** If it is slower than matter, fast charges give it off (`LightSpeed.sheds_slow`). If it is faster, one wave of it breaks up into a pair (`long_breaks`). So in the limit of light matter the two are the same. At the same speed no wave of light breaks, for each mass (`equal_whole`), and a charge holds itself up to a momentum that grows as the third root of its mass (`equal_holds`). All along an axis |
| What sets the price of a hop? | **The triangles.** They take time and place alike, so light goes one place for each tick (`HopPrice.wave_reads`, `light_rate`). Matter on the silent roots goes `4√2 c` (`goes`), and the two have to be one. So `c = √2/8` (`hop_price`). For weak links |
| What does not hold? | Very fast charges. They give off light until they are slower. They are still there, and so is the bill |
| Does one free charge give off light? | **Yes, if it is fast enough for its mass.** The hop has an amplitude for it, with the recoil (`Emission.recoil`, `vacuum_block`), and there is a case where rate and momentum are both kept (`allowed`). It has enough for a long wave if `m ≤ 16 (1 − cos q)` (`fast_sheds`), along an axis. By number the border is at a rate of `1.82/√m` times that at rest, with `m` the rest phase over the price of a hop. How long it takes is open |
| What does a hop write on its link? | **One unit. One sixth of its square is the change of the field that Gauss asks for, and five sixths go round** (`Write.direction`, `split`). The five sixths are not all light (`uniform`), and what goes off is no fixed amount for each hop. For long waves the count of light is the one of `SuddenLight`, with the same number in front, on named premises (`soft_count`) |
| Does a charge that is held with its field give off light? | **No** (`Write.stationary`). `Emission` starts with a free wave without its field |
| Which field goes with a charge at a steady speed? | **Exactly one, if no wave of light has the rate `ω = k·v`** (`Following.steady`). At `ω = k·v` there is none, and that wave grows with the time (`secular`). When the speed changes, the light is the old field less the new one (`after`), and no sum over the hops |
| Does slow short light harm a slow charge? | **Not a slow charge that starts from rest.** Short light on the lattice is slower than long light, so a source that is given can meet it (`Following.short_pole`). A free charge has to pay, and the light can not cost more than its rate above rest (`needs`). By number the first light opens where the charge gets about as fast as long light (`tools/recoil.py`). A wave high in the band can stand still and still give off light |
| Do the whole numbers on the links matter for this? | Not at the strength that is read. In the vacuum the number on a link is spread over `⟨n²⟩ = 6.8`, and the whole numbers show by `10⁻⁵⁸`, by number and for small phases (`tools/whole_numbers.py`) |
| What does this say about the size of a hop? | A free charge of a rate `γ` over its rest rate that is seen to last needs `m ≤ 3.3/γ²`, if the light goes off at once. With `ρ` hops of light in an update of the electron (`ParticleSubstrate.HopsPerUpdate.gap_is`, `m = 4√2/(43 ρ)`) this is `ρ ≥ γ²/25`. Electrons of LEP had `γ` near `2 · 10⁵`, so `ρ` would be `1.6 · 10⁹` or more. **This is a test and no input.** It waits for the field that goes with the charge, the rate of this decay, and for the electron on the silent hops |

`LightMatter` keeps light, matter and interaction together. At definite occupations the mean interaction vanishes. Absorbing one unit from each opposite wave at rate E(q) pays E(q)+E(−q). The reverse squared coefficient gains (n+1)(l+1) for distinct modes holding n and l units under the normalized oscillator rule. This compares emission into different initial occupations.

For 0 < m < π, `MovingLight.moving_parts` gives an interval above threshold with nonzero band transition. A smooth spectrum of incident momenta feeds that coefficient into `OpenRoom.parts` on the infinite axis. The squared amplitude remaining in the tail at each fixed separation tends to zero under free propagation.

## Which way does it go?

**A shared bill does not bring light in step.** Two links of one triangle can stay opposite in a free wave (`SilentReturn.opposite_links`, in the transverse gauge). In a finite closed world a mismatch that is there at the start never goes away for good (`no_thinning`). Agreement for a time is left open.

**Making and ending a pair are one event, run in two ways**, with the same share (`SecondOrder.second_both`). What goes back and forth is no held record. The even mix of the two is one, and in it nothing goes either way (`PersistenceMechanics.Direction.mix_held`, `mix_still`).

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
| Is there an event? | **No, at no rate.** A full turn is `−1` for one carrier and `1` for two (`OneToTwo.one_never_two`) | **Not in the moves we have.** They do not read the spin and keep the two together (`same_move`, `Division.lines_never_part`) | **Yes** (`PulseShare.some_tick`, `LinkPair.links_make_pairs`) |
| Who pays | – | – | The light. One wave has not enough (`LightSpeed.equal_whole`), two have (`SilentPair.conversion`, `LightMatter.paid`) |
| What the two keep | – | All six pillars each | A rate and a coupling (`RootHop.matter_held`) |
| Held records | Same | Same | Two more. The number of carriers is the same |

* **The empty place is a record of the many** (`Filling.vacancy`, `vacancy_wave`).
* **The way back** gives phase and momentum to the light, and the whole has lost nothing. That a record stays ended needs room without end (`PersistenceMechanics.DecayRoom.finite_no_law`). Open E8 has it: the two waves of light part for good (`OpenRoom.light_parts`), also while the pulse goes on (`OutForGood.into_light`).
* **If two become one**, a rest has to hold what is missing (`PersistenceMechanics.Population.fusion`).

**These are no births:** `Birth`, `Split` and `Meeting.fuse_iff` write one sum in two ways. `Reproduction.root_writes` acts inside one node. `Opening`, `OwnRoute` and `PMCosmology.CoherentOpening` change which sites are taken. `Spread` and `PMCosmology.ClosedStart` have a fixed number of nodes.

**From the study of cellular automata.** Reversible rules on changing networks do not make a node without help. Either new names are parts of the old name, or each node has a hidden store of blank nodes (Arrighi, Durbec, Emmanuel, arXiv 1805.10330). For E8 the lower waves are such a store (`Filling.least_filling`). It holds carriers and no phase.

# Part 2. What a load does, seeds and meetings

How things get apart, the growth of a sky and the test against data are in [PMCosmology](../PMCosmology/OVERVIEW.md). That work is parked, and nothing here uses it.

## What a load does to a site

A load changes the clock of a site by the factor `N` and the length of its cell by `b`. All of this is in `LoadedSite`. **No operation of the machine that does this is known.**

| Question | Answer | Status | Theorem |
| --- | --- | --- | --- |
| Is a load a queue? | No. Nothing in the machine waits, and two records with no coupling move as if each were alone | Settled | `never_waits`, `side_by_side` |
| How often does a loaded site count in a tick? | `N b³` times, for matter by what its clock says, and for light by its speed. The pull between atoms then stays | On the premise that a site has a clock and a length | `clock_fixes`, `light_fixes`, `pull_fixes` |
| Who does the further work? | Nobody. A record is smaller in sites and slower in ticks | Settled | `cell`, `native_count` |
| What happens to the links? | Both prices get the factor of a hop, since space has three directions. So `α` stays | On the same premise | `together_iff`, `as_a_hop`, `alpha_stays` |
| Is there a second way to this? | Yes. Light with the speed of matter and one `α` ask for it, and light that is not sent back too | Settled | `links_follow`, `no_echo` |
| What is wrong with it? | The part of the pull that comes from the vacuum of matter drifts with the length of a cell | Open | `far_drifts`, `price_follows` |
| Can a record see that it is at a loaded site? | By short waves, yes. For hops that are fine against the wave, no | Settled | `scale_seen`, `blind_when_fine` |
| Does light break up there? | No | Settled | `light_whole` |
| What is a fast record or light worth? | Its bill goes down with the depth by more than that of rest. For light it is twice as much | On `N b = 1` | `response`, `response_light` |
| What holds `N` and `b`? | By the one bill of small changes, `√b` and `N √b` add up at rest. This is the round solution of General Relativity | On the count `N b³` at each scale | `both_bill`, `product`, `round`, `chart` |
| Is `N b = 1` near a load a premise? | No. To first order it is an outcome, and the bend of light is the measured one | On the same | `outcome`, `bend_by_tie` |
| Do depths add up for many loads? | Only if `N b = 1` is put in by hand | Settled | `tied`, `parts` |
| Are two loads independent, since no order is preferred? | This does not follow. Loads that take from one capacity are off by `a c/ν²` | Settled | `order_free`, `shared_defect` |

**Rest and inertia** (`RestAndInertia`):

| Question | Answer | Theorem |
| --- | --- | --- |
| Does a record resist a push by its rest rate? | **Not in the step of matter as it is.** The inertia is `m/(1 + m/4)`, with `m` in prices of a hop. So records of different `m` do not fall alike | `moving`, `resists`, `tools/spread_record.py` |
| How large is this? | Free fall asks for an `m` of the electron below about `10⁻⁹`. The tick of `ClockScale` with light at one hop for a tick at most gives `0.1` | By hand |
| Is there a way out in the same rule for a hop? | The even part of a hop can stand at a fifth matrix and not at that of rest. Then the inertia is the rest rate, exactly | `fifth_apart`, `fifth_undone`, `apart_square`, `moving_apart` |
| Does E8 allow it? | **Not if a mirror keeps both terms.** Each lift of a reflection keeps one of the two matrices and turns the other. The cover of the walk (`WilsonRoots.link_covariant`) has single mirrors in it | `first`, `second`, `one_line` |
| Then what is left? | **A hop that is far smaller than the wave of a record.** The one root update of `ClockScale`, `1/43` of the time of the electron, can then not be the hop of space. Light says so too: one wave on one line with a turn of `π` for each update has `69` MeV at most, and light of `1.4 · 10¹⁵` eV is seen | By hand, `E8Action.Execution.ModeRecord.single_line_iff` |

## Seeds, meetings and ticks

### 1. How can a seed open? — On a premise

A seed is one sum that comes apart into the four ticks of a tetrahedron.

| Result | Status | Theorem |
| --- | --- | --- |
| The tetrahedron is the least frame with no preferred direction | Settled | `Seed.least_frame`, `Volume.four_even` |
| The sum fixes the picture | On a premise: all parts are forward roots | `Seed.forced`, `seed_opens` |
| With silent roots a line and a plane are possible too | Settled | `Release.line_tree`, `plane_tree`, `pm_permits_all` |
| The "released cost" is work | Ruled out. It is the overlap of the ticks | `Release.cross_terms`, `same_bill` |
| The cheap seed (cost `12`) opens by a symmetric rule to one frame | Ruled out. It has six frames | `Opening.cheap_cannot`, `counted` |
| All six frames at once | Possible as an entangled state. No known event makes it from one frame | `PMCosmology.CoherentOpening.kept`, `cannot_reach` |
| The seed of cost `20` opens with no choice | Settled | `Opening.dear_opens`, `Seed.one_way` |
| The machine can part four channels of one site | Settled | `E8Action.SiteSeparation.tetrahedron_reached`; `OwnRoute.opens` |
| Rules that prefer no corner: all stand still, or all go their own way | Settled | `OwnRoute.rules`, `forced_iff` |

**Open:** why the four channels are at one site at the start.

### 2. Can one node of the lattice become two? — Ruled out, or no event known

| Result | Status | Theorem |
| --- | --- | --- |
| One tick becomes two | Ruled out, if the sum is kept | `Birth.one_stays_one`, `number_kept` |
| The machine copies from one cell to another | Ruled out | `Birth.native_cannot_copy` |
| The root event copies inside one address, at no cost | Settled | `Reproduction.root_writes` |
| `rest` is the sum of two ticks that go to opposite sides, at no cost. No event is shown that parts them | Settled | `Birth.rest_splits`, `RestTicks.rest_tips` |
| PM asks for more nodes | Ruled out | `Birth.closed_world` |
| PM forbids more nodes | Ruled out | `Reproduction.more_nodes_obey` |

### 3. What happens when nodes meet? — On a premise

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

### 4. What is a tick? — Settled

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
| A split of twice the least cost is free, in 7 ways that are alike | `Splitting.free_iff`, `Split.even_split`, `split_entangled` |

# Part 3. Lists

## What the modules are

| Kind | Modules |
| --- | --- |
| E8 geometry of ticks, steps and splits | `TickCount`, `TickRecord`, `RestTicks`, `Relative`, `Meeting`, `Space`, `StepCharge`, `TickSpeeds`, `Redshift`, `Split`, `Spread`, `Volume`, `Seed`, `Release`, `Opening`, `OwnRoute`, `AllAxes`, `QuietNode`, `PortRoots` |
| What the clock asks of a step, light on it, and its matter | `ClockStep`, `SilentLight`, `RootHop`, `SilentPair`, `SpinWrite`, `NoTwist`, `Pace`, `HopPrice`, `Readers`, `ChannelReaders`, `ThreeStrengths`, `BothWalls`, `HeldSpin`, `JoinSlope`, `FilledHold`, `WallTurn`, `EvenFalls`, `SpinShare`, `OneWay`, `LightMatter`, `LinkLadder`, `PulseShare`, `MovingLight`, `SilentReturn`, `OpenRoom`, `MixedStep`, `WhichHop`, `OwnCount`, `EvenCount`, `Reach`, `RoundLight`, `OneWave`, `LightSpeed`, `ManyLinks`, `OutForGood`, `InSpace`, `StaysTogether`, `BoundPair`, `WidePair`, `OneNumber`, `TwoStrengths`, `SecondOrder`, `LinkPair`, `Emission`, `Write`, `Current`, `Following`, `OpenOrClosed`, `HowFast`, `PulledWave`, `SuddenLight`, `UnitPull`, `MovingLights`, `HeavyLight`, `FallInStep`, `Brightest` |
| From one record to two | `OneToTwo`, `JointEnds`, `Filling` (which waves are taken, and the empty place), `VacuumLeft` (why these) |
| Limits of the native machine | `Division`, `SplitRecord`, `Birth`, `Reproduction` (from `NativeCarrierState`, `HomogeneousRouting`, `InBandRootReadout`) |
| What an event keeps, and what a load does | `KeptStep`, `LoadedSite`, `RestAndInertia` |
| What does not grow, or need not | `Still` |

| Script | What it looks at |
| --- | --- |
| [`one_pulse.py`](../../tools/one_pulse.py) | A forced hop against one pulse |
| [`silent_hops.py`](../../tools/silent_hops.py), [`silent_light.py`](../../tools/silent_light.py) | Matter and light on the twelve hops, and light to a pair |

## Tried and removed

These were closed and nothing uses them. The proofs are in git at `371d6d5a`.

| Attempt | Result | Module there |
| --- | --- | --- |
| Slow records from ticks alone: a ring that passes its steps on | It can be as slow as we want, but it has to be set at the start. Packets do the job (`ParticleSubstrate.Packet.slow_packet`) | `SlowRecord` |
| A rule with no names that trades steps | Pairs form, hold and break. They are not slow, and a slow ring cannot start by itself | `Trade` |
| Records that break up push the sky | No. The centres go on as before | `SlowRecord` |
| Gaps in the links weaken the pull, or look like dark mass | No. All links of the machine are active, and what goes out is the source inside | `ActiveLinks` |
| Single events change the law with distance | No. The mean goes as the chance, for each answer | `RareEvents` |
| `Λ` from the scatter of the count in a cone | It is a steady term `c/t²`, so the growth is that of matter alone | `CountScatter` |
| The cost of an empty cell drifts with the age of the world | No. A cell has finitely many states | `EmptyCell` |
| A pull that travels by itself | It has a third wave, and on a closed lattice it passes each capacity | `PMCosmology.MovingPull.runs_away` |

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

## The words of physics

The names here come from what a thing does on E8. These are the usual words for the same idea. They help to find things, and **no result here takes the Standard Model as an input**.

| Here | Usual word |
| --- | --- |
| Bill | Energy, the generator of the step (Hamiltonian). It is counted as phase for each tick |
| Pulse, tick | Unitary time step. The whole is a quantum walk, or a quantum cellular automaton |
| A whole turn of the bill | Energy taken from the drive of a periodic system, a multiple of `2π` for each tick (Floquet heating, umklapp) |
| Carrier, record, held record | Fermion mode, excitation, stable eigenstate |
| Lower waves, empty place | Dirac sea, hole or antiparticle |
| Links with a phase, change of frame | Lattice gauge field, gauge transformation |
| The one number of the links | Coupling constant (fine-structure constant) |
| Bound pair of a record and its empty place | Positronium |
| Light to a pair, and back | Pair production, annihilation |
| Even term | Wilson term, against fermion doubling |
| In step | Phase coherence |
| Protocol, Margin and the other pillars | See [PersistenceMechanics](../PersistenceMechanics/README.md) |

## The six pillars

There are two systems here: the whole that grows, and one new pair of occupied waves. The first set, of 24 December 2026, was about new sites of the lattice. It was removed because E8 is fixed (git: `2a28737e`, removed in `f60b5be8`). These two take its place.

**A pair of occupied waves** is made by a transition, in the silent step. The hop on a link takes a carrier from a lower wave to an upper one, and the empty place it leaves is the second. No carrier is made and nothing is copied. That each of the two is a held record is in `RootHop.matter_held` and `Filling.vacancy_wave`.

| Requirement | Pillar | In the birth | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | One carrier for each wave (`E8Action.CarrierStatistics.exclusion`), so the upper wave has to be empty | Proved |
| Finiteness | Margin | The two have parted, and a part of them never comes back (`LinkPair.links_make_pairs`, `OutForGood.pair_leaves`) | Proved |
| Conservation | Map | The totals of charge, momentum and phase stay (`KeptStep.kept_turn`, `ParticleAction.ChargeMeeting.blind_keeps`) | Proved, if the rule is the same at each place and tick |
| Conservation | Protocol | The hop writes its link (`E8Action.LinkWorld.must_write`, `pulse_law`), and light with a part of the pair's bill opens it (`SilentPair.formula`, `PulseShare.some_tick`) | Proved. The lower waves are taken, because that is the state of least phase (`Filling.least_filling`, `only_filling`), and it has no charge (`neutral`) |
| Causality | Governor | One wave of light has not enough, for each mass (`LightSpeed.equal_whole`). Two have, and what they lose the pair gains (`LightMatter.paid`, `on_shell`) | Proved along an axis |
| Causality | Toll | Two rest phases at least (`RootHop.pair_least`). So the number of records has a top (`KeptStep.few_records`) | Proved |

## Premises

| Premise | Used in |
| --- | --- |
| The distance in space is what the slice roots of the clock-aligned D₄ see | `Space` |
| A meeting keeps the sum of the steps. Two nodes that join count as one | 3, 9, 10 |
| Nodes change their steps only where they are together | 3 |
| A carrier acts by the reflection in its own root, and gives off a copy | `SplitRecord`, `PMCosmology.OwnTurn` |
| A record is where its phase is stationary, and a spectral line follows its phase | 4 |
| Forward support is a separate reading (SCOPE, Forward split support) | `Seed`, `RestTicks` |
