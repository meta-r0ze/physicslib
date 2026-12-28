# E8Transitions — how one thing becomes more on E8

E8Transitions is the Transitions slot of the E8 level (E8Substrate → E8Action → E8Constants →
E8Transitions → E8Transfer).

**The question:** what makes a persisting node of E8 form, divide, bind or decay?

**The answer so far:** two waves of light can turn into a pair of records, and the pair parts for good. The step that does this keeps an exact bill (conservation of energy) and advances the clock by one. **The light pays. The clock does not.** What is still open is in the [TODO](TODO.md).

E8 is the set of addresses, and it does not grow. What changes is what is at the addresses.

## The chain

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

| Mark | Meaning |
| --- | --- |
| **Proved** | A theorem in Lean |
| **On a reading** | A theorem, if the named reading of E8 or PM holds |
| **By number** | A calculation, with checks, and no theorem |
| **Open** | Not shown |

### From the clock to a step

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 1 | Each tick moves the clock by one, and no history comes back to its start | Proved | [`forward_one`](TickCount.lean#L49) [`ticks`](TickCount.lean#L52) [`never_home`](TickCount.lean#L101) |
| 2 | Nodes that take the same tick have no distinction in it. So a tick that all take costs nothing | Proved | [`in_step`](TickCount.lean#L159) |
| 3 | Twelve roots move in space and do not move the clock. So a hop does not have to be a tick | Proved | [`silent_moves`](ClockStep.lean#L49) |
| 4 | Their reflections have no fair order, but for the one that does nothing. So they act at once | On a reading: nothing from outside chooses an order | [`only_idle`](ClockStep.lean#L204) |
| 5 | A hop turns the spin and moves in one act, and the act undoes itself. This fixes the even term of matter (the Wilson term, which lifts the doublers) | On a reading: a root that moves is still a reflection | [`even_forced`](RootHop.lean#L104) |
| 6 | **So E8 has this step:** one common tick, and the twelve hops as one pulse `exp(−iH)`. The clock goes on by one, nothing is lost (the step is unitary, so it can be run back), and the bill `H` is kept | Proved | [`matter_step`](RootHop.lean#L160) |

### From a step to something

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 7 | The clock pays for nothing. An event that gains or loses a whole turn of the bill has the amplitude zero (no Floquet heating) | Proved | [`no_whole_turn`](../E8Action/OnePulse.lean#L75) [`full_turn_zero`](../E8Action/PulseBalance.lean#L166) |
| 8 | The vacuum is the state with all lower waves taken (a Dirac sea). It has the least phase | On a reading: selection takes the least | [`least_filling`](PairBirth.lean#L194) [`only_filling`](PairBirth.lean#L201) |
| 9 | Light is a phase on the links of the twelve hops (a lattice gauge field). Of six numbers at a place three cost nothing. This gives two polarizations of light, equally fast in all directions | The count is proved, and the two waves along an axis. The same speed in all directions is proved to leading order in long waves | [`flat_iff`](SilentLight.lean#L52) [`light_mode`](SilentPair.lean#L206) [`flux_ratio`](RoundLight.lean#L388) [`no_mixing`](RoundLight.lean#L402) |
| 10 | **Light has the speed of matter.** Slower light is given off by fast charges, and faster light breaks up into pairs | Proved along an axis, in the limit of light matter. What is asked is that charges and light last | [`sheds_slow`](LightSpeed.lean#L133) [`long_breaks`](LightSpeed.lean#L86) [`equal_whole`](LightSpeed.lean#L185) [`equal_holds`](LightSpeed.lean#L117) |
| 11 | A pair costs two masses at least | Proved | [`pair_least`](RootHop.lean#L204) |
| 12 | **Two waves of light that meet head on turn into a pair** (pair production) | Proved to second order, along an axis, for the way light acts on the links here | [`formula`](SilentPair.lean#L136) [`conversion`](SilentPair.lean#L160) |
| 13 | The light loses just what the pair gains | Proved, in a model of the four states that take part in 12 | [`kept`](LightMatter.lean#L80) [`paid`](LightMatter.lean#L127) [`on_shell`](LightMatter.lean#L141) |
| 14 | **The pulse itself does it**, and not only its second order. At some tick both waves of light are gone and the matter is in the upper wave. This holds for each strength of the light but zero | Proved, in the same model, if no rate of the whole passes `π` for each tick | [`some_tick`](PulseShare.lean#L211) [`cube`](PulseShare.lean#L173) |

### From something to two

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 15 | Each wave of matter is a held record: it turns at one rate, and the step couples its two walls | Proved, for a mass above zero and a rate below `π` for each tick | [`matter_held`](RootHop.lean#L280) [`held_channel`](SilentPair.lean#L260) |
| 16 | The empty place that a carrier leaves turns as a record too (a hole) | Proved | [`vacancy_wave`](PairRecords.lean#L82) |
| 17 | **The two are entangled.** They leave with opposite momenta, as one state that is no product | Proved, for a packet with more than one momentum | [`entangled`](MixedStep.lean#L76) [`moving_entangled`](MixedStep.lean#L86) |
| 18 | **The two part for good.** The sum of all chances to meet is finite, and what is left of it goes to zero. This holds with the pulse going on all the time: a part of the light ends as a free pair and never comes back (scattering state) | Proved on open E8, in all three directions, to all orders in the coupling, if the two do not act on each other. The light moves too. Along one axis the coupling is that of the links, to second order in one unit; in three directions it is given. How much leaves is by number: all of it, if the light has enough. In a finite closed world each pair comes back near its start (Poincaré recurrence) | [`links_make_pairs`](LinkPair.lean#L259) [`light_waves_leave`](MovingLights.lean#L171) [`matter_leaves`](InSpace.lean#L202) [`pair_leaves`](OutForGood.lean#L458) [`moving_parts`](MovingLight.lean#L158) [`parts`](OpenRoom.lean#L155); [`returns`](SilentReturn.lean#L61) [`pair_leaves.py`](../../tools/pair_leaves.py) |
| 19 | **A slow pair can stay together** (bound state). Each takes free sites from the other, so the two cost less than two free ones. Then there is a lowest state, and the pulse only turns its phase | Proved for matter of any mass, in all three directions, on one premise: the saving goes as one over the distance | [`stays`](StaysTogether.lean#L76) [`lowest_is_there`](BoundPair.lean#L66) [`matter_bound`](WidePair.lean#L420) [`wide_pair`](BoundPair.lean#L272) [`bound_pair.py`](../../tools/bound_pair.py) |
| 20 | Making and ending a pair are one event (creation and annihilation). The phase to the neighbours says which way it goes, and then room does. **A pair that ends stays ended**: its light parts for good too | Proved, for any two parts that exchange. The light on open E8, along one axis | [`even_weights`](../PersistenceMechanics/Direction.lean#L55) [`no_phase`](../PersistenceMechanics/Direction.lean#L69) [`into_light`](OutForGood.lean#L467) [`light_parts`](OpenRoom.lean#L177) |

**The chain ends here.** One thing has become two, and the two part, stay together, or end as light. That is the question at the top.

## What follows for many

These are no steps of the chain. They say how far it goes when there are many.

| Claim | Status | Where |
| --- | --- | --- |
| The number of records has a top. It is the phase that is there over the least mass | Proved | [`few_records`](KeptStep.lean#L191) |
| `n` neighbours in step drive `n²` times as much as one (coherence) | Proved | [`in_step`](../PersistenceMechanics/Direction.lean#L78) |
| A wave with `n` units of light already in it gets about `n + 1` times the share (stimulated emission), and **this has a ceiling**, since a link counts in whole numbers | The exact rule for one link phase is proved: `n + 1` less the spring of the levels below. The ceiling is by number. On many links the exact rule holds for all steps up together, and the loss is that of the light at a place. So a large region can hold more | [`exact_weight`](LinkLadder.lean#L63) [`ladder`](LinkLadder.lean#L94) [`ladder_limit`](LinkLadder.lean#L164) [`exact_weight`](ManyLinks.lean#L63) [`per_place`](ManyLinks.lean#L88) [`stimulated`](LightMatter.lean#L165) [`link_ladder.py`](../../tools/link_ladder.py) |
| **Light does not fall in step by itself**, so growth does not run away. Bright waves feed dim ones over the matter that they make (no population inversion, so no laser) | Proved for events that keep no memory of the phase, from an empty vacuum. Proved for weak light if the events do keep it. **Open** for many full places that keep it. A shared bill alone does not do it | [`brightest_loses`](FallInStep.lean#L74) [`never_brighter`](Brightest.lean#L35) [`for_ever`](FallInStep.lean#L79) [`no_thinning`](SilentReturn.lean#L79) [`opposite_links`](SilentReturn.lean#L127) |

## In the words of physics

The names here come from what a thing does on E8. These are the usual words for the same idea. They help to find things, and **no result here takes the Standard Model as an input**.

| Here | Usual word |
| --- | --- |
| Bill | Energy, the generator of the step (Hamiltonian). It is counted as phase for each tick |
| Pulse, tick | Unitary time step. The whole is a quantum walk, or a quantum cellular automaton |
| Whole-turn slip | Energy taken from the drive of a periodic system, a multiple of `2π` for each tick (Floquet heating, umklapp) |
| Carrier, record, held record | Fermion mode, excitation, stable eigenstate |
| Lower waves, empty place | Dirac sea, hole or antiparticle |
| Links with a phase, change of frame | Lattice gauge field, gauge transformation |
| The one number of the links | Coupling constant (fine-structure constant) |
| Bound pair of a record and its empty place | Positronium |
| Light to a pair, and back | Pair production, annihilation |
| Even term | Wilson term, against fermion doubling |
| In step | Phase coherence |
| Protocol, Margin and the other pillars | See [PersistenceMechanics](../PersistenceMechanics/README.md) |

## Read on

| File | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | All results by question, with their status. Part 2 is on how far things get apart, which is another question than how many there are |
| [TODO](TODO.md) | What is not shown yet, in order. Also what is a start condition and no task |
| [`one_pulse.py`](../../tools/one_pulse.py) | A forced hop against one pulse |
| [`silent_hops.py`](../../tools/silent_hops.py), [`silent_light.py`](../../tools/silent_light.py) | Matter and light on the twelve hops, and light to a pair |
| [`readme_links.py`](../../tools/readme_links.py) | Puts the links of this page back on the right lines after an edit |

This library uses no particle content and no measured value. What fills the universe (dark and ordinary
matter, the baryon excess) is in [PMCosmology](../PMCosmology/README.md).
