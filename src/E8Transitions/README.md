# E8Transitions — how one thing becomes more on E8

E8Transitions is the Transitions slot of the E8 level (E8Substrate → E8Action → E8Constants →
E8Transitions → E8Transfer).

**The question:** what makes a persisting node of E8 form, divide, bind or decay?

**The answer so far:** two waves of light can turn into a pair of records, and the pair parts for good. The step that does this keeps an exact bill (conservation of energy) and advances the clock by one. **The light pays. The clock does not.** Not proved: that E8 takes this step, and that light acts on the links in this way.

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
  G --> H[Many]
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
| 9 | Light is a phase on the links of the twelve hops (a lattice gauge field). Of six numbers at a place three cost nothing. This gives two polarizations of light, equally fast in all directions | The count is proved, and the two waves along an axis. The same speed in all directions is by number | [`flat_iff`](SilentLight.lean#L52) [`light_mode`](SilentPair.lean#L206) [`silent_light.py`](../../tools/silent_light.py) |
| 10 | A pair costs two masses at least | Proved | [`pair_least`](RootHop.lean#L204) |
| 11 | **Two waves of light that meet head on turn into a pair** (pair production) | Proved to second order, along an axis, for the way light acts on the links here | [`formula`](SilentPair.lean#L136) [`conversion`](SilentPair.lean#L160) |
| 12 | The light loses just what the pair gains | Proved, in a model of the four states that take part in 11 | [`kept`](LightMatter.lean#L80) [`paid`](LightMatter.lean#L127) [`on_shell`](LightMatter.lean#L141) |
| 13 | **The pulse itself does it**, and not only its second order. At some tick both waves of light are gone and the matter is in the upper wave. This holds for each strength of the light but zero | Proved, in the same model, if no rate of the whole passes `π` for each tick | [`some_tick`](PulseShare.lean#L211) [`cube`](PulseShare.lean#L173) |

### From something to two, and to many

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 14 | Each wave of matter is a held record: it turns at one rate, and the step couples its two walls | Proved, for a mass above zero and a rate below `π` for each tick | [`matter_held`](RootHop.lean#L280) [`held_channel`](SilentPair.lean#L260) |
| 15 | The empty place that a carrier leaves turns as a record too (a hole) | Proved | [`vacancy_wave`](PairRecords.lean#L82) |
| 16 | **The two are entangled.** They leave with opposite momenta, as one state that is no product | Proved, for a packet with more than one momentum | [`entangled`](MixedStep.lean#L76) [`moving_entangled`](MixedStep.lean#L86) |
| 17 | **The two part for good.** The sum of all chances to meet is finite, and what is left of it goes to zero | Proved on open E8, along one axis, if they do not act on each other after the event. In a finite closed world each pair comes back near its start (Poincaré recurrence) | [`moving_parts`](MovingLight.lean#L158) [`parts`](OpenRoom.lean#L135); [`returns`](SilentReturn.lean#L61) |
| 18 | Making and ending a pair are one event. The phase to the neighbours says which way it goes, and then room does | Proved, for any two parts that exchange | [`even_weights`](../PersistenceMechanics/Direction.lean#L55) [`no_phase`](../PersistenceMechanics/Direction.lean#L69) |
| 19 | The number of records has a top. It is the phase that is there over the least mass | Proved | [`few_records`](KeptStep.lean#L163) |
| 20 | `n` neighbours in step drive `n²` times as much as one (coherence) | Proved | [`in_step`](../PersistenceMechanics/Direction.lean#L78) |
| 21 | A wave with `n` units of light already in it gets about `n + 1` times the share (stimulated emission), and **this has a ceiling**, since a link counts in whole numbers | The exact rule for one link phase is proved: `n + 1` less the spring of the levels below. The ceiling is by number. For a wave on many links it is open | [`exact_weight`](LinkLadder.lean#L63) [`ladder`](LinkLadder.lean#L94) [`ladder_limit`](LinkLadder.lean#L164) [`stimulated`](LightMatter.lean#L165) [`link_ladder.py`](../../tools/link_ladder.py) |
| 22 | Light falls in step by itself, so that growth can run away in one region | **Open.** A shared bill alone does not do it | [`no_thinning`](SilentReturn.lean#L79) [`opposite_links`](SilentReturn.lean#L127) |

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
| Light to a pair, and back | Pair production, annihilation |
| Even term | Wilson term, against fermion doubling |
| In step | Phase coherence |
| Protocol, Margin and the other pillars | See [PersistenceMechanics](../PersistenceMechanics/README.md) |

## What this does not show

| Not shown | Do we need it? | State |
| --- | --- | --- |
| **That E8 takes this step** | **Yes.** All of the chain stands on it. The forced hop is out: it keeps no bill if light can act on matter ([`no_bill`](WhichHop.lean#L82)). **If a hop changes the place and nothing else, only the twelve are left** ([`only_twelve`](WhichHop.lean#L168), [`place_is_all`](OwnCount.lean#L97)). All other hops give matter a fourth direction to go ([`other_address`](OwnCount.lean#L83), [`drifts`](OwnCount.lean#L69)), and it is not the own clock of a record that moves ([`no_own_clock`](OwnCount.lean#L54)). That a hop changes only the place is a reading | [TODO](TODO.md) 1 |
| **That light acts on the links in this way** | **Yes**, for 11 to 13. The counting of light follows from the whole numbers of a link, for weak light and one phase ([`exact_weight`](LinkLadder.lean#L63)). For a wave on many links it is left | [TODO](TODO.md) 2 |
| **The event with all of the light and matter** | **Not for the chain.** 13 has the event in the pulse to all orders, in a model of four states. What is left out is other waves and more pairs | [TODO](TODO.md) 3 |
| **Parting in three directions, with a force between the two** | **Later.** One axis shows that it can happen. A force could bind a slow pair, and that is a result of its own | [TODO](TODO.md) 4 |
| **That light falls in step** | **Not for one into two.** It decides if growth can run away | [TODO](TODO.md) 5 |
| **The mass, the price of a hop and the price of light** | **Not here.** The chain holds for each mass above zero and below `π`. The values belong to the [constants](../E8Constants/README.md). That light needs the speed of matter is by number, and why is open | [TODO](TODO.md) 6 |
| **Where the first light comes from** | **No.** A step with a kept bill can not make it, so it is a part of the start and not a gap in the proof | A start condition |
| **That it is the matter of the constants** | **Yes**, to join the two libraries. That matter has all 24 roots of spacetime. For waves that are even along the fourth direction it looks the same but for its rates. With the twelve alone the Wilson point is `3/√2` and not `1 + √2` ([`twelve_point`](OwnCount.lean#L120)) | [TODO](TODO.md) 1 |

## Two halves

| Half | Question | State |
| --- | --- | --- |
| **Records** | How does one become more? | The chain above |
| **Distances** | How do things get far apart? | Things part in proportion to time, and a load slows this. **This does not fit the measured sky** ([Against the data](OVERVIEW.md#against-the-data)) |

The number of records says nothing on the distances, and the other way round.

## Read on

| File | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | All results by question, with their status |
| [TODO](TODO.md) | Open work, in order |
| [`one_pulse.py`](../../tools/one_pulse.py) | A forced hop against one pulse |
| [`silent_hops.py`](../../tools/silent_hops.py), [`silent_light.py`](../../tools/silent_light.py) | Matter and light on the twelve hops, and light to a pair |
| [`readme_links.py`](../../tools/readme_links.py) | Puts the links of this page back on the right lines after an edit |

This library uses no particle content and no measured value. What fills the universe (dark and ordinary
matter, the baryon excess) is in [PMCosmology](../PMCosmology/README.md).
