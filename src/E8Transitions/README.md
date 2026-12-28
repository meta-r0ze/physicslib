# E8Transitions — how one thing becomes more on E8

E8Transitions is the Transitions slot of the E8 level (E8Substrate → E8Action → E8Constants →
E8Transitions → E8Transfer).

**The question:** what makes a persisting node of E8 form, divide, bind or decay?

The silent matter step keeps its bill and advances the clock. Two incident waves of rate m each have a nonzero second-order amplitude to promote a carrier across the rest gap 2m. The occupied lower branch, the coupling to light and the choice of this step remain readings. A finite closed step allows returns.

E8 is the set of addresses, and it does not grow. What changes is what is at the addresses.

## The chain

```mermaid
flowchart LR
  A[Clock ticks] --> B[Silent roots move]
  B --> C[A step with a kept bill]
  C --> D[Light on the links]
  D --> E[Two lights make a pair]
  E --> F[Two held records]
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
| 1 | Each tick moves the clock by one, and no history comes back to its start | Proved | `TickCount.forward_one`, `ticks`, `never_home` |
| 2 | Nodes that take the same tick have no distinction in it. So a tick that all take costs nothing | Proved | `TickCount.in_step` |
| 3 | Twelve roots move in space and do not move the clock. So a hop does not have to be a tick | Proved | `ClockStep.silent_moves` |
| 4 | Their reflections have no fair order, but for the one that does nothing. So they act at once | On a reading: nothing from outside chooses an order | `ClockStep.only_idle` |
| 5 | A hop turns and moves in one act, and the act undoes itself. This fixes the even term of matter | On a reading: a root that moves is still a reflection | `RootHop.even_forced` |
| 6 | **So E8 has this step:** one common tick, and the twelve hops as one pulse. The clock goes on by one, nothing is lost, and the bill is kept | Proved | `RootHop.matter_step` |

### From a step to something

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 7 | The clock pays for nothing. An event that gains or loses a whole turn of the bill has the amplitude zero | Proved | `E8Action.OnePulse.no_whole_turn`, `E8Action.PulseBalance.full_turn_zero` |
| 8 | A vacuum is the state with all lower waves taken. It has the least phase | On a reading: selection takes the least | `PairBirth.least_filling`, `only_filling` |
| 9 | Light lives on the links of the twelve hops. Of six numbers at a place three cost nothing. This gives two waves of light, equally fast in all directions | The count is proved. The rest is by number | `SilentLight.flat_iff`, `tools/silent_light.py` |
| 10 | A pair costs two masses at least | Proved | `RootHop.pair_least` |
| 11 | Two head-on transverse waves of rate m each make a pair at rest | Proved to second order for the specified link fields, 0 < q < π. Held endpoints for 0 < m < π | `SilentPair.formula`, `conversion`, `held_channel` |

### From something to two, and to many

| | Claim | Status | Where |
| --- | --- | --- | --- |
| 12 | Each wave of matter is a held record: it turns at one rate, and the step couples its two walls | Proved, for waves with a mass and a rate below `π` for each tick | `RootHop.matter_held` |
| 13 | The empty place that a carrier leaves turns as a record too | Proved | `PairRecords.vacancy_wave` |
| 14 | Making and ending a pair are one event. The phase to the neighbours says which way it goes, and then room does | Proved, for any two parts that exchange | `PersistenceMechanics.Direction.even_weights`, `no_phase` |
| 15 | Meeting probability tends to zero | Fails for a continuous, initially positive reading of the finite closed step. The propagator returns arbitrarily close to identity | `SilentReturn.returns`, `silent_no_tail` |
| 16 | The number of records has a top. It is the phase that is there over the least mass | Proved | `KeptStep.few_records` |
| 17 | `n` neighbours in step drive `n²` times as much as one | Proved | `PersistenceMechanics.Direction.in_step` |
| 18 | A common bill forces neighbouring light phases to align | False in the free triangle model. Two links can remain opposite. Any finite-dimensional closed unitary also rules out permanent alignment from nonzero continuous mismatch | `SilentReturn.opposite_links`, `no_thinning` |

## What this does not show

* **Where the first light comes from.** It is part of the start. No step with a kept bill makes it.
* **That E8 takes the silent step.** The clock allows it, and a vacuum lasts in it. The step with forward hops keeps no bill once light goes over to a pair (`E8Action.OnePulse.forced_or_kept`).
* **A full interacting pulse.** Step 11 computes the resonant coefficient. Following depletion of the light and back-reaction of matter requires a joint generator.
* **The mass and the two prices**, of a hop and of light. They are put in.
* **That it is the matter of the constants.** `ParticleSubstrate.WilsonRoots` uses forward, backward and silent roots together, and this does not keep the clock.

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
| `tools/one_pulse.py` | A forced hop against one pulse |
| `tools/silent_hops.py`, `tools/silent_light.py` | Matter and light on the twelve hops, and light to a pair |

This library uses no particle content and no measured value. What fills the universe (dark and ordinary
matter, the baryon excess) is in [PMCosmology](../PMCosmology/README.md).
