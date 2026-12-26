# E8Transitions — open work

What was tried and what came out is in the [OVERVIEW](OVERVIEW.md). Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

**The question is: in which ways can E8 grow?** Not: which way fits the sky. Data comes in once, at the end, and may not choose between readings.

## All the ways

E8 is fixed. A world either comes back or spreads past every bound, and nothing grows without end unless the spread does (`WaysToGrow.back_or_spread`, `only_spread`). So this table is complete, on the premise that an address has finitely many contents.

| What | Can it grow? | Top | Status |
| --- | --- | --- | --- |
| **The spread in space**, 3 directions | Yes | One hop for each tick, so in proportion to time | Closed (`Ceiling.births_no_faster`) |
| **The hidden spread**, 3 directions | Yes | In proportion to time | Closed for each record that keeps its generation at each tick (`WaysToGrow.label_ticks`, `one_hidden`). Single nodes can do it |
| Totals: nodes, volume, cost, history | Yes, only with the spread | A power of the time | The top is closed (`WaysToGrow.totals`). New matter comes in pairs, by the hop on a link (`PairBirth`), and is paid with phase, so its number has a top (`KeptStep.few_records`) |
| What is read at one address: load, length of a cell, rest phase | For a time | A fixed ratio (`WaysToGrow.reading_top`) | Closed for the length of a cell (`Fill.stretch_has_top`) and for the common rest phase (`RestScale.never_smaller`, `no_drift`) |
| How fast the spread goes | It can change | One hop for each tick | A load slows it, by `1/2` at most (`OneLaw.slowing_between`). Events leave it, or speed it up once (`KeptStep.same_kinds`, `only_once`). The amount is a part of the start (`LoadCurve.any_load`) |

**Forced or allowed?** Allowed. A small world that comes back obeys PM (`ClosedStart.small_world`).

**So the answer, for records:** E8 grows in one way without end. Things part in space in proportion to time, and a load slows this. The rate times the age is between `2/3` and `1` and the slowing between `0` and `1/2`, for each load (`OneLaw.age_between`, `slowing_between`). The two lie on one curve with no free number (`LoadCurve.one_curve`). This is the prediction.

## What the answer rests on

These premises carry the rows, and each is in SCOPE:

1. **The rule of an event is the same at each place.** At each tick too, or it reads the clock and its records are light (`KeptStep.kept_slot`, `kept_light`). Left is one case: an event of heavy records that reads the place in the refresh could trade `2π` events of phase with the clock. The laws of light and matter do not read it.
2. **The state is the one of least phase** (`PairBirth.least_filling`), by selection.
3. **The count of the vacuum is the same at all times.** It fixes the size of an event (`RestScale.event_fixed`).
4. **The chance to meet again is at most one over the volume** (`PairBirth.undone_tail`).
5. **The field law holds at each site, with one `Λ` for all, and a site has a finite capacity.** Then nothing pushes (`Horizon.no_even_push`), and the slowing is not below zero. A field that changes with time does not change this (`MovingPull.load_now`, for small ripples). A push of the rate `h` would need a site where the law fails within `1/h` of each place (`Horizon.push_radius`). This is the premise that the supernovae test.

## Against the data

**The growth does not fit.** There are two kinds of test.

*Numbers that others fitted, with models that have dark energy* (`e8p --growth`). The slowing of the supernovae is below the range by `21` of its errors. A sky as flat as measured asks for the rate times the age `2/3` (`LoadCurve.flat_age`), and the measured value is near `0.95`.

*The measured distances themselves* (`tools/supernova_test.py`). A lower number is a better fit.

| | Supernovae, 1580 | Ruler of the galaxies, 13 | The same with no length, 6 |
| --- | --- | --- | --- |
| Standard model, one free number | `1386` | `11` | `6` |
| E8, empty sky | `1435` | `585` | `135` |
| E8, even matter, best amount | `1435`, with no matter | `232`, with `0.20` | `135`, with no matter |
| E8, best of every sky in which matter only pulls | `1429` | not done | not done |

* **For the supernovae the misfit is `43` to `48`, which is between `6` and `7` errors and not `21`.** Matter does not help, in any arrangement (`LoadedLight.bends_down`). A drift of the brightness of the sources with age, by about a tenth of a magnitude, would remove it. If there is such a drift is disputed.
* **The ruler is the harder test, and it does not depend on what the ruler is.** The last column compares the ruler along and across at one shift. Its length drops out (`Ruler.length_drops_out`), also if it is not one length for all time. No brightness is used. E8 allows no less than `(K² − 1)/2` (`empty_ratio`, `matter_raises`). All six measured values are below this, by `1` to `8` errors.

**So one of the premises above is wrong, or light in the sky does not follow the metric of own clocks.** More work on the start, on the matter or on the ruler does not help. This is where the growth stands.

## Open

1. **Light on the links with a load.** `LoadedLight` takes the metric of own clocks for light. Derive it from the links: the speed of light on a loaded refresh (`LightShare.block_speed`). The dimming `K²` also uses a source with no preferred direction at rest (`Brightness.spread_out`).

## Not needed for the growth

* **Which single nodes meet, and at what reach** (`Meeting.fuse_iff`, `Trade.pair_holds`). For records the kept sum follows (`KeptStep`). The two clocks of the electron (`ParticleSubstrate.RecordMotion.one_tick`, `record_tick`) belong to ParticleSubstrate.
* **A factor `a` that is given** (account B). The sky is not of this kind (`Fill.stretch_has_top`). What sets the size of the first differences, and whether the clock stops at the smallest state (`Smallest.stopped_turn`), is open there. That the rule at a site is linear in second differences is in the [E8Action TODO](../E8Action/TODO.md), under gravity.

## A start condition, not a task

A world that grows starts with a relative step in space. PM permits it and does not force it (`Still.lasting_iff`, `ClosedStart.small_world`). No more geometry of E8 is expected to give it.

## Leads that are not used

A flat curve around a source asks for an answer that goes as the square root of the flow (`RareEvents.flat_needs`). The chance part of `N` events has that size, but no direction. Nothing on E8 is known to give such an answer.

A length that counts addresses is not held to the line of a distance. By a numerical count the ticks open six directions at one tick count, so such a length would go as `t²`, with the slowing `−1/2` and the rate times age `2` (`Ceiling.power_slowing`). Nothing says that an observer reads it.
