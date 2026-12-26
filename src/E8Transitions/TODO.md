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

## What is left of the rows

No row is open. These premises carry them, and each is in SCOPE:

1. **The rule is the same at each place and tick** (`KeptStep.kept_turn`). The refresh has a pattern of `43` ticks. Then a total could change by a whole turn, for records whose phases add up to a full turn or more. For less it cannot (`KeptStep.kept_small`).
2. **The state is the one of least phase** (`PairBirth.least_filling`), by selection.
3. **The count of the vacuum is the same at all times.** It fixes the size of an event (`RestScale.event_fixed`).
4. **The chance to meet again is at most one over the volume** (`PairBirth.undone_tail`).

## Then: what an observer sees

5. **Light with a load.** With no load the shift and the brightness follow from the links and from matter (`LinkShift`). The dimming `K²` still uses a source with no preferred direction at rest (`Brightness.spread_out`).
   Find the speed of light on a loaded refresh (`LightShare.block_speed`), and `Brightness.curve` with a load. At the electron the clock of the root walk and that of the moving record differ (`ParticleSubstrate.RecordMotion.one_tick`, `record_tick`).
6. **The comparison.** `e8p --growth` prints the curve of `LoadCurve` beside the measured numbers. Of six measured values two are inside the range, and four are outside: the slowing of the supernovae by `21` of its errors. Prove that the curve falls, so that a value between two printed points is between their partners.

## Nodes

7. **Does a meeting need one place?** With meetings at one place nodes spread for good (`Spread.ticks_spread`). With a reach of less than one hop two nodes can hold each other (`Trade.pair_holds`). Derive the reach from the machine, and which nodes meet and which of the allowed outcomes happens (`Meeting.fuse_iff`). The kept sum and the reflection in the own root are premises.

## A factor `a` that is given (account B)

8. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise after `E8Action.FreeFall`.
9. **The size of the first differences, and the smallest state.** An exact update cannot make a difference (`Alike.alike_stays`). Find what sets its size, and whether the clock stops at the smallest state (`Smallest.stopped_turn`).

## A start condition, not a task

A world that grows starts with a relative step in space. PM permits it and does not force it (`Still.lasting_iff`, `ClosedStart.small_world`). No more geometry of E8 is expected to give it.

## Leads that are not used

A flat curve around a source asks for an answer that goes as the square root of the flow (`RareEvents.flat_needs`). The chance part of `N` events has that size, but no direction. Nothing on E8 is known to give such an answer.

A length that counts addresses is not held to the line of a distance. By a numerical count the ticks open six directions at one tick count, so such a length would go as `t²`, with the slowing `−1/2` and the rate times age `2` (`Ceiling.power_slowing`). Nothing says that an observer reads it.
