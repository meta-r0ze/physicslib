# E8Transitions — open work

What was tried and what came out is in the [OVERVIEW](OVERVIEW.md). Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

**The question is: what makes a persisting node of E8 form, divide, bind or decay?** The growth of the whole is a consequence, and its open work is below. Data comes in once, at the end, and may not choose between readings.

## Transitions of nodes

What is known is in [What a transition is](OVERVIEW.md#what-a-transition-is). In the order in which they depend on each other:

**The chain from nothing to two records** (`WholeTurnSlip`): light, then an entangled pair, then the two part.

| Step | State |
| --- | --- |
| Clock to light, by a whole-turn slip | It depends on the step (item 0). **With a hop forced at each tick it happens much. In ordered parts with small turns it is rare. In one pulse it never happens** |
| Light to a pair | Yes, by number, in second order in `q`, with nothing driven by hand, also for the pulse of E8 near `t = π/4` |
| Each lasts | Yes, in motion |
| They part | Yes, for good only with room without end |

0. **Take the step with the silent hops, and test it.** The clock does not ask for one root in each tick (`ClockStep`). Two steps are known that fit it. **By forward roots** each tick is a hop. The limit of one hop is strict, no bill is kept (`E8Action.OnePulse.forced_or_kept`), and by number a vacuum does not last. **By silent roots** all take one common step that stands still, and the twelve slice roots act as one pulse. The clock goes on by one, a bill is kept, and there is no whole-turn slip. To do, in this order:
   * **Which even term?** Light is on the twelve links, and two waves of it go over to a pair (`SilentLight`, `tools/silent_light.py`). What is open is the short end. With the link of `E8Action.LocalUnitary` (`w = 1`) all light lasts and fast charges slow down until they give off no light. With `w` near `0.7` all charges keep their speed and short light breaks up. Nothing that was tried holds both for light matter. Say what gives `w`, and if PM asks for both. A charge that slows down is still there, and so is the bill.
   * **The three waves of light that do not go to rest.** The six links of a place have them besides the two of light. Say what they go over to.
   * **One price or two?** A root that turns and moves in one act has one price for all twelve, since they are alike. This takes the place of `t` and `s`. Then `m` and the price of light are left. By number the price of light has to give the speed of matter. Say why it does.
   * **How does it go with the constants?** `ParticleSubstrate.WilsonRoots` has forward, backward and silent roots in one total, with the rates `1/12`, `1/12` and `√2/12` (`FixedWalk.fixedRates`). Such a total does not keep the clock reading. Say if this is the same matter read for many ticks, or another step.
   * **How sharp is the light cone?** The limit of one hop is not strict. Give the bound for what gets past it.
   * **Do the prices act with the hops?** The reflections have no order that is fair (`ClockStep.only_idle`). For the prices of the links this is not shown. In order and with small turns the slip is rare and not gone (`tools/one_pulse.py`, on a chain that is not E8).
   * **Many waves.** The numbers so far have one carrier and one or two waves of light, to second order.
   * **Does light on E8 fall in step by itself?** Then many links would push pairs the same way, with `n²` and not `n` (`PersistenceMechanics.Direction.in_step`). Start: many links with one common total, and see if the phase of one is drawn to that of the others. If yes, growth can run away in one region. If no, only room gives a way.
1. **Which step has E8 by itself?** Flows and exact waves of the walk come together (`e = o`, `E8Action.Circulation.square_iff`, `tools/six_ways.py`), and matter that is seen can not have them: near a charge the carrier or its opposite would fall into a flow. So the exact cone of the walk is not to be asked of the step with links. The pulse of the six reflections has no flows (`pulse_no_flow`). By number it has light matter with a round cone at long waves near `t = π/4`. Test this step: the price of light, what a kick takes, and if its slow odd waves still bind too much. Then ask what gives `t`.
   * If `e = o` belongs to something else than matter that is seen: the pair of opposite flows binds by `0.095 q` (`tools/two_loops.py`, by number), a third is held by little, and a clump has a floor (`pull_has_floor`). Two flows at rest give no light to first order (`no_exchange`), so a pair forms from waves, and one wave of light goes out.
2. **What a kick does after the first tick.** One kick takes nothing from a wave at rest (`Circulation.rest_keeps`), and a known share from a moving one (`leak`). The share does not go away for a register with fewer than six dimensions (`kept_needs_six`). Follow it for many ticks: how much of the matter that a pair is made of ends in flows?
3. **Use the test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. The rest record and the light record pass (`rest_held`, `light_held`). `ModeRecord.modeRecord` takes its Protocol pair as an argument that is not tied to its update, so each use owes this test. In these modules a record is an argument and is not built: `HadronAction.NucleonInterface`, `HadronTransitions` (`PionTransition`, `KaonTransition`, `NeutronTransition`), `HadronConstants.MesonLines`, `ParticleTransitions.MuonTransition`, `PMAtoms` (`NucleusInterface`, `AtomInterface`, `HydrogenInterface`). The test asks for a coupling and not for unequal drives, so a pair at rest can pass (`PairRecords.rest_same_drive`). Say which of the two PM asks for.
4. **Binding.** A saving needs a term in the update that acts on both, since entanglement alone gives none (`JointParts.bill_adds`). This is likely the same question as 1. `PersistenceMechanics.Execution.CompositeExecution` holds one state for each part, so an entangled whole has to be read as in `JointRest.view`.
5. **Decay.** The way back of a pair is there (`PairRecords.goes_down`). Say what the fresh room is on E8 in which a decay does not come back (`Region.fixed_no_decay`).

Closed: one carrier into two (`OneToTwo.one_never_two`, `matter_no_room`).

**A lead from cellular automata.** Reversible rules on changing networks do not make a node without help. Either new names are parts of the old name, or each node has a hidden store of blank nodes (Arrighi, Durbec, Emmanuel, arXiv 1805.10330). For E8 the lower waves are such a store (`PairRecords.goes_up`). It holds carriers and no phase.

## Consequence: all the ways to grow (distances, and not the number of nodes)

E8 is fixed. A world either comes back or spreads past every bound, and nothing grows without end unless the spread does (`WaysToGrow.back_or_spread`, `only_spread`). So this table is complete, on the premise that an address has finitely many contents. Without the premise there is a third form, a cost at one address without a top (`WaysToGrow.three_forms`).

**What of the results on the sky needs a top on the cost at an address** (`WaysToGrow.with_top`): that only the spread has no top (`WaysToGrow.back_or_spread`, `only_spread`), that a reading at one address has a top (`few_readings`, `reading_top`), and what is built on them: that a clock has a slowest rate, so that a push does not last for good (`Horizon.no_floor`). **What does not need it:** the top of a stretch (`Fill.stretch_has_top`, from the services of a refresh), the speed of the spread (`reach`, `Ceiling.births_no_faster`), no push (`Horizon.no_even_push`), the law of the growth and its curve (`OneLaw`, `LoadCurve`), the hidden directions, the phase that pays for records (`KeptStep.few_records`), and the comparison with the data.

| What | Can it grow? | Top | Status |
| --- | --- | --- | --- |
| **The spread in space**, 3 directions | Yes | One hop for each tick, so in proportion to time | Closed (`Ceiling.births_no_faster`) |
| **The hidden spread**, 3 directions | Yes | In proportion to time | Closed for each record that keeps its generation at each tick (`WaysToGrow.label_ticks`, `one_hidden`). Single nodes can do it |
| Totals: nodes, volume, cost, history | Yes, only with the spread | A power of the time | The top is closed (`WaysToGrow.totals`). New matter comes in pairs, by the hop on a link (`PairBirth`), and is paid with phase, so its number has a top (`KeptStep.few_records`) |
| What is read at one address: load, length of a cell, rest phase | For a time | A fixed ratio (`WaysToGrow.reading_top`) | Closed for the length of a cell (`Fill.stretch_has_top`) and for the common rest phase (`RestScale.never_smaller`, `no_drift`) |
| The cost at one address, if its contents have no top | Yes, in a model of a charge on links with no top (`E8Action.PortWorld`) | A top on that cost | Conditional. It is no stretch and no push, so it does not enter the growth below. The open part is in the [E8Action TODO](../E8Action/TODO.md) |
| How fast the spread goes | It can fall, or rise once | One hop for each tick | A load slows it, by `1/2` at most (`OneLaw.slowing_between`). Events leave it, or speed it up once (`KeptStep.same_kinds`, `only_once`). The amount is a part of the start (`LoadCurve.any_load`) |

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

**So one of the premises above is wrong, or light in the sky does not follow the metric of own clocks.** More work on the start, on the matter or on the ruler does not help. This is where the growth stands.

## Open

In the order in which they depend on each other. None of them needs the step of a charge with its field.

1. **Light on the links with a load.** `LoadedLight` takes the metric of own clocks for light. Derive it from the links: the speed of light on a loaded refresh (`LightShare.block_speed`), for free light. This is one of the two things that the misfit leaves.
2. **The premise of the field law.** `Horizon` and `MovingPull` use the law at each site with one `Λ`. The misfit says that this or 1 is wrong. Say which, from the capacity of a site and not from the sky.
3. **A finite top on the cost at an address.** It closes the list of the ways to grow (`WaysToGrow.with_top`). The cells of the native machine have finite alphabets, so there it holds. For links it waits for E8Action.
4. **An event of heavy records that reads its place in the refresh** (`KeptStep.kept_slot`). Exclude it, or say what it does to the kept steps.

What waits for the field of a charge: only the top for links in 3, and a derivation of the price of light. The price changes `q₀` only by the order `μ²` (`LinkShift.seen_range`), so it is not needed for the comparison with the sky.

## Not needed for the growth

* **Which single nodes meet, and at what reach** (`Meeting.fuse_iff`). For records the kept sum follows (`KeptStep`). The two clocks of the electron (`ParticleSubstrate.RecordMotion.one_tick`, `record_tick`) belong to ParticleSubstrate.
* **A factor `a` that is given** (account B). The sky is not of this kind (`Fill.stretch_has_top`). What sets the size of the first differences, and whether the clock stops at the smallest state (`Smallest.stopped_turn`), is open there. That the rule at a site is linear in second differences is in the [E8Action TODO](../E8Action/TODO.md), under gravity.

## A start condition, not a task

A world that grows starts with a relative step in space. PM permits it and does not force it (`Still.lasting_iff`, `ClosedStart.small_world`). No more geometry of E8 is expected to give it.

## A lead that is not used

A length that counts addresses is not held to the line of a distance. By a numerical count the ticks open six directions at one tick count, so such a length would go as `t²`, with the slowing `−1/2` and the rate times age `2` (`Ceiling.power_slowing`). Nothing says that an observer reads it.
