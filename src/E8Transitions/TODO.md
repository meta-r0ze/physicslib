# E8Transitions — open work

What was tried and what came out is in the [OVERVIEW](OVERVIEW.md). Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

**The question is: in which ways can E8 grow?** Not: which way fits the sky. Data comes in once, at the end, and may not choose between readings.

## All the ways

E8 is fixed. A world either comes back or spreads past every bound, and nothing grows without end unless the spread does (`WaysToGrow.back_or_spread`, `only_spread`). So this table is complete, on the premise that an address has finitely many contents.

| What | Can it grow? | Top | Status |
| --- | --- | --- | --- |
| **The spread in space**, 3 directions | Yes | One hop for each tick, so in proportion to time | Closed (`Ceiling.births_no_faster`) |
| **The hidden spread**, 3 directions | Yes | In proportion to time | That it exists is closed (`WaysToGrow.hidden_iff`, `hidden_reached`). **What it does is open: item 1** |
| Totals: nodes, volume, cost, history | Yes, only with the spread | A power of the time | The top is closed (`WaysToGrow.totals`). The event that makes a node is open: item 2 |
| What is read at one address: load, length of a cell, rest phase | For a time | A fixed ratio (`WaysToGrow.reading_top`) | The length of a cell is closed (`Fill.stretch_has_top`). The rest phase is open: item 3 |
| How fast the spread goes | It can change | One hop for each tick | A load slows it. Events of light records leave it (`Flow.same_rate`, `KeptStep.same_kinds`). Open: items 4 and 5 |

**Forced or allowed?** Allowed. A small world that comes back obeys PM (`ClosedStart.small_world`).

## Open rows, in this order

1. **What does the hidden spread do?** Two nodes can stay at one place and part in E8 without end (`Space.hidden_growth`). So one place can hold more and more addresses, up to the cube of the time, and a reading of a place has no top. What hops with the `24` roots of spacetime does not spread this way (`WaysToGrow.matter_stays`). Light, matter and the walk of the particles do so. So the question is about the other `16` ticks, that only single nodes take: does the machine ever make a record that uses one? If not, this row is closed for an observer. That a particle hops with the spacetime roots only is a premise there.
2. **An event on two addresses.** The root event copies inside one address (`Reproduction.root_writes`), and channels of one site can part (`E8Action.SiteSeparation`). Derive an event on two nodes and who pays its one minimum. A new node also needs a tick of its own and a relation to a reference. Growth of distance does not need this.
3. **Is the common rest phase fixed for good?** If all rest phases rise together while light and the lattice stay, an observer sees a stretch of flat space. At one address the rest phase has finitely many values, so there is a top, but its size is not known. An alike ground comes back (`Alike.pattern_returns`). Find whether one event for each refresh of `43` ticks is forced at all times or is only the unit.
4. **How much load is there, and does it move by the static field?** Both accounts are cases of `3H² = ρ + Λ + 3E/x²` (`OneLaw.one_law`). For each length that E8 offers `Λ = 0` for good (`Ceiling.lambda_zero`). A load of nodes that move apart pulls (`Neighbours.link_ends`, `even_is_fixed`), and a closed lattice only makes this weaker (`never_pushes`).
   Left are the size of the load, the number `E` at the start, and the speed `c` of the field, which enters only as `(speed / c)²` (`MovingPull.steady`). The load needs the matter count of [PMCosmology](../PMCosmology/TODO.md). Dark matter is a question about what E8 can hold and belongs there.
5. **Can something raise `K`?** Not in one law for all distances, for records of small rest phase: births, meetings and steps that are not ticks then leave the rate as it is (`Flow.same_rate`, `KeptStep.same_kinds`). A pull only slows (`OneLaw.slowing_between`). One lead is left: records whose rest phase is near one radian for each tick, and that turn into lighter ones everywhere (`KeptStep.parts_push`). Find whether such a record exists, and how records of many lines add their weights. Find also whether an event can change a total by a whole turn (`KeptStep.kept_turn`).

## Then: what an observer sees

6. **Light with a load.** With no load the shift and the brightness follow from the links and from matter (`LinkShift`). The dimming `K²` still uses a source with no preferred direction at rest (`Brightness.spread_out`).
   Find the speed of light on a loaded refresh (`LightShare.block_speed`), and `Brightness.curve` with a load. At the electron the clock of the root walk and that of the moving record differ (`ParticleSubstrate.RecordMotion.one_tick`, `record_tick`).
7. **The comparison.** The rows `hubble_age` and `deceleration_q0` of `e8p` have no load. Add the load of item 4 and what comes out of items 1 and 3.

## Nodes

8. **Does a meeting need one place?** With meetings at one place nodes spread for good (`Spread.ticks_spread`). With a reach of less than one hop two nodes can hold each other (`Trade.pair_holds`). Derive the reach from the machine, and which nodes meet and which of the allowed outcomes happens (`Meeting.fuse_iff`). The kept sum and the reflection in the own root are premises.

## A factor `a` that is given (account B)

9. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise after `E8Action.FreeFall`.
10. **The size of the first differences, and the smallest state.** An exact update cannot make a difference (`Alike.alike_stays`). Find what sets its size, and whether the clock stops at the smallest state (`Smallest.stopped_turn`).

## A start condition, not a task

A world that grows starts with a relative step in space. PM permits it and does not force it (`Still.lasting_iff`, `ClosedStart.small_world`). No more geometry of E8 is expected to give it.

## Leads that are not used

A flat curve around a source asks for an answer that goes as the square root of the flow (`RareEvents.flat_needs`). The chance part of `N` events has that size, but no direction. Nothing on E8 is known to give such an answer.

A length that counts addresses is not held to the line of a distance. By a numerical count the ticks open six directions at one tick count, so such a length would go as `t²`, with the slowing `−1/2` and the rate times age `2` (`Ceiling.power_slowing`). Nothing says that an observer reads it.
