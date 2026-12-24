# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Which nodes meet, and whether those that can join do.** Two steps can join if they overlap by `-1` (`Meeting.fuse_iff`). Derive from the E8
   machine when two nodes meet, and which of the allowed outcomes happens. No update that joins or splits messages is known
   (`SplitRecord.only_moves`).
2. **The steps at the start.** Growth needs nodes that are out of step (`Relative.apart`). Derive which steps they take. No symmetry of the clock
   prefers one of the six ticks in spacetime.
3. **Distance in three directions.** `Relative.distance` is the norm in all of E8. Give the readout in space, and compare its rate, which falls
   as `1/n`, with `Growth.expansion_law`.
4. **The value of `Λ`.** Nothing here gives a constant rate. `Growth.expansion_law` leaves `Λ` as one constant, like a starting value. Data may not
   choose it.
5. **Light on a loaded refresh.** Find the update of the transverse field and its speed with one service in use
   (`LightShare.block_speed`).
6. **The smallest state.** Find whether the clock stops there (`Smallest.stopped_turn`).
7. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise after
   `E8Action.FreeFall`.
8. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. Derive their size.
