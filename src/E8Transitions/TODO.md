# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Which nodes meet, and whether those that can join do.** Two steps can join if they overlap by `-1` (`Meeting.fuse_iff`). Derive from the E8
   machine when two nodes meet, and which of the allowed outcomes happens. No update that joins or splits messages is known
   (`SplitRecord.only_moves`).
2. **The steps at the start.** Growth needs nodes that are out of step (`Relative.apart`). Derive which steps they take. No symmetry of the clock
   prefers one of the six ticks in spacetime.
3. **What brings two nodes to one place.** If nodes change their steps only where they are together, they spread for good (`Spread.ticks_spread`). A range of one relative step is enough to hold two nodes (`Space.swing_returns`). Derive from the E8 machine
   whether a meeting needs one place, and which operation makes two nodes come to one.
4. **The value of `Λ`.** Nothing here gives a constant rate, and a finite collection cannot (`Space.no_faster`). It needs more nodes or a measure of
   space that changes. `Growth.expansion_law` leaves `Λ` as one constant, like a starting value. Data may not
   choose it.
5. **Which account is the substrate's.** `Relative` and `Growth` are two systems (`TwoAccounts`). They part at "volume counts events". Derive from
   E8 either that premise, or that distance is there without events. If volume counts events, find what makes new ones: fixed nodes make none
   to spare (`one_event`), and a kept sum allows no more nodes than its ticks (`Birth.clocks_le`). No execution on E8 supplies the trace-free equation or a smooth `a`.
6. **Light on a loaded refresh.** Find the update of the transverse field and its speed with one service in use
   (`LightShare.block_speed`).
7. **The smallest state.** Find whether the clock stops there (`Smallest.stopped_turn`).
8. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise after
   `E8Action.FreeFall`.
9. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. Derive their size.
10. **The flux of a signal.** `Redshift.echo_law` gives the distance by echo. Brightness also needs the area of a front and the count of carriers in it.
    Derive both from the update that moves the wave. That update of the links is open in `E8Action`. Two things are ready for every
    rule of its kind: the charge through a closed surface (`LinkRate.closed_surface`) and the kept pairing that counts a wave (`pair_surface`).
11. **A record with a place.** `Redshift` reads a clock at the place of a record. A kept mode has no place, and a packet is not kept
    (`ParticleSubstrate.RecordMotion.wave_everywhere`, `kept_is_one_wave`). Find a kept state of two or more nodes in which their difference is
    definite, or show how long a packet lasts.
12. **The write.** No known update copies a value (`Birth.native_cannot_copy`). The least one that does has a cell that reads two. The meeting of `SplitRecord` is of this kind and is a premise. Derive it from the root event, and say who pays its one minimum.
13. **A second node that keeps itself.** `Birth` counts messages and clocks. It does not build two admitted executions from one. Show how a node with a stored tick (`free_birth`) gives each part its own reference, or prove that it cannot.
