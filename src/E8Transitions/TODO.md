# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **The copying rule.** A third message records a split if it gives off a copy of the end it overlaps. This keeps the sum of the steps and
   costs one minimum (`SplitRecord.record_price`). Derive from the E8 machine that such a meeting copies.
2. **How often a neighbour is out of step.** A shared tick costs nothing (`TickCount.in_step`). A second node is paid for with a tick
   (`TickCount.two_ticks`), and it is recorded only by a neighbour that is one minimum out of step (`TickRecord.who_records`). Find what
   puts empty space out of step. The refresh pattern has no update law yet (E8Substrate TODO), and it is the first place to look.
3. **Distance from addresses in use.** The new address is halfway along the message (`Splitting.midpoint`). Show how the distance
   in three directions follows from the nodes in use, and when it grows in proportion to distance.
4. **The states of an empty site.** The reference and the clock give none (`EmptyStates`). Two parts are left: the refresh pattern
   (E8Substrate TODO) and the idle carriers (E8Action TODO). A constant push needs one of them
   (`PersistenceMechanics.Room.one_more_site`).
5. **The value of `Λ`.** `Growth.expansion_law` leaves it as one constant, like a starting value. A rate needs items 1 and 2 and the
   barrier (`NewSite.share_gives_rate`). Data may not choose any of these.
6. **Light on a loaded refresh.** Find the update of the transverse field and its speed with one service in use
   (`LightShare.block_speed`).
7. **The smallest state.** Find whether the clock stops there (`Smallest.stopped_turn`).
8. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise after
   `E8Action.FreeFall`.
9. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. Derive their size.
