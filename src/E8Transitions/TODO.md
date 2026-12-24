# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **The copying rule.** A third message records a split if it gives off a copy of the end it overlaps. This keeps the sum of the steps and
   costs one minimum (`SplitRecord.record_price`). Derive from the E8 machine that such a meeting copies.
2. **When a node takes two ticks side by side.** A shared tick is no distinction, so nothing pays for it (`TickCount.in_step`). A second node is
   paid for with a tick (`TickCount.two_ticks`, `forward_parts`). Find what makes a node take two ticks as one message, which is the
   opportunity in item 5, and how often. One tick by itself gives no second node (`one_tick_whole`).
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
