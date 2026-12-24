# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **The meeting rule.** A third message records a split if a message acts on what it meets by the reflection in its own address step
   (`SplitRecord.odd_records`). Derive that rule from the E8 machine. In a meeting the third message changes its step and the ends
   do not (`SplitRecord.meet_eq`), so the sum of the steps is not kept. Find what takes up the difference.
2. **What pays after the free splits.** Free splitting ends at `E/2` nodes (`Split.nodes_le`). After that each new node costs at
   least one minimum (`Splitting.minimum_whole`). Find whether a refresh supplies it.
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
