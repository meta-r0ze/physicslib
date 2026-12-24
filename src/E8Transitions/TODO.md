# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Governor of an addition.** Exact, alike empty space does not start one (`Hole.empty_opens_none`). A decay does not need
   one: it uses one empty state each tick, on sites that exist (`PersistenceMechanics.DecayRoom.one_slot_each_tick`). Find
   whether an outcome that is registered at one place starts one.
2. **Capacity in empty space.** Free things push for room only as a pressure (`PersistenceMechanics.Room.push_bounds`). A constant
   push needs empty sites with more than one state. The reference and the clock give none (`EmptyStates`). Two parts are left:
   - the **refresh pattern**: its update law, and whether each site has its own (E8Substrate TODO);
   - the **idle carriers**: whether a full update moves them (E8Action TODO).
3. **What undoes an addition.** Its record must thin faster than matter (`NewSite.matter_undoing_stops`). Find what the record is.
4. **The value of `Λ`.** `Growth.expansion_law` leaves it as one constant, like a starting value. A rate needs items 1 to 3 and
   the barrier (`NewSite.share_gives_rate`). Data may not choose any of these.
5. **Light on a loaded refresh.** Find the update of the transverse field and its speed with one service in use
   (`LightShare.block_speed`).
6. **The smallest state.** Find whether the clock stops there (`Smallest.stopped_turn`).
7. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise after
   `E8Action.FreeFall`.
8. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. Derive their size.
9. **Protocol from unlabelled links.** Formalize the cube argument in the header of `Protocol`, so that the frame
   hypotheses follow from the links alone.
