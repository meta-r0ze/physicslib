# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Is light the equal mode?** `E8Action.LightShare` gives the light rule if it is. Check the actual refresh: does it
   mix all 16 channels, is the equal state the only one it keeps, and does a used channel hold the mode for a tick?
2. **Which insertion rule?** `Insert` gives one reversible step that adds sites, and `PersistenceMechanics.Turning` shows
   that every rule that loses nothing works. Find what PM or E8 says about the choice: a rule that acts at single places
   and not everywhere at once, a cost for a new site, and its rate. The turn is decided for a whole box; find a local
   form. See whether the direction bit is the input/output pair of `E8Substrate.Channels`.
3. **Minimum state.** Connect discrete cost to size and determine whether a clock remains regular through a minimum.
4. **Vacuum rate.** Bound the recoverable alternatives of `HandoffUpdate` on the actual lattice and derive net creation
   after export and reuse. Relate that rate to the smooth clock and Λ.
5. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
6. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.
