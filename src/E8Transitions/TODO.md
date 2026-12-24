# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **The update at the smallest state.** The smooth law fails before it (`Smallest.no_turn`). The other two ways
   out clash with alike slices and with Closure. A load leaves at least `N/ν` sites, all full (`Smallest.room`), and
   a full site has no clock. Find the lattice update near a full region, and how the growth rate goes to zero
   there. The smooth law must come back at low load.
2. **The size of `Λ`.** Records do not set it. One handoff only adds the question of which tick it fell on, so `t`
   ticks need about `log t` sites (`Region.logarithmic_loss`). A steady rate needs new independent records in
   proportion to volume, and a closed update makes none. What is left is a starting value: see whether item 1
   fixes `Λ` at the smallest state. Not yet in Lean: the `log t` count for `HandoffUpdate`.
3. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
4. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.
