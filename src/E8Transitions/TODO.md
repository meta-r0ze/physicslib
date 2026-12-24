# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **How a site is added.** `Fill` shows when: a stretched site runs out of free channels at a doubling. Find the
   local E8 step that turns ticks into sites (`Fill.events_are_volume`) and is a bijection. Does it happen all at
   once at `b = 2`, or one channel at a time?
2. **The update at the smallest state.** The smooth law cannot reach it on any clock (`Smallest.no_turn`). Read `Fill`
   backwards: what happens when sites are taken out and matter also uses channels.
3. **The size of `Λ`.** Records do not set it. One handoff only adds the question of which tick it fell on, so `t`
   ticks need about `log t` sites (`Region.logarithmic_loss`). A steady rate needs new independent records in
   proportion to volume, and a closed update makes none. A whole linear rule gives
   none or a very large one (`Knit.whole_rate`). What is left is a
   rule that rounds, `n_next = g(n_now) − n_last`. It is reversible for every `g`. Not yet in Lean: the `log t` count for `HandoffUpdate`.
4. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
5. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.
