# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **The clock factor of a filled region.** `Turn` carries the clock factor `√(1 − K/ν)` of one static round load to a
   region where every site is loaded. Derive it there. Then derive the knitting rule (`Turn.knit`) from local
   insertions: why each tick adds `k` more sites than the last, and what fixes `k` (`k` is `(3/2) ρ_c` times the
   smallest number of sites).
2. **The size of `Λ`.** Records do not set it. One handoff only adds the question of which tick it fell on, so `t`
   ticks need about `log t` sites (`Region.logarithmic_loss`). A steady rate needs new independent records in
   proportion to volume, and a closed update makes none. The turn does not set it either: `Turn.turn` holds for
   every `Λ > 0`, and a whole linear rule gives none or a very large one (`Turn.whole_rate`). What is left is a
   rule that rounds, `n_next = g(n_now) − n_last`. It is reversible for every `g`. Not yet in Lean: the `log t` count for `HandoffUpdate`.
3. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
4. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.
