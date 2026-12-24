# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **How fast must space grow?** `Region.decay_adds_sites` forces growth without bound, but only as `log t`
   (`Region.ticks_bound`). Count what a region must keep. A full history needs new storage every tick
   (`Capacity.retained_binary_history_cells`), and a lasting decay hands one new slot per tick to its products
   (`E8Action.Execution.HandoffUpdate`). Show how much of this the products carry, and how much needs new sites.
   Also derive that something decays for good.
2. **The size of `Λ`.** Its sign is settled: `Λ ≥ 0` (`Region.lambda_nonneg`). A price per cell cannot set it
   (`Growth.vacuum_price_drops`). If the length factor is
   part of the vacuum state, an alike vacuum has `Λ = 0` (`Alike.return_stops`). Records left by matter thin
   out as matter does, so they give no constant. What is left is a vacuum that is not exactly alike: derive
   the new volume per event `c`, with `Λ = c²/3` (`Record.steady_rate_iff`). A lead: an average over `N`
   independent events has the size `1/√N`. It needs independent events, and it lets `Λ` drift, which
   `Growth.expansion_law` does not allow.
3. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
4. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.
