# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Does the vacuum repeat or grow?** `Record.repeat_or_grow` leaves these two. It grows if the vacuum can tell
   its age (`age_grows`), or if it is full and repairs itself forever (`sites_used`, `no_free_site`). Show that
   Causality requires an age, or that the filled vacuum meets a disturbance that never repeats.
2. **The size of `Λ`.** A price per cell cannot set it (`Growth.vacuum_price_drops`). What is left is the new
   volume per event, `Λ = c²/3` (`Record.steady_rate_iff`). One new site per event is growth at the tick rate,
   so nearly every event must return and leave nothing (`TickRegistration.return_free`). Derive the share
   that does not return. A lead: if `Λ` is an average over `N` independent events, its size is `1/√N`. That
   needs independent events, and it lets `Λ` drift, which `Growth.expansion_law` does not allow.
3. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
4. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.
