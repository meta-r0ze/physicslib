# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Where new events come from.** If lengths stretch by `a`, a cell keeps its count only if a tick is worth
   `1/a³` (`Growth.count_kept_iff`). In those ticks a steady record, the same new storage every tick, is
   exactly dark energy (`Growth.steady_record`). A kept history does need new storage every tick
   (`Capacity.retained_binary_history_cells`). To show: whether the PM update takes a new independent input
   each tick, or is a bijection that never does; and that new storage is new volume.
2. **The value of `Λ`.** It is a constant of integration in `Growth.expansion_law`. Under item 1 it is
   `c²/3`, where `c` is the volume added per tick. Derive `c`. A load adds more: `3H = √(3(ρ + Λ))`.
3. **Counted events in a strong field.** `Growth.traceFree_growing` uses the full trace-free equation.
   It is derived only for small ripples and one round load.
4. **Every site alike.** Derive one clock and flat slices from the filled lattice.
5. **How light thins.** Derive the extra factor `1/a` for a wave on a growing lattice.
6. **Differences between places.** How small differences grow, and what sets them at the start.
