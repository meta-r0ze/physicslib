# E8Substrate — open work

- R1 requires **Bounded elementary moves**, **Move connectivity** and **Translation composition** on the intended pre-lattice carrier if deriving finite generation independently of Paper I L. The stronger bit-addressed question is separate.
- Derive the **Vacuum readings** beyond their PM-1 status, including the sector and clock realizations. Establish **Rank exposure**, and **Joint event exposure** for those candidates.
- Derive the action of oriented volume on retained records and the history composition law (SCOPE **Amplitude law**). The electromagnetic test is owned by E8Action and E8Constants.
- **Zero-bit rule, tested (2026-12-21).** Closure fixes the rank (PM-1) and, on a fixed chart, the
  clock class (SCOPE, Clock reconstruction from the order). The two remaining free choices fail
  all three possible escapes:
  1. **11-idle-slot pattern.** Not a dynamical state in the library: `Refresh` has no update law
     and its active set is a static schedule parameter. No substrate symmetry is proved to relate
     all patterns; `Clock.gap_patterns_freedom` and `SubstrateSchedule.refresh_pattern_freedom`
     prove two admissible 32-of-43 no-adjacent-idle patterns are not related even by cyclic
     translation or reflection. `Clock.gap_bit_available` already gives two observationally
     distinct patterns; no PM-1 rule selects one. `MaximinRefresh.idle_unique` only fixes a
     rotation class after adding a latency objective, not from PM-1.
  2. **Omitted class in each D4 sector (nine `Choice` values).** Not a dynamical state: `Choice`
     is a static parameter of `serviceClass`/`VectorChart`/`Period` with no transition law. The
     available diagonal class relabeling and sector swap preserve whether the two sectors omit
     equal or unequal classes: `choiceAction_equal_iff` gives two orbits and
     `choice_not_transitive` proves the nine are not one orbit (`choice_equal_orbit`,
     `choice_unequal_orbit` show the two orbits are exactly equal/unequal). No theorem selects one
     of the nine; a vector-reference chart `VectorChart.exists_chart` excludes class 0 and leaves
     four (`vector_choice_count`), still not a selection.
  Consequence: the zero-bit rule does **not** cover these two choices in the current library.
  PM-1 still fixes `Δ = 43` given reconstruction/no-adjacent-idle, but not the complete idle
  pattern or omitted-class chart. This weakens any claim that Closure alone derives a unique
  complete schedule; either treat the choices as dynamical state (no update law is supplied) or
  supply a symmetry/selector premise. See `tools/inhabitability_audit.md` §2.
