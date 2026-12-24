# E8Transitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

1. **Light on the loaded refresh.** Identify the transverse field's clocked update and compute its
   long-wave speed with one occupied service. Check the mean-step obstruction (`LightShare.block_speed`)
   before using the free-share law.
2. **Site-write trials.** Derive the local opportunity and its clock, prior weights, surviving
   outcome and net volume yield including undo. Establish the continuous rate law before
   inferring Λ from a write cost. Price the owned registrations of that execution once identified.
3. **Minimum state.** Connect discrete cost to size and determine whether a clock remains regular through a minimum.
4. **Vacuum rate.** Bound the recoverable alternatives of `HandoffUpdate` on the actual lattice and derive net creation
   after export and reuse. Relate that rate to the smooth clock and Λ.
5. **The rule at a site is linear in second differences.** This is what remains of the strong-field premise
   after `E8Action.FreeFall`.
6. **What sets the first differences.** `Alike.alike_stays` shows an exact update cannot make them. They are
   in the start, or in which outcome is registered. Derive their size.

- **Protocol formalization.** Formalize the cube extension and triangle transport argument in
  `Protocol` to discharge the frame hypotheses directly from induced unlabelled links.
- **Toll of a fill / working vacuum cell.** Open after `GapToll` and `GapVacuum`:
  (1) identify which parts of the concrete working cell (`VacuumCell`, `VacuumCellService`, `BalancedAvailability`) are already present at an empty site, which are made locally, and which (if any) must be handed over by a neighbour; in particular relate the cell's `lines` to vacant-site capacity and settle whether the sixteen channel labels/lines exist before a fill.
  (2) A fill bundles the whole local reference content and one trace in one atomic event (`GapToll.fill_event_count_one`); splitting it into independent part-handoffs is not derived and would be a new update.
  (3) Identify any local fill/handoff with a two-stream node of `HandoffAdmittance`; otherwise its through weight is open (`through_eq_conductance` needs the `leftOutflow w` current relation and node admittance, `handoff_from_conductance` gives `w = α` only under that premise).
  (4) No handoff deadline within one refresh is proved: `Gap.fill` is one tick, while `Protocol.one_on_ray`/`Zipper.zip_run` can take `n` ticks; a one-refresh completion rule is an extra premise.
  Then derive the share `c` of sites that open and fill a gap per tick. Data may not choose it.
- **What the trace is.** It must thin faster than matter for growth to last (`Gap.matter_trace_stops`). Find whether it is the
  light of `E8Action.MaxwellLattice`, and what it does to the load. Then see whether a decay leaves a gap.
