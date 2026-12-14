# PersistenceMechanics — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

The [rate API](OVERVIEW.md) leaves the physical hazard coefficient and channel
factors to the applications. Use the open model inputs in the owning libraries.

The nested rules likewise leave work, physical metadata implementation and interface
budgets to their applications. Applications must identify disjoint or funded shared work: interface
overhead is additional to part demand, not a second booking of total occupation. A part's intake
budget can cover several lines; the number of parts alone does not bound total intake.
Applications also owe the nonnegative-resource reading of interface capacity; the generic real
field does not enforce it or distinguish signed subsidies from reserved resources. Symmetric sharing also needs the application's row/readout identification (`CapacityPartitioning.symmetric_share`). See the open inputs in the owning libraries.

For queue and hierarchy applications, physical deadlines, work, branching and level
resource floors remain the owning library's obligations (`Service`, `Hierarchy`).

Applications of `OperationalClock.minimum_response` must supply the constant-fluid arrival
law, next-tick deadline, service capacity and complete cost partition. Derive a maintenance
duty before selecting a positive rate in the absence of arrivals; identify phase with cost
through an actual coupled execution.

For `OperationalBilling`, applications must construct the physical time-tagged operation
inventory, prove it complete (including reference, registration, interface and whole work),
prove a bijection to the actual physical primitive inventory and matching slots/charges,
identify its unique owners, and calibrate each actual or expected primitive charge. They must
also derive the common clock and an unwrapped, phase-coupled work-debt recurrence with bounded
cycle boundaries. Unit norm, principal-phase boundedness and a duration floor do not discharge
this coupling. Capacity does not require a bounded accumulating reserve; a bounded Governor
observable is not automatically the work-debt variable. Expected trial prices must not be applied again to already probability-weighted
successful-event counts. ParticleAction owns these missing admissions in `NodeAction` and its K1/K2/K3 items.
A scalar operational action per tick does not identify a physical generator, eigenphase, line
count or temporal transport order.

For surplus selection, applications must identify the selected physical price and the
fixed necessary work across alternatives. To use `ReserveSelection`, derive a cheaper
persisting supply alternative at every strict surplus (and selection of intake), or derive
an actual finite upper bound on the exact conserved reserve. Discrete line supplies can
select above the demand floor. If the store discards/rejects surplus, account for that term;
the no-spill theorem does not apply. Identify the bounded reserve with the unwrapped work
debt on the common clock before invoking the operational-action bridge. Governor feedback,
finite metadata and a budget inequality do not make this identification. Physical closure
of these premises remains open for ParticleAction and hadrons; see `tools/hadron_action_report.md`.

## Applications (owned downstream)

- Applications must supply a physical coarse readout and prove lumpability from the local
  rules for CompositeExecution.ofCoarse, then realize its physical read model on that trace.
  Migrate legacy independent whole fields only after supplying their WholeLinked map.
  Individual rest/moving examples do not discharge the collective readout or its pillars.
- ParticleAction and hadrons must discharge the actual inventory, calibrated price, phase coupling and
  surplus-selection/store premises above, in their owning NodeAction and whole-execution tasks.
- Transition applications must derive each admitted cohort's probability and coupled handoff
  dynamics before supplying `DecayChannel` inputs; see Decay's TODO.
- The coefficient applications in ParticleConstants must derive their physical work lists and shared currency
  for `MinimumMargin` / `LedgerSigns`; see `CoefficientPremises.workList` and ParticleConstants TODO.


Applications of `CompositeExecution.WithStationaryParts` must derive physical ownership and
clock/currency identification of the attached stationary accounts. Shared host resources need
a joint allocation rather than added duplicate intake. A stationary reference used in the
host's encoding needs a physical metadata/reference map; the attachment preserves existing
host labels and does not automatically permit borrowing stationary slack for host overload.


## Local induced-whole applications

- Identify the admitted invariant joint carrier and observed coarse image; derive fibre
  preservation from local rules without allowing any part to consult the coarse coordinate.
  For reachable states beyond the full-product LocalSchedule test, determine the smallest adequate closed refinement and its physical capacity/
  tolerance. Future observation codes are a characterization, not free physical storage.
- Supply actual primitive occurrence before/after states, local owners, prices and common
  clock. Read whole demand from only the local work moving the coarse coordinate, with no
  separate whole bill. Derive any coarse-only cost prediction via fibre constancy; scalar
  part totals and endpoint displacement do not determine it.
- Identify the retained reserve/intake, robust coarse viable neighbourhood, record drift/
  tolerance, Protocol and feedback observable before claiming whole pillar transfer.
  Prove coarse clock inheritance; do not invent a positive-drift model for a stationary grain.
- Identify stationary realizations with the physical reference, maintenance inventory and
  calibrated clock. StationaryRealization.frozen provides a local payload/clock substrate,
  not a derivation of physical repair operations or an encoding contract.
