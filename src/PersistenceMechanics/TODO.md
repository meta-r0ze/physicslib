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

`OperationalClock.minimum_response` closes the generic constant-fluid,
next-tick deadline model. Applications still owe its arrival law, deadline,
service capacity and complete cost partition. It does not select a positive
maintenance rate when there are no arrivals, or identify phase with cost.

For `OperationalBilling`, applications must construct the physical time-tagged operation
inventory, prove it complete (including reference, registration, interface and whole work),
prove a bijection to the actual physical primitive inventory and matching slots/charges,
identify its unique owners, and calibrate each actual or expected primitive charge. They must
also derive the common clock and an unwrapped, phase-coupled work-debt recurrence with bounded
cycle boundaries. Unit norm, principal-phase boundedness and a duration floor do not discharge
this coupling. Capacity does not require a bounded accumulating reserve; a bounded Governor
observable is not automatically the work-debt variable. Expected trial prices must not be applied again to already probability-weighted
successful-event counts. KA owns these missing admissions in `NodeAction` and its K1/K2/K3 items.
A scalar operational action per tick does not identify a physical generator, eigenphase, line
count or temporal transport order.

## Applications (owned downstream)

PersistenceMechanics has no open mathematics of its own. Its results are applied, and their
premises owned, by the libraries that use them:

- `PillarNecessity`, `UnitaryPillars`: instances in PMAction `Execution/` (`RestExecution.model`:
  displacement within a radius, viable set the site cell; `RestProtocol.restRecord`,
  `MovingRecord.lightRecord`; FC `RowRecord.electron_record_six_pillars`). The two-component sectors
  are the walls (`RestProtocol`, `MovingRecord.movingProtocol`); the feedback observable is the
  conserved amplitude norm (`ModeRecord.nsq_phase`); tick aliasing is excluded within one line
  (`RayPersistence.one_tick_iff_of_band`, `ModeRecord.single_line_iff`). Open there: the composite
  whole's record (PMAction TODO).
- `StationaryNecessity`: PMAction `Execution.VacuumCell`, PMConstants `VacuumCellService`.
- `DecayChannel`: the handoff law of a transition (PMAction `CompositeTransition`, `HandoffUpdate`, Decay
  `MuonTransition`, `DecayLaw`); its event family is the final cohorts (`TickRegistration.channel_events`); each cohort's probability is the channel's input (Decay TODO).
- `MinimumMargin`, `LedgerSigns`: applied in PMFermionConstants (`SectorMargin`, `SectorLedger`,
  `CorrectionsIIMargin`, ...); their application premises are FC's (`CoefficientPremises.workList`).
