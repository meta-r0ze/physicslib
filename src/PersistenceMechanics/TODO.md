# PersistenceMechanics — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

The [rate API](OVERVIEW.md) leaves the physical hazard coefficient and channel
factors to the applications. Use the open model inputs in the owning libraries.

The nested rules likewise leave work, physical metadata implementation and interface
budgets to their applications. See the open inputs in the owning libraries.

For queue and hierarchy applications, physical deadlines, work, branching and level
resource floors remain the owning library's obligations (`Service`, `Hierarchy`).

`OperationalClock.minimum_response` closes the generic constant-fluid,
next-tick deadline model. Applications still owe its arrival law, deadline,
service capacity and complete cost partition. It does not select a positive
maintenance rate when there are no arrivals, or identify phase with cost.
