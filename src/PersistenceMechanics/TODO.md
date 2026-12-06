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

## Six-pillar applications

- Admit a physical disturbance class and identify each state component and viable boundary before applying `PillarNecessity.six_necessary`. Extend necessity beyond this model class if needed; trajectory survival alone does not supply robust Margin, and one non-Zeno history does not force a uniform Toll floor.

## Six-pillar necessity: execution bridges still open

Instantiate `PersistenceMechanics.PillarNecessity.Model E P` from the system's own
execution and prove its scoped `Persists` before using `six_necessary`. Protocol is a
`ProtocolReading P`: scalar `Exchange` replicas or `UnitaryPillars.UnitaryProtocol`. The
audit found no complete instance in the modules below. These are missing
mechanisms to derive, not additional premises or changes to numerical values.

| System | Existing object | Open mechanism |
| --- | --- | --- |
| `DecayChannel` | `DecayChannel`, `rate_pos`: six scalar factors and a supplied exponential law. | Map: no drifting record, reference correction or admitted disturbance; Margin: no viable set. Capacity reserve, Protocol reading, duration-floor Toll and feedback Governor are also uninstantiated. |

## Unitary application inputs

- Identify invariant scalar two-component sectors and their nonzero coupling before applying `UnitaryPillars.coupled_eigenmode_coherent` to a matrix-valued inter-component link. Derive any state-selection or relaxation law separately.
- Identify the physical feedback observable with conserved amplitude norm, or derive its alternative recurrence, before applying `UnitaryPillars.feedback_governor`. Specify continuous observation or exclude tick aliasing when interpreting phase winding as observed decoherence.

## Correction-model applications

- Derive the application record, adversarial disturbance class, gain-to-paid-rate conversion and viable set before using `MinimumMargin.minimum_iff`. Determine whether its boundary is viable; prove the corresponding selection result if a strict or uniformly positive margin is required.

- Identify each application's baseline, shared finite structure and coordination/removal events before assigning physical pillar roles with `LedgerSigns`. Derive the actual cell-complex interpretation before reading alternating graded counts as a particle Euler contribution.
