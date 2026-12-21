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

For surplus selection, applications must identify the selected physical price and the
fixed necessary work across alternatives. To use `ReserveSelection`, derive a cheaper
persisting supply alternative at every strict surplus (and selection of intake), or derive
an actual finite upper bound on the exact conserved reserve. Discrete line supplies can
select above the demand floor. If the store discards/rejects surplus, account for that term;
the no-spill theorem does not apply. Identify the bounded reserve with the unwrapped work
debt on the common clock before invoking the operational-action bridge. Governor feedback,
finite metadata and a budget inequality do not make this identification. Physical closure
of these premises remains open for ParticleAction and hadrons; see `tools/hadron_action_report.md`.

## Review items (2026-12-21)

- **Coupled composite execution.** `CompositeExecution.jointTick` advances each part by its own
  state; the binding is proved coherent but does not act on the parts. Add a shared link record
  `b_ij` with a local update `(x_i, b_ij, x_j) ↦ (x_i', b_ij', x_j')`, with the current `jointTick`
  as the case where the link touches neither endpoint. Check against PM-3 (nested rules) first.
  The hadron and nucleon binding prices wait on this.
- **Parent-supported persistence.** `CompositeExecution.Persists` requires every part to persist
  alone. A part may persist only because its parent supplies a service (the neutral records,
  confinement). Check PM-3 and state the weaker condition.
- **Representation theorem.** The pillar necessity theorems hold inside the model class with a
  reserve, radius, drift, protocol, timing floor and feedback (`PillarNecessity`). Prove which of
  these can be constructed from a locally interacting, operationally distinguishable persistent
  system's update, admissible disturbances and readout.
- **Inhabitability audit (repo-wide).** List structures used as theorem hypotheses with no
  constructed instance or existence proof; Lean proves anything from an empty hypothesis. First
  found and fixed 2026-12-21: E8Action `CoulombKernel.Kernel` old delta-source form was empty
  (`isEmpty_delta_kernel`); replaced by the neutral-source kernel with `singleton_kernel` and
  the connected/harmonic existence criterion. Continue auditing other structures; results and
  instances are in `tools/inhabitability_audit.md`.

## Applications (owned downstream)

- Applications must supply a physical coarse readout and prove lumpability from the local
  rules for CompositeExecution.ofCoarse, then realize its physical read model on that trace.
  Migrate legacy independent whole fields only after supplying their WholeLinked map.
  Individual rest/moving examples do not discharge the collective readout or its pillars.
- Transition applications must derive each admitted cohort's probability and coupled handoff
  dynamics before supplying `DecayChannel` inputs; see Decay's TODO.
- The coefficient applications in ParticleConstants must derive their physical work lists and shared currency
  for `MinimumMargin` / `LedgerSigns`; see `CoefficientPremises.workList` and ParticleConstants TODO.


## Local induced-whole applications

- Identify the admitted invariant joint carrier and observed coarse image; derive fibre
  preservation from local rules without allowing any part to consult the coarse coordinate.
  For reachable states beyond the full-product LocalSchedule test, determine the smallest adequate closed refinement and its physical capacity/
  tolerance. Future observation codes are a characterization, not free physical storage.
- Identify the retained reserve/intake, robust coarse viable neighbourhood, record drift/
  tolerance, Protocol and feedback observable before claiming whole pillar transfer.
  Prove coarse clock inheritance; do not invent a positive-drift model for a stationary grain.
