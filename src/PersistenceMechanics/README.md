# PersistenceMechanics — PM framework

Lean 4 proofs for the survival/hazard, Gibbs and selection framework used by
Papers I–VI.

- What is checked: [OVERVIEW.md](OVERVIEW.md) — module map and results.
- What remains: [TODO.md](TODO.md) — inputs and open items.

Build: Lean 4.34.1 with Mathlib pinned in `lake-manifest.json`.

```sh
lake exe cache get
./build.sh PersistenceMechanics
```

- **DecayChannel.** Shared six-pillar decay template: capacity, map, protocol, governor, toll, margin, plus the channel action in the exponent.

- **ChannelMeasure / MarginCorrection.** Finite channel weights/probabilities and a supplied margin correction interface, shared by all decay systems.

- **CoherentAction.** Phase-preserving and cost-attenuating sectors of the same operational action, with combined weight and quality factor.

- **EffectiveAction.** The physics `S−iΓt/2` amplitude form with PM operational cost, normalized so `|A|² = exp(−βS_cost)`.

- **InformationTransfer.** The three general transfer modes: boundary conduction, capacity promotion, coordinate jump, with a shared phase/cost channel.

- **Rates.** Use ExponentialFilter for survival under a time-dependent hazard.
  Use Rates for constant hazards, parallel rate sums and finite mean life.
  A finite mean life needs a positive rate. HazardForm derives the common
  cost-proportional hazard, and Decay.rate computes the six-pillar channel rate.

The three nested-system rules are upstream here: `CapacityPartitioning`,
`ReversibleEncoding` and `ImpedanceMatching`. Applications must supply work,
coarse descriptions, metadata, interface laws and reserves. The rules do not
select a depth or a unique allocation. See [the rule map](OVERVIEW.md).

The substrate-free `Accounting`, `Hierarchy`, `Service`, `TransferPersistence`
and `WorkSelection` modules also live here. Constant-backlog balance has one
proof in `CapacityPartitioning`; `Service` supplies repeating-cycle applications.

`OperationalClock.demand` is the canonical operational action c*K*f (per tick on a tick clock).
`OperationalBilling` derives its global phase equality from owned priced operations, a common
period and an explicitly phase-coupled bounded work ledger. Applications owe the actual operation
inventory, clock, price and coupling; resource feasibility alone does not identify coherent phase.

`ReserveSelection` makes the missing surplus premise explicit: at fixed necessary demand,
selection of intake plus a cheaper persisting alternative at every strict surplus bounds the
conserved reserve. An actual finite upper store bound is another conditional route. Neither
follows from the six pillars or from minimizing spent action under a budget. See the
[operational budget map](OVERVIEW.md#operational-budgets-and-clocks).


Use `Execution.Link` for a shared reversible gate on two ports of a
`CompositeExecution`. `Execution.LinkExample` demonstrates parent-funded
persistence, a passive parity mode and its owned work per tick.

`Execution.InducedWhole` extends the canonical CompositeExecution with `ofCoarse` and
`WholeLinked`: a passive whole update is uniquely induced by local part updates exactly when
the onto coarse readout is lumpable. No local rule reads the coarse coordinate. Future
observations characterize the smallest autonomous refinement preserving a specified grain.
The whole demand reads the coarse-changing portion of existing local work, not another bill.
Physical model/cost/clock identifications and legacy instance migration remain application
obligations.
