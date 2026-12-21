# HadronConstants — hadron masses and spectrum

[`CompositeTemplate.row`](CompositeTemplate.lean) prices the six catalogue composites.
`Content` audits the assigned interface terms against unsigned light d counts.
`CompositeMasses` exports those rows and their bounds. `HadronTemplate` gives the closed
identities, the public Λ template and the conditional neutron-interface test. `NucleonBase` translates the row into event footprints,
and `NucleonLedger` proves cancellation and split pricing. The library also covers
lines, the relative spin price (`CompositeTemplate.withSpin`, applied in `SpinFlip`), magnetic shares, spin-flavour masses, the Coleman–Glashow relation and the
strong-dressing interval. Public values are in `Values`.

`NucleonBooking` relates the row to a conditional gross inventory and tests the binding currencies.
HadronAction `NucleonOperations` tests the reference and covering baselines used by the Row ledger.
The electric shell reading leaves the incremental price open (HadronAction `ElectricReader`).
The ledgers are proposed (`M`): a proved identity between them does not derive their physical
allocation. For comparison only, `StrongDressing` evaluates supplied perturbative QCD coefficients; it is not an E8
derivation of them.

[OVERVIEW](OVERVIEW.md) maps the declarations and their scope. [TODO](TODO.md) lists open work.

Imports: HadronSubstrate, HadronAction and everything earlier. It must not import
HadronTransitions or a later library (`src/AuditDependencies.lean`). Allowed axioms: propext,
Classical.choice, Quot.sound.
