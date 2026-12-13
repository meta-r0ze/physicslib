# HadronsSubstrate — composite ledgers and conditional executions

This library defines catalogue composites, conserved labels, proposed mass ledgers, channel
classes and conditional composite executions. It reads the generic constants in
[HadronConstants](../HadronConstants/README.md); decay dynamics are in
[HadronsTransitions](../HadronsTransitions/README.md).

The Lean statements are the ground truth. A proved identity between proposed ledgers does not
derive their physical allocation. A sum of six named coefficients does not instantiate the
hadron's six-pillar dynamics. No concrete hadron whole `PillarNecessity.Model` is selected here:
`NucleonInterface.nucleon` takes the whole record `w` as an input.

- `Composite`, `Nucleon`, `Particle`, `ChannelClass`: labels, proposed masses, kinematic channels
  and their supplied classification rules. A lighter final alone does not prove a Margin failure.
- `CompositeMasses`, `HadronRest`, `HadronForm`, `MesonMasses`, `NucleonLedger`: unchanged proposed
  mass definitions and checked decompositions. The half strange step and spin occupation remain
  readings. `ClosedHold` gives finite-tier forcing for the specified admitted support.
- `NucleonInterface`, `MesonLines`: conditional allocations. Additional interface demand must
  exclude demand already booked in the parts. Total phase is booked once; the whole's dynamics,
  actual line modes and physical mass/readout identification remain open.
- `SpinFlip`, `MagneticShare`: proposed response accounts. Pair colour-state encoding does not
  prove independent pair records, their occupation, or a universal pair-only price.
- `Occupancy`: minimum-cardinality facts for a supplied persistence predicate. A unique minimum
  cardinality does not require a unique placement.

[OVERVIEW](OVERVIEW.md) maps the declarations and their scope. [TODO](TODO.md) contains open work
ordered by the structural dependencies. The review and reproducible counterexamples are in
`tools/hadron_structure_review_report.md` and `tools/hadron_structure_review.py`.

For local checks use `lake env lean src/HadronsSubstrate/<Module>.lean`; the structural review uses only
targeted checks, not a full build or whole-tree audit. Allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`. Import boundaries are in `src/AuditDependencies.lean`.
