# HadronConstants — constants and conditional hadron accounts

This library supplies substrate formulas, finite register counts, spin-flavour algebra and
conditional dressing bounds used by [HadronsSubstrate](../HadronsSubstrate/README.md). It does not construct
hadron executions or derive their occupied services from register counts.

Modules: `Units`, `AxialCount`, `ChannelShares`, `SingletReference`, `TollGovernor`,
`StrangeCarrier`, `SpinFlavor`, `StrongDressing`. The strange half-step, full direction-register
occupation and probe/reference identifications remain application readings. StrongDressing
also supplies external perturbative coefficients and model intervals; the library is not an
E8-only dynamical derivation of those inputs.

[OVERVIEW](OVERVIEW.md) separates checked mathematics from physical identifications.
[TODO](TODO.md) lists open mechanisms. Structural review and tests:
`tools/hadron_structure_review_report.md`, `tools/hadron_structure_review.py`.

The library reads the substrate, generic PM rules and carrier libraries. It must not import
HadronsSubstrate, HadronsTransitions, PMAtoms or PMCosmology. See `src/AuditDependencies.lean`.
For a local check use `lake env lean src/HadronConstants/<Module>.lean`; no full build is
needed for the structural review. Allowed axioms: propext, Classical.choice, Quot.sound.
