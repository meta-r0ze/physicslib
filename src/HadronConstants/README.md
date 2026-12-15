# HadronConstants — hadron masses and spectrum

The third hadron library: the proposed composite mass ledgers (`CompositeMasses`,
`MesonMasses`), their rests and template identities (`HadronRest`, `HadronTemplate`), the
nucleon base and ledger by system rows (`NucleonBase`, `NucleonLedger`), lines, the pair spin
price (`SpinFlip`), magnetic shares, spin-flavour masses, the Coleman–Glashow relation and the
strong-dressing interval. Public values are in `Values`.

The ledgers are proposed (`M`): a proved identity between them does not derive their physical
allocation. `StrongDressing` evaluates supplied perturbative QCD coefficients; it is not an E8
derivation of them.

[OVERVIEW](OVERVIEW.md) maps the declarations and their scope. [TODO](TODO.md) lists open work.

Imports: HadronSubstrate, HadronAction and everything earlier. It must not import
HadronTransitions or a later library (`src/AuditDependencies.lean`). Allowed axioms: propext,
Classical.choice, Quot.sound.
