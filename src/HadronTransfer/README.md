# HadronTransfer — information transfer between hadrons

The last hadron library: the hadron-level instance of `PersistenceMechanics.InformationTransfer`
(conduction, promotion, jump) between hadrons, as E8Transfer is between E8 nodes and
ParticleTransfer is between particle packets. `NucleonExchange` has what can cross between two
nucleons, and with what amplitude.

[OVERVIEW](OVERVIEW.md) states its scope. [TODO](TODO.md) lists the open work.

Imports: every earlier Hadron library. PMAtoms reads it; it must not import PMAtoms or PMCosmology
(`src/AuditDependencies.lean`).
