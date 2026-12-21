# HadronSubstrate — what a hadron is

The first hadron library. A composite is a list of ParticleAction catalogue objects (`Composite`);
the nucleon systems are assembled on the colour axes in the same module (`Nucleon.content`, indexed by `Fin 3`). This library also holds the
counts a composite reads before any price: the minimum room of a persistent configuration
(`Occupancy`), the one-cycle causal cone (`CausalCone`), one line and one cell (`Units`), the
spin-flavour and axial counts, the channel shares, the strange carrier's direction register,
the singlet reference share and the boundary-event weights (`TollGovernor`). Proposed mass
accounts such as `strangeStep` are in HadronConstants.

A count is not a price, and a register cardinality is not an occupation law. The composite's
execution is in [HadronAction](../HadronAction/README.md); masses are in
[HadronConstants](../HadronConstants/README.md).

[OVERVIEW](OVERVIEW.md) maps the declarations and their scope. [TODO](TODO.md) lists open work.

Imports: PersistenceMechanics, the E8 and Particle libraries. It must not import a later Hadron
library, PMAtoms or PMCosmology (`src/AuditDependencies.lean`). Allowed axioms: propext,
Classical.choice, Quot.sound.
