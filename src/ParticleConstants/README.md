# ParticleConstants

`RowRecord.serial_priced_unit` identifies one refresh of owned visits with the electron row at phase 1/Δ.

Partition coefficients of the fermion sector, mirroring E8Constants for the
vacuum. The Tier Ladder has three subsystems: A (held cones), B (colour record),
C (mass interface). It consumes ParticleAction catalogue and label results. Decays on these rows are in
ParticleTransitions. This library sits between ParticleAction and ParticleTransfer.

| Start here | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | Subsystems, coefficients, premises, rows and recorded comparisons |
| [TODO](TODO.md) | Open mechanism work in order |
| [MassHop](MassHop.lean), [NeutralRows](NeutralRows.lean) | Tier pricing and neutral correction costs from ParticleAction packet geometry |
| [Coefficients](Coefficients.lean), [CoefficientPremises](CoefficientPremises.lean) | Canonical partition registry and premise classes |
| [Values](Values.lean) | Public Tier Ladder exports |
| [SCOPE](../../SCOPE.md#named-premises) | Named physical inputs |

Derive each term from its mechanism. Keep one canonical definition and reference
upstream results. v1/v2 comparison records are permanent; changed mechanisms
need a new version. Module notes belong in Lean docstrings. Retired code is
deleted; git keeps it. This refactor adds no physics or numeric value.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.
