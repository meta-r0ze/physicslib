# E8Transfer — how information crosses between nodes of the E8 substrate

E8Transfer is the Transfer slot of the E8 level (E8Substrate → E8Action → E8Constants →
E8Transitions → E8Transfer). The three transfer modes are substrate-free in
`PersistenceMechanics.InformationTransfer`: Boundary Conduction, Capacity Promotion and
Coordinate Jump. This library is their E8 instance.

| Start here | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | What each module proves, grouped by topic |
| [TODO](TODO.md) | Modules still to move here, and open work |

The particle-level transfers (the CKM and PMNS readouts) are in ParticleTransfer; they build on
these lemmas (for example `KronSeries` and `VubSeriesPath` on `NodeElimination`).
