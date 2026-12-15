# ParticleTransfer — how a particle record's information crosses between generations

ParticleTransfer is the Transfer slot of the Particle level, after E8Transfer at the E8 level. A
particle record is a packet of three class slots; a transfer moves the whole packet to another
generation by one of three routes (conduction, promotion, jump) through the node. Flavor, the CKM
and PMNS matrices, is the Standard Model's readout of these transfers.

| Start here | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | What a transfer is, the nine transfers, the routes, then the Flavor readout, D/P/O status and e8p rows |
| [TODO](TODO.md) | Open work by transfer and route |
| [SCOPE](../../SCOPE.md#named-premises) | Named application inputs |

Masses are the Tier Ladder rows of [ParticleConstants](../ParticleConstants/README.md) (`Values`);
ParticleTransfer defines none. Experimental data stay in tools/e8p. Generation ownership and
failure lookup are in the [Generation chain](OVERVIEW.md#generation-chain) table.

Most modules are Action by content (tools/flavor_split_report.md: mixing, currents, node passages);
some have moved to ParticleAction/Transfer and ParticleTransitions/Transfer.
