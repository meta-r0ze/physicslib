# ParticleTransfer

Flavor here is a generation-label change in a charged-current event between entries of the [ParticleAction catalogue](../ParticleAction/OVERVIEW.md#catalogue). ParticleTransfer proves label transport, current and mixing identities, conditional selection tests, and bounds for supplied comparison formulas. It does not select the physical generator. The mass ordering and the key-to-family map are those of ParticleConstants (`MassHop.ladder_order`, `RowTemplate.leptonRowOf`). Masses are the Tier Ladder rows of [ParticleConstants](../ParticleConstants/README.md) (`Values`); ParticleTransfer defines none. Key-zero roots preserve generation; glue events can change it. The reference omitted-class exchange and the raw clock exchange are different. See [OVERVIEW](OVERVIEW.md) for their certified transport, D/P/O status and e8p rows; [TODO](TODO.md) lists open work in tower order. [SCOPE](../../SCOPE.md#named-premises) owns the application inputs. Experimental data stay in tools/e8p.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.

Flavor is being split into ParticleAction/Flavor (mixing, currents, node passages) and ParticleTransitions/Flavor (event rates); see tools/flavor_split_report.md.
