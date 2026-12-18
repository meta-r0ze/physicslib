# ParticleAction

ParticleAction catalogues the matter and gauge content of the E8 substrate. It checks
labels, symmetries, conservation and stability thresholds.
[ParticleConstants](../ParticleConstants/README.md) owns the Tier Ladder;
[ParticleTransitions](../ParticleTransitions/README.md) owns decays.
Data stay in `tools/e8p`.

| Start here | Modules / guide |
| --- | --- |
| Catalogue and labels | `Catalogue`, `CatalogueSpin`, `CatalogueGauge`, `CatalogueSelection`, `EPLabelGen` |
| Packet geometry | [MassHop](MassHop.lean), [NeutralCarriers](NeutralCarriers.lean) |
| Stability thresholds | `CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`, `negative_threshold` |
| Units | `SharedUnits`, `PhysicalUnits` |
| Node machine | `NodeInterface`, `NodeBoundary`, `NodeRecord`, `NodeLaws`, `NodeReferenceSelection`, `DensityGrain`, `PacketCurrent`; flavour transfer in `Transfer.ActiveAddress`, `Transfer.FirstTransfer`; schedule in `MaximinRefresh`, `SectorBudget`, `FlipReadPricing`, `JointSuccessorConstraints`, `RootCollisionRoutes`, `WallCrossing` |
| Public ParticleAction exports | [Values](Values.lean) |
| Proof map and open work | [OVERVIEW](OVERVIEW.md), [TODO](TODO.md) |
| Named inputs | [SCOPE](../../SCOPE.md#named-premises) |

Use one canonical definition per quantity and reference upstream results.
Keep working notes in Lean docstrings; delete retired code and use git history.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.

## Node machine

`NodeLaws` supplies H-independent unitary response, Born constraints, the one-reference law,
stationary reference admission and the refresh capacity/order ledger. The node's laws hold for
every admitted update; its primitive program, prices and event order are named premises. What
the node and flavour runs of 2026-12-12 to 12-15 showed is in OVERVIEW, "Lessons from the node
and flavour work".
No generator, occupied mode or theta is selected. The canonical stationary-part attachment
reuses CompositeExecution's host; reference ownership/metadata and physical repair pricing
remain open. The residual availability is 11/43, distinct from the refresh rate 1/43.
