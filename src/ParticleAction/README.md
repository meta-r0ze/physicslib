# ParticleAction

ParticleAction catalogues the matter and gauge content of the E8 substrate. It checks
labels, symmetries, conservation and stability thresholds.
[ParticleConstants](../ParticleConstants/README.md) owns the Tier Ladder;
[ParticleTransitions](../ParticleTransitions/README.md) owns decays.
Data stay in `tools/e8p`.

| Start here | Modules / guide |
| --- | --- |
| Catalogue and labels | `Catalogue`, `CatalogueSpin`, `CatalogueGauge`, `CatalogueSelection`, `EPLabelGen` |
| Stability thresholds | `CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`, `negative_threshold` |
| Units | `SharedUnits`, `PhysicalUnits` |
| Node machine | `NodeInterface`, `NodeBoundary`, `NodeRecord`, `NodeLaws`, `NodeReferenceSelection`, `NodeAction`; schedule in `MaximinRefresh`, `SectorBudget`, `FlipReadPricing`, `JointSuccessorConstraints`, `RootCollisionRoutes`, `WallCrossing` |
| Public ParticleAction exports | [Values](Values.lean) |
| Proof map and open work | [OVERVIEW](OVERVIEW.md), [TODO](TODO.md) |
| Named inputs | [SCOPE](../../SCOPE.md#named-premises) |

Use one canonical definition per quantity and reference upstream results.
Keep working notes in Lean docstrings; delete retired code and use git history.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.

## Node machine

`NodeAction` exposes the node's operational action per tick through the generic
`PersistenceMechanics.OperationalBilling` bridge. It derives the global equality under local
phase/work balance and bounded-debt hypotheses, not a supplied global bill. The actual node
primitive execution, calibrated prices, physical clock and phase coupling remain open. The
balanced 32-service census and Born readout alone do not select them or class-1 event order.

`NodeLaws` supplies H-independent unitary response, Born constraints, stationary reference
admission and the actual refresh capacity/order ledger. See `tools/node_laws_report.md`.
No generator, occupied mode or theta is selected. The canonical stationary-part attachment
reuses CompositeExecution's host; reference ownership/metadata and physical repair pricing
remain open. The residual availability is 11/43, distinct from the refresh rate 1/43.
