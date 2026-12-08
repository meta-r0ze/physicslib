# PMElementaryParticles

EP catalogues the matter and gauge content of the E8 substrate. It checks
labels, symmetries, conservation and stability thresholds.
[PMFermionConstants](../PMFermionConstants/README.md) owns the Tier Ladder;
[PMElementaryParticlesDecay](../PMElementaryParticlesDecay/README.md) owns decays.
Data stay in `tools/e8p`.

| Start here | Modules / guide |
| --- | --- |
| Catalogue and labels | `Catalogue`, `CatalogueSpin`, `CatalogueGauge`, `CatalogueSelection`, `EPLabelGen` |
| Stability thresholds | `CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`, `negative_threshold` |
| Units | `SharedUnits`, `PhysicalUnits` |
| Public EP exports | [Values](Values.lean) |
| Proof map and open work | [OVERVIEW](OVERVIEW.md), [TODO](TODO.md) |
| Named inputs | [SCOPE](../../SCOPE.md#named-premises) |

Use one canonical definition per quantity and reference upstream results.
Keep working notes in Lean docstrings; delete retired code and use git history.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.
