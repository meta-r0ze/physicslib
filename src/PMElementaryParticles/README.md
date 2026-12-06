# PMElementaryParticles

EP catalogues the matter and gauge content of the E8 substrate. It checks
labels, symmetries, conservation and stability, and keeps older mass ledgers
and decay results. [PMFermionConstants](../PMFermionConstants/README.md) owns
the Tier Ladder and the fermion-sector partition coefficients. Data stay in
`tools/e8p`.

| Start here | Modules / guide |
| --- | --- |
| Catalogue and labels | `Catalogue`, `CatalogueSpin`, `CatalogueGauge`, `CatalogueSelection`, `EPLabelGen` |
| Stability and thresholds | `SectorStability`, `CatalogueSelection.ThresholdStable` |
| Decay machinery (masses as parameters) | `MuonRate`, `MassiveWidth`, `DecayLaw`, `RateModel`, `SectorStability` |
| Public EP exports | [Values](Values.lean) |
| Proof map and open work | [OVERVIEW](OVERVIEW.md), [TODO](TODO.md) |
| Named inputs | [SCOPE](../../SCOPE.md#named-premises) |

Use one canonical definition per quantity and reference upstream results.
Keep working notes in Lean docstrings; delete retired code and use git history.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.
