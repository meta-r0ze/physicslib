# PMElementaryParticles

EP catalogues the matter and gauge content of the E8 substrate, tests which
labels operations conserve, and builds each elementary fermion as a six-pillar
persistent system (the **Tier Ladder**). Measured values appear only in
`tools/e8p`.

- [OVERVIEW](OVERVIEW.md): what is proved, what is a premise, what is open.
- [TODO](TODO.md): open work, in order.
- [SCOPE](../../SCOPE.md#named-premises): named premises.

## Where to start

| Topic | Modules |
| --- | --- |
| Catalogue and labels | `Catalogue`, `CatalogueSpin`, `CatalogueGauge`, `CatalogueSelection`, `EPSpine` |
| Stability and thresholds | `SectorStability`, `CatalogueSelection.ThresholdStable` |
| Tier Ladder, Subsystem A (held cones) | `SectorCapacity`, `RegulationForcing`, `Localization`, `UnitSubsumption`, `SliceBoundary`, `TierTwoGap` |
| Tier Ladder, Subsystem B (colour record) | `ColourRecord`, `RecordEncoding` |
| Tier Ladder, Subsystem C (mass interface and boundary terms) | `MassInterface*`, `BoundaryInterface`, `BoundaryCredits`, `Corrections*` |
| One currency and the ledger | `SectorCurrency`, `SectorMassReadings`, `SectorLedger` |
| Partition coefficients | `Coefficients`, `CoefficientPremises` (premise classes and work list) |
| Recorded comparisons (v1, v2) | `BoundaryConvention`, `BoundaryCertificates*`, `Values`; output in `tools/e8p` |
| Decays (older ledgers) | `DecayLaw`, `MuonRate`, `MuonLifetime*`, `TauLifetime*`, `WeakMatching` |
| Older declared ledgers | `TierLedger`, `LeptonMasses`, `QuarkMasses`, PMSubstrate `SpeciesFootprints` |

## Rules for changes

- Derive each pillar from its mechanism. Do not choose terms by comparison with data.
- Keep one canonical definition per quantity. Reference upstream definitions.
- v1 and v2 comparison records are permanent. A changed mechanism is a new version.
- Working notes go in module docstrings. Retired code is deleted; git keeps it.
