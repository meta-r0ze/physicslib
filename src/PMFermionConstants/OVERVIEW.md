# PMFermionConstants

PMFermionConstants holds the fermion sector's partition coefficients. It
mirrors PMConstants, which owns the vacuum partition. The Tier Ladder splits
the fermion sector into A (held cones), B (colour record) and C (mass interface).
EP supplies the catalogue, labels, stability results, older ledgers and decays.

The Lean source is the ground truth. This map changes no theorem or value.
Status letters: D = proved for the stated objects; P = named premise or
identification; O = open. See [SCOPE](../../SCOPE.md#named-premises).

| Layer | Input / owner |
| --- | --- |
| Upstream | PersistenceMechanics, PMSubstrate, PMAction, PMConstants, KA, EP |
| This library | Tier Ladder subsystems, coefficients, rows, v1/v2 records |
| Downstream | PMFlavor, PMHadrons, PMAtoms, PMCosmology |

## Tier Ladder

The Tier Ladder is the persistence pattern of elementary fermions. Three
subsystems split the work, one per PM-3 nested rule. Each fermion row is one
six-pillar system built from their partition coefficients.

### Subsystems

| Subsystem | Rule | Decides | Tier dependence |
| --- | --- | --- | --- |
| A Ladder | 1 Capacity Partitioning | The held spacetime cone (point, line, area) | Yes (support dimension) |
| B Colour Record | 2 Reversible Encoding | Colour record: D anchors, payload eta | Shares the generation cone |
| C Mass Interface | 3 Impedance Matching (PM-3 System 5) | Coupling to the scalar link; boundary terms: Map credit, holonomy, Toll legs | No: on when a boundary is regulated (tier >= 1) |

Main modules: `SectorCapacity`, `SectorMap`, `SectorMargin`, `ColourRecord`,
`MassInterface*`, `SectorCurrency`, `SectorLedger`, `RegulationForcing`,
`Localization`, `BoundaryInterface`, `UnitSubsumption`.

### Partition coefficients

`Coefficients` holds one entry per coefficient. `CoefficientPremises`
classifies every premise behind it.

| Coefficient | Owner, pillar | Value | Status |
| --- | --- | --- | --- |
| Line capacity | A, Capacity | pi * Delta (`capacityTerm`) | Proved identity |
| Tier-1 configuration | A, Capacity | sigma per line event | Named premises |
| Colour multiplier | A/B, Capacity | D per cone event | Named premises |
| Payload | B, Map | eta = 171/172 | Named premises |
| Budget | C, Capacity | B = vevRatio / sqrt 2 | Named premises |
| Per-leg price | C, Toll | a / (1 - a), a = causalCoupling | Named premises |
| Legs | C, Toll | sigma + chi = 7 | Named premises |
| Holonomy | C, Protocol | pi * chi | Named premises |
| Boundary credit | C, Map | chi (two boundary-point coordinates) | Named premises |
| Margin | record, Margin | Delta * marginTerm / provision | Named premises |
| Governor | record, Governor | 0 (minimal provision) | Named premises |
| Tier-2 area | A, Capacity | candidate only | Underived |
| Tier-2 line | A, Capacity | candidate only | Underived |

| Premise class | Meaning | Count |
| --- | --- | --- |
| upstream | Proved elsewhere | 12 |
| definition | Cited reading of a PM definition | 14 |
| mathematics | Standard maths or physics, not proved here | 4 |
| model | Not forced. Open work (`CoefficientPremises.workList`) | 30 |

Leading-term `model` premises: key-to-tier map, `LocalizationByBoundary`,
`ConfigurationImpliesExistence` (sigma); no owned colour boundary, own colour
cadence, unanchored colour frame, `GenerationSharesCone` (D); reference cell
(eta); link calibration, `CouplingReadout`, `ReserveMarginIdentification` (B).

### Generations

The generation count is an upstream input: KA `GenerationClock` gives three
keys. `silent_tier_square` gives silent-root counts 0, 2, 8 = 2 n^2 at the
reordered keys (observation only). The open item is the key-to-tier map.

`RegulationForcing` termination and the deleted `GenerationCount` tried to derive
the count inside A. They are superseded. `SliceBoundary` keeps the slice-boundary facts
(tier 2 slice boundary S^0 with two ends; Euler-net prices under the named
`NerveReading`).

### Rows

| Row | Tier | A | B | C | Status |
| --- | --- | --- | --- | --- | --- |
| e | 0 | 1 (unit, Margin floor) | none | none | Unit by definition |
| mu | 1 | sigma * Delta | none | -chi, -pi*chi, (sigma+chi) a/(1-a) | Conditional (v2) |
| tau | 2 | tier-2 object underived | none | as mu | Underived |
| s | 1 | D * Delta / eta | colour record | colour Protocol in [0, pi] | Conditional (v1 interval) |
| b | 2 | D * Delta^2 / eta via shared cone | colour record | as s | Underived (cone tier comes from tau's tier) |
| t | saturation | budget level | weight ~0 | y = 1 | Conditional |
| u, d, c | - | - | - | - | Not derived (first-generation kernel; charm shift) |

### Recorded comparisons (tools/e8p only; not inputs)

| Row | v1 (Round 13) | v2 |
| --- | --- | --- |
| mu | 210.869, +1.98% | 206.768272, -5.5e-8 relative |
| tau | 3902.14, +12.2% | excluded |
| s | [169.87, 173.01], -7.2% to -5.4% (MS-bar) | normalization shift only |
| b | [7435.2, 7438.3], -9.2% (MS-bar) | flagged underived |
| t | 340,669.6, +0.88% | 340,712 |

v1 and v2 records are permanent. Full output: `tools/e8p/e8p_output.txt`,
`e8p_output_v2.txt`. The v2 boundary reassignment was noticed with the v1
muon miss in view; its justification is PM-3 System 5.

### Errors found and fixed

| Error | What went wrong | Fix |
| --- | --- | --- |
| Wrong owner | Boundary terms were built with A's tier rule | Moved to C (`BoundaryInterface`) |
| Double duty | chi was both C's boundary and A's tier-2 increment | tau and b marked underived (`TierTwoGap`, `SubsystemAudit`) |
| Double count | Unit billed for isolated rows only; Margin added on top of the electron floor | `UnitSubsumption` |

The four meanings of 2 (`SubsystemAudit`): dim S^2 (Map credit), chi(S^2)
(holonomy), two orientations (Toll boundary legs), chi(S^0) (tier-2 slice ends,
A-side candidate).


## Source and record rules

Use `Values` for public Tier Ladder exports. EP `Values` retains catalogue,
legacy mass and lifetime exports. `Coefficients` is a source registry, not a
second numeric export API. The existing named premises and derivation limits
move with their modules; this split does not close any open mechanism.

The freeze verifiers read the original commits (v1 c0ff3d3, v2 ff95d5b).
Manifests and saved comparison output remain permanent. Current module paths
can change without rewriting the historical record. Working notes stay in
Lean docstrings; retired code stays in git history.
