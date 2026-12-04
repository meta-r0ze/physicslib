# PMElementaryParticles

## What EP is

EP catalogues the matter and gauge content that the E8 substrate supplies. It
states which labels each operation conserves. It builds each elementary fermion
as a six-pillar persistent system, the **Tier Ladder**. It compares results with
data only in `tools/e8p`.

The Lean source is the ground truth. This file is a map. Working notes are in
module docstrings. Older round-by-round notes are in git history.

| Layer | Content | Status |
| --- | --- | --- |
| Substrate inputs | E8 integers, the 43-state clock, three generation keys, causal cones, the vacuum ledger | Proved upstream (PMSubstrate, PMAction, KA, PMConstants) |
| Catalogue | 16 channels per generation, gauge directions, Q/B/L, spin fibre | Proved for the supplied representation (premises in SCOPE) |
| Tier Ladder subsystems A, B, C | 13 partition coefficients | See [Tier Ladder](#tier-ladder) |
| Tier Ladder rows | One six-pillar system per fermion | e, mu, t conditional; others open |
| Transitions | Decays between rows | Not converted to the Tier Ladder |
| Composites | Hadrons, atoms | PMHadrons, PMAtoms (older ledgers) |

Status letters in tables: D = proved for the stated objects. P = supplied
premise or identification. O = open.

## Symmetries and sources

| Symmetry or label | Lean source | Status |
| --- | --- | --- |
| Lattice translations | KA `AlignedRootWalk.shift`, `translation_unitary` | D on the periodic domain with homogeneous coefficients |
| Discrete time translations | PMAction `SplitUpdate`; `RestPhaseBridge.exact_energy_conserved` | D for the fixed momentum block. Tick duration P |
| Clock-fixing point group | KA `ClockSymmetry.Gplus`, `Gpm` | D for the aligned placement |
| Spin lift | KA `AlignedSpinLift.projective_mul`, `generator_implements` | D projective Clifford action. Full double-group irreps O |
| Finite spin restriction | `CatalogueSpin.quaternionRepresentation`, `positive_word_irreducible`, `two_copies` | D: two Q8 doublets, irreducible for the positive word action |
| Rotation sign | `Catalogue.matter_rotation`, `gauge_rotation`; `WalkSpinTransport.spin_rotation_word` | D: minus identity on spin, identity on vectors |
| Colour | PMConstants `ReferenceAxis.axis_stabilizer` | D SU(3) stabilizer under carrier premises P |
| Hypercharge | PMConstants `ReferenceAxis.bl_unique`, `CarrierRepresentation.charges_from_carriers` | D under carrier premises P |
| Weak sign pair | PMConstants `CarrierActions.same_axis_iff` | D sign-pair moves. Continuous SU(2) P |
| Generations | KA `GenerationClock` (three keys); `EPSpine.generation_card` | D: three keys. Key-to-family and key-to-tier maps O |

## Catalogue

| Matter per generation | Channels | Q | Colour | Weak | B, L |
| --- | --- | --- | --- | --- | --- |
| Left quark pair | 6 | +2/3, -1/3 | 3 | doublet | 1/3, 0 |
| Right up | 3 | +2/3 | 3 | singlet | 1/3, 0 |
| Right down | 3 | -1/3 | 3 | singlet | 1/3, 0 |
| Left lepton pair | 2 | 0, -1 | 1 | doublet | 0, 1 |
| Right charged lepton | 1 | -1 | 1 | singlet | 0, 1 |
| Right sterile neutral | 1 | 0 | 1 | singlet | 0, 1 |

Source: `Catalogue.class_counts`, `channelLabels`, `weak_from_wall`,
`colour_from_axis`. The representation itself is P.

| Inventory | Count | Certificate |
| --- | --- | --- |
| Channels per generation | 16 | `Catalogue.channels_per_generation` |
| Generations | 3 | `Catalogue.generations` |
| Matter components | 48 | `Catalogue.matter_count` |
| With conjugates | 96 | `Catalogue.signed_matter_count` |
| Colour generator directions | 8 | `CatalogueGauge.colourCoordinatesEquiv` |
| Weak generator directions | 3 | `CatalogueGauge.weakCoordinatesEquiv` |
| Gauge directions | 12 | `Catalogue.gauge_count` |
| Full finite inventory | 108 | `Catalogue.object_count` (no Higgs, no composites) |

Spin: `rotation_x`, `rotation_z`, `angular_casimir` (3/4) give a j = 1/2
module on the constructed fibre. Physical mode admission is O. Photon
helicities and W/Z/gluon polarizations are O.

## Persistence filter

| Filter | Certificate | Output | Limit |
| --- | --- | --- | --- |
| Matter Map | `Catalogue.map_observable_iff`; PMConstants `ProgramClasses.invisible_iff` | 45 matter components (90 with conjugates) | Removes the sterile class only |
| Isolated colour | P `Catalogue.IsolatedColourPremise` | 18 matter components + 4 electroweak directions | Confinement is not derived |
| Both | `Catalogue.persistent_subset` | Necessary membership | Not a recurrence or stability proof |

## Conservation and stability

| Quantity | Certificate | Open |
| --- | --- | --- |
| Generation | `EPSpine.step_keeps_generation`; KA `AlignedRootWalk.walk_preserves_generation` | Glue events change it. No rarity bound |
| Electric Q | `WalkCharge.free_links`, `wall_charge_iff`; `CatalogueGauge.charged_weak_grade` | Joint charged-vertex conservation |
| B | PMConstants `BaryonNumber.baryon_flipWeak`, `totalB_perm` | Interacting law |
| L | `CatalogueSelection.lepton_flipWeak` | Interacting law; neutrino assignment |
| Energy | PMAction `RestPhaseBridge.exact_energy_conserved` | Many-body thresholds |
| Fermion parity | `CatalogueSelection.Allowed` (condition) | P until transported to all vertices |

`CatalogueSelection.ThresholdStable` tests all destructive final lists.
`threshold_forbids_decay` forbids decay below threshold.
`single_sector_minimum_insufficient` shows a lowest one-particle energy is not
enough. `SectorStability` gives the operational Margin (least energy release to
a cheaper final): `lightest_stable`, `heavy_positive_gaps`, `margin_positive`.
`radiative_cheaper` shows labels alone do not force charged-current decays.

## Label selection rules

`CatalogueSelection.Allowed` tests total Q, B, L and fermion parity. It proves
no vertex or rate. `neutral_radiation_unbounded`: no finite complete final list.

| Parent | Template | Certificate |
| --- | --- | --- |
| Charged lepton g | lepton h + neutrino g + antineutrino h | `leptonic_template` |
| Charged lepton g | lepton h + photon | `radiative_template` |
| Neutral electroweak direction | lepton + conjugate | `neutral_pair` |
| W pair | Q = +-1, B = L = 0, even parity | `charged_gauge_labels` |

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

## Decays

Decays are not yet converted to the Tier Ladder. Existing modules use older
mass ledgers.

| Topic | Modules | Status |
| --- | --- | --- |
| Survival | `DecayLaw`, `MeanLife`, `PersistenceMechanics.Rates` | Exact tick survival; hazard premises |
| Weak widths | `MuonRate`, `MassiveWidth`, `WExchangeRate`, `WeakMatching` | 192 pi^3 coefficient proved; current and measure supplied |
| Lifetimes | `MuonLifetime*`, `TauLifetime*`, `TauBranching`, `PhysicalUnits` | Older ledger masses; supplied corrections |
| Stability | `SectorStability` | Thresholds; charged-current-only is named |

Muon conversion map (to do): G_F from C (`WeakMatching.fermi_from_reference`);
m^5 from the total mass; 192 pi^3 from the measure (Protocol); threshold from
Margin (`SectorStability`); charged-current only from Governor (named); lepton
number from Map; retention from `Corrections`. Tau decays wait for tier 2.

## Older ledgers and inputs still in use

| Module | Content | Use |
| --- | --- | --- |
| `TierLedger` | Declared tier sets and status | Provenance; `TierLadder` all-cone audit |
| `LeptonMasses`, `QuarkMasses` | Declared mass formulas | Imported by PMAtoms, PMHadrons, lifetimes |
| PMSubstrate `SpeciesFootprints` | Declared footprints, sign grammar | Shared by the above |
| `MassScaling` | Fifth-power mass scaling | `MuonRate`, `WeakMatching` |
| KA `LightSpectrum`, `CarrierRatio`; `CriticalSpectrum` | Light-operator spectrum, carrier ratio, loop coefficient | Inputs for first-generation and carrier questions |

These modules do not select physical spectra. They stay until the Tier Ladder
replaces their importers.

## Tried and retired

Git keeps the former constructions. `NoGo` keeps counterexamples.

| Approach | Why retired | Reference |
| --- | --- | --- |
| Nested fermion levels with a muon parent | Counts and periods not derived | `NoGo`, `9fbdf9d` |
| Six charges from six pillar names | Pillar names do not set prices | `NoGo`, `9fbdf9d` |
| Hamming-code record pricing | Equal-length codes change the distance | `NoGo.encoding_changes_distance` |
| Minimized flat ring programs | Supplied requests do not select firing | `NoGo.quiet_program_cost` |
| Classical autonomous-rule census | Does not select the amplitude generator | KA `ClassicalLimit.closed_cycle_even` |
| Stored per-site clock | Not derived from the walk | KA `NoGo.Reader` |
| Flat generator cost minimization | Selects zero or no minimum | PMAction `GeneratorSelection` |
| Two-wall Protocol 2 pi | One eigenmode spans both chiralities; a 2 pi rotation gives one sign | Tier Ladder v2 review |
| Tier-1 leg count sigma; one-flip Protocol pi | Wrong subsystem (A rule applied to C) | `BoundaryInterface` |
| chi * Delta^2 as tau's tier-2 term | chi belongs to C | `TierTwoGap` |
| Generation count derived in A | Count is upstream (`GenerationClock`) | `CoefficientPremises` |

See [TODO](TODO.md) for open work and [SCOPE](../../SCOPE.md#named-premises) for premises.
