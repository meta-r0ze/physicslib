# PMElementaryParticles

## What EP is

EP catalogues the matter and gauge content that the E8 substrate supplies. It
states which labels each operation conserves and keeps particle stability,
older ledgers and decay results. PMFermionConstants owns the Tier Ladder.
Comparisons with data live only in `tools/e8p`.

The Lean source is the ground truth. This file is a map. Working notes are in
module docstrings. Older round-by-round notes are in git history.

| Layer | Content | Status |
| --- | --- | --- |
| Substrate inputs | E8 integers, the 43-state clock, three generation keys, causal cones, the vacuum ledger | Proved upstream (PMSubstrate, PMAction, KA, PMConstants) |
| Catalogue | 16 channels per generation, gauge directions, Q/B/L, spin fibre | Proved for the supplied representation (premises in SCOPE) |
| Tier Ladder subsystems A, B, C | 13 partition coefficients | [PMFermionConstants](../PMFermionConstants/OVERVIEW.md) |
| Tier Ladder rows | PMFermionConstants: one six-pillar system per fermion | e, mu, t conditional; others open |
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
| Generations | KA `GenerationClock` (three keys); `PMSubstrate.Generation.card` | D: three keys. Key-to-family and key-to-tier maps O |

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

## Tier Ladder layer

[PMFermionConstants](../PMFermionConstants/OVERVIEW.md) owns the Tier Ladder:
held cones, the colour record, mass interfaces, partition coefficients,
fermion rows and permanent v1/v2 comparison records. EP supplies its catalogue
and label inputs. This split changes no theorem, premise or value.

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
| PMAction `LightSpectrum`, `CarrierRatio`; `PMFermionConstants.CriticalSpectrum` (retired; git history) | Light-operator spectrum, carrier ratio, loop coefficient | Inputs for first-generation and carrier questions |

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

See [TODO](TODO.md) for open work and [SCOPE](../../SCOPE.md#named-premises) for premises.


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Catalogue generation identity and placed-channel/root tables; legacy comparisons stay separate | GenerationKeys; KA ClockAlignment/GenerationClock; PMAction.GenerationEncoding/Walls | FC MassHop and derived mass readings; PMFlavor family assignment | Check ChannelPlacement.generation_key_bridge and TrialityWalk. Look above for a mass or family failure. |


### Legacy comparison ledgers retained in EP

| Module | Why it stays | Interpretation |
| --- | --- | --- |
| TierLedger | Both v1/v2 source manifests; legacy declared tier sets | Declared comparison input, not a derived mass or physical family map |
| LeptonMasses, QuarkMasses | Both manifests and e8p | Legacy ledger values and bounds, unchanged |
| KoideSelection, KoideSplit | Both manifests | Conditional Koide premise; no generation dynamics selected |
| SubstrateLedger | Both manifests | Legacy comparison ledger; not the FC generation mass mechanism |

Derived generation mass readings live in PMFermionConstants. Catalogue identity,
labels, stability and existing decay results remain here.
