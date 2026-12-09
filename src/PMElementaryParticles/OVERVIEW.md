# PMElementaryParticles

## What EP is

EP catalogues the matter and gauge content that the E8 substrate supplies. It
states which labels each operation conserves and which states are below every
decay threshold. PMFermionConstants owns the Tier Ladder; PMElementaryParticlesDecay
owns decays. Comparisons with data live only in `tools/e8p`.

The Lean source is the ground truth. This file is a map. Working notes are in
module docstrings. Older round-by-round notes are in git history.

| Layer | Content | Status |
| --- | --- | --- |
| Substrate inputs | E8 integers, the 43-state clock, three generation keys, causal cones, the vacuum ledger | Proved upstream (PMSubstrate, PMAction, KA, PMConstants) |
| Catalogue | 16 channels per generation, gauge directions, Q/B/L, spin fibre | Proved for the supplied representation (premises in SCOPE) |
| Tier Ladder | Partition coefficients and fermion rows | [PMFermionConstants](../PMFermionConstants/OVERVIEW.md) |
| Decays | Widths and lifetimes on the rows | [PMElementaryParticlesDecay](../PMElementaryParticlesDecay/OVERVIEW.md) |
| Composites | Hadrons, atoms | PMHadrons, PMAtoms |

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
| Bosons (12 gauge directions + the scalar) | 13 | `Catalogue.boson_count` |
| Full finite inventory | 109 | `Catalogue.object_count` (no composites) |

Spin: `rotation_x`, `rotation_z`, `angular_casimir` (3/4) give a j = 1/2
module on the constructed fibre. Physical mode admission is O.

### Channels as records (`CatalogueRecords`)

| Result | Certificate |
| --- | --- |
| A channel's record label is its internal carrier; the record's charge is the catalogue's electric label | `channel_charge`, `channel_record` |
| Q/B/L at the weak vertex (one charged W) | `weak_vertex_allowed` |
| Q/B/L at the colour vertex (a gluon) | `colour_vertex_allowed` |
| Q/B/L at the mass link (left to right channel, same carrier, the scalar) | `scalar_vertex_allowed` |
| The conjugate entry is the record on the `-E` branch, same internal charge; its catalogue charge is the branch sign times it (reading) | `conjugate_record` |
| The weak vertex acts: a charged weak generator takes each moved channel to its partner | `CatalogueVertices.weak_vertex_nonzero` |
| The colour vertex acts: a traceless off-diagonal generator recolours a quark channel | `CatalogueVertices.colour_vertex_nonzero` |
| Every neutral matter channel but the total singlet has a charged weak partner; `ν_R`'s only vertex is the unread mass link | `CatalogueVertices.neutral_matter_observable` |
| A record spans its left and right channel (`sameRecord`), so stability is over finals without the parent's record; the lightest negative colour-singlet record is stable against every such final; the electron is (FC rows, E8 W) | `CatalogueSelection.negative_threshold`; Decay `ElectronThreshold.electron_threshold_stable` |

### Gauge and scalar modes (`GaugeModes`)

Gauge modes live on links (PMAction `GaugeTransport`); a link mode of momentum k has a polarization
in the four D4 directions, transverse to k. The scalar is the one doublet direction that no
generator moves.

| Mode | Polarizations | Spin | Certificate |
| --- | --- | --- | --- |
| Massive vector (W+, W-, Z: the 3 directions that move the reference) | 3 spatial | 1 (`vector_casimir` = 2) | `massive_polarizations`, `rest_not_transverse` |
| Massless vector (photon, 8 gluons) | 2, helicity +1 and -1; the third transverse direction is k, a frame change | 1 | `massless_polarizations`, `light_is_gauge`, `helicity_plus`, `helicity_minus` |
| Scalar | 1: the radial doublet direction | 0 | `doublet_decomposition`, `tangent_not_radial`, `scalar_mode_count` |
| Electroweak count | 4 x 2 + 4 = 3 x 3 + 1 x 2 + 1 = 12 | | `electroweak_mode_count` |

The three moved doublet directions are the scalar budget (`ScalarLedger.scalarBudget_eq_movedCount`).
The W mass is `PMConstants.GaugeSpectrum.wMassSquared` (tree; `WZOnShell` for Delta r). The scalar is the
`Catalogue` entry `Scalar` (`WeakRep.radial`).

## Persistence filter

| Filter | Certificate | Output | Limit |
| --- | --- | --- | --- |
| Matter Map | `Catalogue.map_observable_iff`; PMConstants `ProgramClasses.invisible_iff` | 45 matter components (90 with conjugates) | Removes the sterile class only |
| Isolated colour | `ColourConfinement.isolated_colour_records` (`Catalogue.IsolatedColour` for the catalogue's persistence `RecordPersists`) | 18 matter components + 4 electroweak directions + the scalar (`isolated_counts`, `isolated_total` 23) | Derived: Gauss on the D4 shells, the vacuum's colour restoration as the floor |
| Both | `Catalogue.persistent_subset`, `ColourConfinement.persistent_subset_records` | Necessary membership | Not a recurrence or stability proof |

**Confinement is not a record statement.** The Map and Margin routes (KA `ColourMap`:
`vacuum_reference_not_persistent`, `held_colour_not_persists`, `symmetric_move_free`;
`UncorrectedWander.robust_set_component`, `robust_set_path`; `lone_colour_no_readout`,
`pair_readout_invariant`) show that an isolated non-singlet's colour is unreadable and cannot be part
of a persisting record. They do not exclude the object: a record that reads "this object, any
colour" is untouched. The Capacity route (`PersistenceMechanics.FluxShells.isolated_source_not_persists`:
an isolated source pays for every shell around it) can, and does (`ColourConfinement`). Gauss: a
bare non-singlet source (fundamental, conjugate or adjoint) is fixed by no nonzero vector of `SU(3)`,
so every shell around it carries flux. Floor: colour has no frame-stored reference, so the vacuum
restores every coloured channel once per refresh (`RequirementComplement.colour_requirement`); a
record that keeps a flux link pays `η/Δ` per tick for it. Costs are event counts, never negative,
so no area law is needed.

## Conservation and stability

| Quantity | Certificate | Open |
| --- | --- | --- |
| Generation | `ClockWalk.step_keeps_generation`; KA `AlignedRootWalk.walk_preserves_generation` | Glue events change it. No rarity bound |
| Electric Q | `WalkCharge.free_links`, `wall_charge_iff`; `CatalogueGauge.charged_weak_grade` | Joint charged-vertex conservation |
| B | PMConstants `BaryonNumber.baryon_flipWeak`, `totalB_perm` | Interacting law |
| L | `CatalogueSelection.lepton_flipWeak` | Interacting law; neutrino assignment |
| Energy | PMAction `RestPhaseBridge.exact_energy_conserved`; `CatalogueSelection.negative_threshold` | Thresholds of finals with coloured objects (Hadrons) |
| Fermion parity | `CatalogueSelection.Allowed` (condition) | P until transported to all vertices |

`CatalogueSelection.ThresholdStable` tests every allowed isolated final that does not contain the
parent's record (`sameRecord`). It is a record condition: at component level `e_L -> e_R` is
allowed, so no energy satisfies it. `threshold_forbids_decay` forbids decay below threshold.
`single_sector_minimum_insufficient` shows a lowest one-particle energy is not enough.
`negative_threshold` gives it for a negative record below every other negative colour-singlet
record. The electron instance (`ElectronThreshold`) and the nearest cheaper final of a decay
(`SectorStability.NearestGap`) are in PMElementaryParticlesDecay.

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
held cones, the colour record, mass interfaces, partition coefficients and
fermion rows. EP supplies its catalogue and label inputs.

## Decays

Decay machinery and widths are in PMElementaryParticlesDecay (contact widths, phase factors,
measures, survival law, transitions, the lepton widths on the Tier Ladder rows). EP keeps the
catalogue final states it counts (`FinalChannels`, `SubstrateFinalStates`) and the units
(`PhysicalUnits`, `SharedUnits`).

## Tried and retired

Git keeps the former constructions. `NoGo` keeps counterexamples.

| Approach | Why retired | Reference |
| --- | --- | --- |
| Nested fermion levels with a muon parent | Counts and periods not derived | `NoGo`, `9fbdf9d` |
| Six charges from six pillar names | Pillar names do not set prices | `NoGo`, `9fbdf9d` |
| Hamming-code record pricing | Equal-length codes change the distance | `NoGo.encoding_changes_distance` |
| Supplied-firing ring screen (`ProgramWitness`, `EPSpine.Program`) | Supplied requests do not select firing; superseded by FC `RowRecord` record pillars | git history |
| Classical autonomous-rule census | Does not select the amplitude generator | KA `ClassicalLimit.closed_cycle_even` |
| Stored per-site clock | Not derived from the walk | KA `NoGo.Reader` |
| Flat generator cost minimization | Selects zero or no minimum | PMAction `GeneratorSelection` |

See [TODO](TODO.md) for open work and [SCOPE](../../SCOPE.md#named-premises) for premises.


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Catalogue generation identity and placed-channel/root tables | GenerationKeys; KA ClockAlignment/GenerationClock; PMAction.GenerationEncoding/Walls | FC MassHop and derived mass readings; PMFlavor family assignment | Check ChannelPlacement.generation_key_bridge and TrialityWalk. Look above for a mass or family failure. |


### Older ledgers still imported

| Module | Used by | Interpretation |
| --- | --- | --- |
| `TierLedger` | FC `SectorCapacity`, `Localization`, `SupportDimension`; Hadrons-Decay `Emission`, `HadronicMatrixElement` (import only) | Declared tier sets; a comparison input, not a derived mass |
| `SubstrateLedger` | Hadrons `Nucleon` | Declared comparison ledger; not the FC mass mechanism |

Retire each when its importers read the Tier Ladder instead.
