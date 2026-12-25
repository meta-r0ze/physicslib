# ParticleAction

## Packet geometry

[MassHop](MassHop.lean) enumerates placed packets, hop roots, return
profiles and clock directions. [NeutralCarriers](NeutralCarriers.lean)
checks the lock, offsets, service addresses and relay endpoints.
ParticleConstants applies the tier and correction prices to these results.

[DarkStep](DarkStep.lean) asks if a step of E8 is dark. No: each step, and each sum of steps that is not
zero, is seen by light on the spacetime D₄ or by one of the 16 channels (`seen`, `only_nothing`). The tick
that light does not see turns quarks into leptons (`quiet_changes`, `no_charge_fits`), if a meeting is
any reflection. [ChargeMeeting](ChargeMeeting.lean) asks which meetings keep the charge. Of the 24 internal
steps only the six that exchange colours can carry a charge, and it is zero (`six_carry`, `others_carry_none`).
With charge kept the other 18 have no event (`others_idle`), and one of them is that quiet tick (`quiet_idle`).

[MatterStep](MatterStep.lean) asks where a matter channel can go. Each of the 16 channels goes to corners and
never along an axis (`eight_steps`, `axes_carry_none`). Forward it has four corners, one tetrahedron for the left
channels and the opposite one for the right (`forward_four`, `hands`). A lossless step to them needs four states,
and each carrier goes its own way (`own_way`, `four_states`).

[MatterPlace](MatterPlace.lean) asks what a place keeps of its matter. If it reads a spin along each step, matter
has the speed `1/(2√3)` of a hop for each tick in all directions (`velocity`). Two carriers together have the
speed of matter exactly if both spins are along the wave (`pair_up`, `pair_flat`). Light as a message of its own is slower (`slower`).

[EndSpin](EndSpin.lean) asks which pair can be light. A pair in one channel is neutral, but its wave goes along its
direction (`same_hand`). Two forward carriers with opposite internal messages are charged (`opposite_charged`). A pair
across the two hands of one particle is neutral, and its wave goes across (`other_hand`). **All matter changes hand by
one internal message**, `h` for up quarks and neutrinos and `−h` for down quarks and electrons (`bridge`).

[HandMessage](HandMessage.lean) asks what holds `h`. No root has it alone (`no_bare`). Only the hidden label of the
clock, `cu`, has it with no tick and no place (`free_of_time`, `label_is_hand`). Two changes of hand leave one unit of
rest, two ticks, and no `h` (`two_make_rest`). A forward carrier changes its hand by one tick along an axis, for the
up kind to the left and for the down kind to the right (`mass_step`).

## What ParticleAction is

ParticleAction catalogues the matter and gauge content that the E8 substrate supplies. It
states which labels each operation conserves and which states are below every
decay threshold. ParticleConstants owns the Tier Ladder; ParticleTransitions
owns decays. Comparisons with data live only in `tools/e8p`.

The Lean source is the ground truth. This file is a map. Working notes are in
module docstrings. Older round-by-round notes are in git history.

| Layer | Content | Status |
| --- | --- | --- |
| Substrate inputs | E8 integers, the 43-state clock, three generation keys, causal cones, the vacuum ledger | Proved upstream (E8Substrate, E8Action, ParticleSubstrate, E8Constants) |
| Catalogue | 16 channels per generation, gauge directions, Q/B/L, spin fibre | Proved for the supplied representation (premises in SCOPE) |
| Tier Ladder | Partition coefficients and fermion rows | [ParticleConstants](../ParticleConstants/OVERVIEW.md) |
| Decays | Widths and lifetimes on the rows | [ParticleTransitions](../ParticleTransitions/OVERVIEW.md) |
| Composites | Hadrons, atoms | HadronSubstrate, PMAtoms |

Status letters in tables: D = proved for the stated objects. P = supplied
premise or identification. O = open.

## Symmetries and sources

| Symmetry or label | Lean source | Status |
| --- | --- | --- |
| Lattice translations | ParticleSubstrate `AlignedRootWalk.shift`, `translation_unitary` | D on the periodic domain with homogeneous coefficients |
| Discrete time translations | E8Action `SplitUpdate`; `RestPhaseBridge.exact_energy_conserved` | D for the fixed momentum block. Tick duration P |
| Clock-fixing point group | ParticleSubstrate `ClockSymmetry.Gplus`, `Gpm` | D for the aligned placement |
| Spin lift | ParticleSubstrate `AlignedSpinLift.projective_mul`, `generator_implements` | D projective Clifford action. Full double-group irreps O |
| Finite spin restriction | `CatalogueSpin.quaternionRepresentation`, `positive_word_irreducible`, `two_copies` | D: two Q8 doublets, irreducible for the positive word action |
| Rotation sign | `Catalogue.matter_rotation`, `gauge_rotation`; `WalkSpinTransport.spin_rotation_word` | D: minus identity on spin, identity on vectors |
| Colour | E8Constants `ReferenceAxis.axis_stabilizer` | D SU(3) stabilizer under carrier premises P |
| Hypercharge | E8Constants `ReferenceAxis.bl_unique`, `CarrierRepresentation.charges_from_carriers` | D under carrier premises P |
| Weak sign pair | E8Constants `CarrierActions.same_axis_iff` | D sign-pair moves. Continuous SU(2) P |
| Generations | ParticleSubstrate `GenerationClock` (three keys); `E8Substrate.Generation.card` | D: three keys. Key-to-family and key-to-tier maps O |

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
| A record spans its left and right channel (`sameRecord`), so stability is over finals without the parent's record; the lightest negative colour-singlet record is stable against every such final; the electron is (ParticleConstants rows, E8 W) | `CatalogueSelection.negative_threshold`; Decay `ElectronThreshold.electron_threshold_stable` |

### Gauge and scalar modes (`GaugeModes`)

Gauge modes live on links (E8Action `GaugeTransport`); a link mode of momentum k has a polarization
in the four D4 directions, transverse to k. The scalar is the one doublet direction that no
generator moves.

| Mode | Polarizations | Spin | Certificate |
| --- | --- | --- | --- |
| Massive vector (W+, W-, Z: the 3 directions that move the reference) | 3 spatial | 1 (`vector_casimir` = 2) | `massive_polarizations`, `rest_not_transverse` |
| Massless vector (photon, 8 gluons) | 2, helicity +1 and -1; the third transverse direction is k, a frame change | 1 | `massless_polarizations`, `light_is_gauge`, `helicity_plus`, `helicity_minus` |
| Scalar | 1: the radial doublet direction | 0 | `doublet_decomposition`, `tangent_not_radial`, `scalar_mode_count` |
| Electroweak count | 4 x 2 + 4 = 3 x 3 + 1 x 2 + 1 = 12 | | `electroweak_mode_count` |

The three moved doublet directions are the scalar budget (`ScalarLedger.scalarBudget_eq_movedCount`).
The W mass is `E8Constants.GaugeSpectrum.wMassSquared` (tree; `WZOnShell` for Delta r). The scalar is the
`Catalogue` entry `Scalar` (`WeakRep.radial`).

## Persistence filter

| Filter | Certificate | Output | Limit |
| --- | --- | --- | --- |
| Matter Map | `Catalogue.map_observable_iff`; E8Constants `ProgramClasses.invisible_iff` | 45 matter components (90 with conjugates) | Removes the sterile class only |
| Isolated colour | `ColourConfinement.isolated_colour_records` (`Catalogue.IsolatedColour` for the catalogue's persistence `RecordPersists`) | 18 matter components + 4 electroweak directions + the scalar (`isolated_counts`, `isolated_total` 23) | Derived: Gauss on the D4 shells, the vacuum's colour restoration as the floor |
| Both | `Catalogue.persistent_subset`, `ColourConfinement.persistent_subset_records` | Necessary membership | Not a recurrence or stability proof: `RecordPersists` tests colour only (`recordPersists_iff`) |

**Confinement is not a record statement.** The Map and Margin routes (ParticleSubstrate `ColourMap`:
`vacuum_reference_not_persistent`, `PillarNecessity.point_viable_not_persists`, `symmetric_move_free`;
`UncorrectedWander.robust_set_component`, `robust_set_path`; `lone_colour_no_readout`,
`pair_readout_invariant`) show that an isolated non-singlet's colour is unreadable and cannot be part
of a persisting record. They do not exclude the object: a record that reads "this object, any
colour" is untouched. The Capacity route (`PersistenceMechanics.FluxShells.isolated_source_not_persists`:
an isolated source pays for every shell around it) can, and does (`ColourConfinement`). The field
exists (`sourceField_exists`); no record's demand covers it (`coloured_field_unpayable`). Gauss: a
bare non-singlet source (fundamental, conjugate or adjoint) is fixed by no nonzero vector of `SU(3)`,
so every shell around it carries flux. Floor: colour has no frame-stored reference, so the vacuum
restores every coloured channel once per refresh (`RequirementComplement.colour_requirement`); a
record that keeps a flux link pays `η/Δ` per tick for it. Costs are event counts, never negative,
so no area law is needed.

## Conservation and stability

| Quantity | Certificate | Open |
| --- | --- | --- |
| Generation | `ClockWalk.step_keeps_generation`; ParticleSubstrate `AlignedRootWalk.walk_preserves_generation` | Glue events change it. No rarity bound |
| Electric Q | `WalkCharge.free_links`, `wall_charge_iff`; `CatalogueGauge.charged_weak_grade` | Joint charged-vertex conservation |
| B | E8Constants `BaryonNumber.baryon_flipWeak`, `totalB_perm` | Interacting law |
| L | `CatalogueSelection.lepton_flipWeak` | Interacting law; neutrino assignment |
| Energy | E8Action `RestPhaseBridge.exact_energy_conserved`; `CatalogueSelection.negative_threshold` | Thresholds of finals with coloured objects (Hadrons) |
| Fermion parity | `CatalogueSelection.Allowed` (condition) | P until transported to all vertices |

`CatalogueSelection.ThresholdStable` tests every allowed isolated final that does not contain the
parent's record (`sameRecord`). It is a record condition: at component level `e_L -> e_R` is
allowed, so no energy satisfies it. `threshold_forbids_decay` forbids decay below threshold.
`single_sector_minimum_insufficient` shows a lowest one-particle energy is not enough.
`negative_threshold` gives it for a negative record below every other negative colour-singlet
record. The electron instance (`ElectronThreshold`) and the nearest cheaper final of a decay
(`SectorStability.NearestGap`) are in ParticleTransitions.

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

[ParticleConstants](../ParticleConstants/OVERVIEW.md) owns the Tier Ladder:
held cones, the colour record, mass interfaces, partition coefficients and
fermion rows. ParticleAction supplies its catalogue and label inputs.

## Decays

Decay machinery and widths are in ParticleTransitions (contact widths, phase factors,
measures, survival law, transitions, the lepton widths on the Tier Ladder rows). ParticleAction keeps the
catalogue final states it counts (`FinalChannels`, `SubstrateFinalStates`) and the units
(`PhysicalUnits`, `SharedUnits`).

## Tried and retired

Git keeps the former constructions. `NoGo` keeps counterexamples.

| Approach | Why retired | Reference |
| --- | --- | --- |
| Nested fermion levels with a muon parent | Counts and periods not derived | `NoGo`, `9fbdf9d` |
| Six charges from six pillar names | Pillar names do not set prices | `NoGo`, `9fbdf9d` |
| Hamming-code record pricing | Equal-length codes change the distance | `NoGo.encoding_changes_distance` |
| Supplied-firing ring screen (`ProgramWitness`, `EPSpine.Program`) | Supplied requests do not select firing; superseded by ParticleConstants `RowRecord` record pillars | git history |
| Classical autonomous-rule census | Does not select the amplitude generator | ParticleSubstrate `ClassicalLimit.closed_cycle_even` |
| Stored per-site clock | Not derived from the walk | ParticleSubstrate `NoGo.Reader` |
| Flat generator cost minimization | Selects zero or no minimum | E8Action `GeneratorSelection` |

See [TODO](TODO.md) for open work and [SCOPE](../../SCOPE.md#named-premises) for premises.


## Node

The node is the place where the three generation classes exchange. These APIs state its laws for
every admitted update. They select no generator, mass, mixing angle or event order.

| Module | Certifies | Input or open link |
| --- | --- | --- |
| `NodeInterface` | Three-service comparison: labels in `ZMod 3`, relative class reads (`node_reads_relative`), absolute read with a reference (`node_reads_absolute_of_ref`), singleton differences vanish, capacity bound (`node_capacity_needed`) | The reference is an input |
| `NodeRecord` | Born branch weights: `branchWeight`, `branch_is_born`, `branch_weights_sum`, `branch_weight_nonneg` | `RingReceiver` port identification; registration tolerance |
| `NodeBoundary` | Class walls; `legs` counts node crossings (0, 1, 2 for classes 0, 2, 1); `adjacent_iff_legs`, `continuous_iff_legs`, `class_two_starts_inside`; the reference couples to its own wall only (`couples_iff`) | Reading: a system's interior is what its held record couples to |
| `NodeLaws` | Stationary reference (`reference_persists`; repair `reference_service_iff`: w ≤ nπ); response for every unitary (`response`, `reference_response`, `hermitian_response`); doubly stochastic Born weights (`NodeRecord.branch_weights_sum`, `born_columns`, `born_reference_column`); one-reference law `one_class_node` (a unitary that fixes e_r is 1 ⊕ U(2)); `robust_fixed_iff`; schedule ledger (`ledger`: 32 booked, 11 free of 43, `availableFraction` = 11/43); forward order (`serviceTime`, `service_successor`) | No generator, mode or θ is chosen |
| `NodeReferenceSelection` | A singleton reference is strictly cheaper than any larger support, for any positive edge prices (`singleton_strictly_cheaper`, `selected_support_singleton`) | Admitted competitors and complete edge costs |
| `DensityGrain` | The density ρ = vv† and indexed column projectors are lumpable for every unitary (`density_lumpable`, `column_lumpable`); Born weights are their diagonals (`born_from_columns`) | Born weights alone are not a closed grain |
| `PacketCurrent` | The weak vertex is flavour-blind: coefficient δ per colour down → up, 1 charged lepton → neutral (`charged_entries`); the vacant static channel cannot affect it (`vacancy_invisible`) | Cited E8 doublet and chiral attachment |
| `MaximinRefresh`, `SectorBudget`, `FlipReadPricing` | Balanced refresh (runs 2/3, stream gaps 5/6, `idle_unique`, `every_quota_fits`); refresh bill; read-priced flips | Stream naming and reference quota are not selected |
| `JointSuccessorConstraints`, `RootCollisionRoutes`, `WallCrossing` | Successor limits; reversible port routings; chirality crossing at a wall | Not a selected vertex |

The Flavor CKM factors `rot23`, `rot13`, `rot12` satisfy `one_class_node` with reference classes
0, 1, 2 (ParticleTransfer `CKM`). The written product acts with references 2, 1, 0. Forward
composition admits three reference orders; the data cannot separate them (J moves by at most
2.6 %, `tools/ckm_order_check.py`). The order is a named premise.

## Flavour transfer

A generation is a packet of three class slots, read from the placed E8 channels
(`Transfer.ActiveAddress.bank_class`):

| Family | Active | Static | Omitted |
| --- | --- | --- | --- |
| First | 2 | 1 | 0 |
| Second | 1 | 0 | 2 |
| Third | 0 | 2 | 1 |

- The weak current moves the active slot only. A change of generation moves the whole packet,
  for example (2, 1) → (1, 0). The active slot alone gives (1, 1), which is not a generation
  (`first_pair`, `completion`; `GenerationCurrent.no_single_shift_changes`).
- Flavor's `TransferGraph` labels transfers by the omitted class. The current acts on the active
  class. The two charts differ by one cyclic step. ParticleTransfer reads its own chart.
- `Transfer.FirstTransfer` builds the first ↔ second transfer from existing reflection and
  inverse-triality words (`endpoints`). Without a return, the companion records the path and the
  two paths do not interfere (`raw`). A local, reversible return controlled by the outgoing
  carrier gives a common record (`decoded`). The active transfer is lumpable for the label
  (`active_lumpable`); with the companion the minimal closed readout is (present label, next
  label) (`future_iff`); `linked` gives the passive whole.
- Coherence of the in-block transfer follows from the event premise the dressing uses: the loss is
  registered, the in-block part is not, so it leaves no path record (SCOPE, Named premises).
  The amplitudes, routes and their premises are ParticleTransfer's (its OVERVIEW and TODO).

## Lessons from the node and flavour work (2026-12-12 to 2026-12-15)

Fifteen agent runs worked on the node bill, the node execution and the origin of mixing. The
results above are what remains. The construction modules and their tools/ reports were
retired on 2026-12-15; git keeps them. What they showed:

| Lesson | Evidence |
| --- | --- |
| Do not build the primitive program. At E8, laws hold for every admitted execution; do the same here. Nine runs that traced the implementation ended "underdetermined". Prices, owners, deadlines and ports are named implementation premises, not open work. | Node bill, concrete node, port and selection runs |
| A whole is a passive readout of local updates. It has no controller and no bill of its own. Its demand is the local work that changes its record. | PersistenceMechanics `InducedWhole`, `ofCoarse` |
| Persistence gives cKf ≤ budget. Equality needs selection. A scalar bill cannot fix the order of operations. | `OperationalBilling.retiming_total`, `ReserveSelection` |
| The six-pillar equation of a moving particle record is E² = ε² + m² ≤ (πΔ)². The line is the particle capacity unit. The action fixes form; masses and mixing are coefficient work. | ParticleConstants `RowAction.shell` |
| The particle level has no spacetime metric of its own. The node calendar is constant (11/43); per-record residual capacity 1 − E/(πΔ) is a budget, not a field. | `RowAction`, `NodeLaws.ledger` |
| The vertex is flavour-blind. Mixing is the relative frame of two descriptions; the node is absorbed into the frames. Mass spectra or power accounting alone do not select the frames. | `PacketCurrent`; charged-current run |
| Transfers that do not commute need one shared carrier. Independent parts commute under any lumpable readout. | node density run |
| Born weights are not a closed grain; ρ and column projectors are. Equal comparison flags can hide different transfers and opposite CP. | `DensityGrain` |
| The hop-record mass operators give the same eigenbasis in every charged sector, so CKM = identity under a common ladder identification. Mixing needs one static input that reaches two active outputs without cancellation. | mass-frame run |
| Stationary leakage cannot be uniformly small (δ³ = −k₀k₁k₂). Mixing must come from the difference between sectors. | static-leakage run |
| A generation change moves the whole packet. Coherence needs the companion to return before any irreversible read. The schedule admits export before, after or never; selection decides only with the complete persistence cost. | `ActiveAddress`, `FirstTransfer`; port and selection runs |
| Column-one balance gives positive interference and excludes quark removal by about 7% (d/(kab) ≈ 1.07). | ParticleTransfer `LeptonAction.removal_excluded`, `LeptonRoutes.interference` |
| Method: when a run ends "needs a narrower input" twice, stop tracing. Apply a pillar or selection constraint, or record a named premise. | All of the above |


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Catalogue generation identity and placed-channel/root tables | GenerationKeys; E8Action.ClockAlignment / ParticleSubstrate.GenerationClock; E8Action.GenerationEncoding/Walls | ParticleConstants.MassHop pricing and derived mass readings; ParticleTransfer family assignment | Check ChannelPlacement.generation_key_bridge and TrialityWalk. Look above for a mass or family failure. |


### Older ledgers still imported

| Module | Used by | Interpretation |
| --- | --- | --- |
| `TierLedger` | ParticleConstants `SectorCapacity`, `Localization`, `SupportDimension`; HadronTransitions `Emission`, `HadronicMatrixElement` (import only) | Declared tier sets; a comparison input, not a derived mass |
| `SubstrateLedger` | Hadrons `Nucleon` | Declared comparison ledger; not the ParticleConstants mass mechanism |

Retire each when its importers read the Tier Ladder instead.
