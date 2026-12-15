# ParticleAction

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
| Both | `Catalogue.persistent_subset`, `ColourConfinement.persistent_subset_records` | Necessary membership | Not a recurrence or stability proof |

**Confinement is not a record statement.** The Map and Margin routes (ParticleSubstrate `ColourMap`:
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

The node interface, boundary, record, laws, operational action and schedule are
ParticleAction contracts.

### Operational action

`NodeAction.refresh_frequency` gives f=1/Delta refreshes per substrate tick, and
`refresh_duration` reuses the physical record clock's period. Identifying primitive/walk
operations with those ticks is still an admission. `registered_count` derives K from the
sum of per-tick `TickRegistration.registered` cardinalities of supplied execution words;
it does not replace K with 32 opportunities. Registration excludes the already-paid refresh;
`nodeCycle` therefore combines a supplied baseline inventory with those extra events, and
`node_count` gives total K as baseline count plus extra registrations. An empty extra census
does not remove a coherent mode's positive phase or its baseline work. `registered_count_le_steps` and
`returning_count_zero` distinguish opportunities, internal steps and registered events.

`serviceCycle` partitions the existing service inventory into a reference subset and its
complement. The accounts are disjoint and total 32 (`reference_account`, `remaining_account`,
`service_partition`); a reference booking inside those services is not 32 plus a surcharge.
Physical reference, record, interface and whole operations are not proved to be exhausted
by that inventory. Every reference quota remains possible under resource bookkeeping.

`action_eq_work` specializes the generic bridge to explicitly arriving physical work;
it does not require selecting a node whole generator.
It derives the global operational-action equality from a calibrated uniform primitive price,
a bijection to the actual complete primitive inventory, matching slot/charge equations, and
a repeating bounded debt receiving that demand on the same clock. The inventory bijection
must include all baseline, reference, record, interface and whole primitives exactly once;
using sum tags alone does not prove physical non-overlap. It does not construct
that debt/state law or identify the whole model's demand with the walk's principal phase.
Different account prices use generic `parent_action_eq_phase`, not a fitted mean price.

The service-only unit-price action is strictly below pi (`unit_service_not_saturated`).
`service_saturation_iff` states the price that saturation would require; it does not select it.
A registered transition's duration floor, a calibrated through-leg expected price and a
substrate event fraction price different objects. `leg_action` retains that distinction;
zero node legs does not prove a free in-cycle transfer. Do not weight a successful-event count
by the trial's through probability a second time.

`branch_phase_invariant` shows K2 Born weights alone cannot select absolute phase. Generic
`retiming_total` also shows that a fixed operation census and prices have the same bill under
slot relabelling. The missing class/operator/primitive-to-clock intertwiner must select actual
class-1 placement. A whole-held response could impose order once constructed; the scalar bill
alone does not. No physical node line count or absolute operational action has been selected.
Tests and report: `tools/node_action_tests.py`, `tools/node_action_report.md`.

### Interface, boundary and record

These APIs state node processing with explicit inputs. They supply no particle
mass and no amplitude generator.

| Module family | Certifies | Input or open link |
| --- | --- | --- |
| `NodeInterface` | Restricted three-service comparison; labels in `ZMod 3`, relative class reads (`node_reads_relative`), absolute reference read (`node_reads_absolute_of_ref`), singleton differences vanish, capacity bound (`node_capacity_needed`) | Reference is an input; class-2 adjacency and the K1/K2/K3 contracts are open |
| `NodeAction` | Common-period rate, registered operation census; ownership partition; node specialization of the local-debt billing bridge; unsaturated service example and Born-phase invariance | Primitive inventory/update completeness, calibrated prices, physical clock/phase coupling and event order remain admissions |
| `NodeRecord` | Born branch weights: `branchWeight`, `branch_is_born`, `branch_weights_sum`, `branch_weight_nonneg` | `RingReceiver` port/request identification; registration tolerance |
| `NodeBoundary` | Class walls and modes moved from Flavor `TransferGraph`; `legs` counts node crossings (0, 1, 2 for classes 0, 2, 1); `adjacent_iff_legs`, `continuous_iff_legs`, `class_two_starts_inside` recover the transfer flags | Supplied transfer classes |
| Node interior | The reference's support lies on `refWall` (`reference_support_wall`, `reference_support_nonempty`); it couples to that wall and no other (`couples_iff`); `startsInside_iff_couples` derives the interior | The PM reading that a system's interior is what its held record couples to (`CompositeExecution.Interface`) |
| `JointSuccessorConstraints` | One-way projection, resource limits | Occupied successor |
| `RootCollisionRoutes` | Reversible port routings; payload and charge conserved | Not a selected vertex |
| `WallCrossing` | Chirality crossing at a wall | Node work; state identification |

### Laws and stationary reference

The earlier construction boundary in `tools/node_execution_report.md` is superseded as a
prerequisite: response and schedule geometry do not require selecting H, a mode or theta.
`tools/node_laws_report.md` contains the E8Action-to-node status table and scope distinctions.

| Result | Lean object | Scope |
| --- | --- | --- |
| Stationary reference / repair capacity | `NodeLaws.reference_persists`, `reference_service_iff` | Canonical VacuumCell(1,0); loaded n-line service persists iff w<=n*pi |
| Stationary parts | `CompositeExecution.WithStationaryParts`, `NodeLaws.withReference_persists` | Reuses host whole/binding/Interface; disjoint additional stationary accounts; no forced Map/Protocol |
| Unitary response | `NodeLaws.response`, `reference_response`, `hermitian_response` | Every admitted U/H; fixed reference has zero displacement; controlled kinetic remainder reuses Main |
| Born constraints | `born_rows`, `born_columns`, `born_reference_column`; NodeRecord nonnegativity | Doubly stochastic transfer probabilities; no chosen generator or absolute phase |
| Schedule ledger | `ledger` via WeakField available/clockSpeed | 43 slots, 32 active, 11 free; residual availability 11/43, not refresh frequency or physical speed |
| Forward opportunity order | `serviceTime`, `service_gaps`, `service_successor`, `service_next_cycle` | Actual active slots in absolute root time, with Nat's causal preorder |

NodeBoundary's reference-wall coupling permits either a separately owned stationary part or a
shared binding reference; it does not select ownership. Sites-wall and three-class amplitude
spaces still need a physical lift before wall support becomes transfer-matrix constraints.
Zero-leg class 0 is not forced to have identity U or zero total action. Spatial Margin is not
registration tolerance; stationary reference admission does not itself derive active repair.
The attachment retains the host label reference and cannot automatically use stationary
slack to repair an overloaded host. A shared resource/metadata extension remains open.

`NodeAction.action_eq_work` replaces the retired action_eq_demand: the old composite argument
was used only to project its arbitrary whole demand. Arriving work is now explicit, with the
same realized inventory, calibrated charge, clock, local phase/service debt and boundedness
premises. The universal unitary response and stationary service account coexist with that
bill without selecting H or theta. ReserveSelection still requires persistent cheaper supply
alternatives and the conserved-reserve/debt identification.

Class-1 event placement remains open: actual opportunity adjacency does not identify entry
and exit events or break the service naming/booking ambiguity. Choosing an H is not needed
for the capacity/order results above. The same division applies to a nucleon whole.

### One-reference transition law

`NodeLaws.robust_fixed_iff` applies PersistenceSelections.robust_iff on Fin 3 with X=U-I:
robust fixation under independent class phases is exactly identity columns on the reference
support. The earlier dimension objection does not obstruct this theorem. `class_exchange_split`
is the general diagonal/off-diagonal identity; it does not make a finite update's diagonal
unit phases or identify that update with the native exchange generator.

`OneClassNode U r` and `one_class_node` give the exact conditional 1 direct-sum U(2) law:
a unitary fixing e_r fixes its row and column, and its complementary referenceBlock is unitary.
NodeReferenceSelection now proves the strict positive-edge-price comparison; physical use
still needs the complete routed-work account and an admitted nonempty candidate family with
a singleton competitor. The three PersistenceSelections support theorems alone do not define
that physical minimizer. Singleton
support is only a multiple of e_r until normalization and global-phase choice are supplied.
See `tools/one_class_report.md` for the premise tests and the exact boundary of the claim.

Flavor's rot23, rot13, rot12 satisfy this law with reference classes 0,1,2. Their existing
rightmost-first product has reference order 2,1,0, while transfer labels have order 0,1,2.
The service schedule does not assign these events to opportunities; class-1 placement remains
open. The generic tripled ring Laplacian API is deleted; residualClock is renamed
availableFraction, which remains 11/43 and carries no clock interpretation.

### Schedule and read price

| Result | Lean | Scope |
| --- | --- | --- |
| Read-priced flips | `FlipReadPricing.type_spectrum_selection`, `persistence_selects_reads` | Requires supplied spectra and costs |
| Balanced refresh | `MaximinRefresh.maximinRefresh`, `active_runs`, `stream_gaps`, `stream_card`, `idle_unique`, `worst_run_lower_bound` | The witness has runs 2/3 and stream gaps 5/6. Idle uniqueness is structural; stream uniqueness is checked by the tool. The latency objective is a reading of probability maximin |
| Stream naming | `MaximinRefresh.serviceIndex`; `tools/refresh_maximin_schedule.py` | Eight of 24 namings minimize the combined worst wait at four slots. Sector and direction alternation tie. The bank/port/wall map is open |
| Reference bookings | `MaximinRefresh.bank_booking_sizes`, `bank_booking_subsets`, `every_quota_fits` | Every quota zero through eight fits a supplied stream; its 256 subsets are resource options. The tool retains every best-spread subset at each quota. A maintenance/read contract is open |
| Event placement | `MaximinRefresh.slotAdjacent`, `adjacency_annotations`; `tools/refresh_maximin_schedule.py --execution` | Ownership changes temporal adjacency. No class-one/class-two primitive is mapped to a service. Both stream families leave event adjacency and phase open |
| Two-stream dispersion, time dilation | E8Action `SectorBudget.certified_dispersion`, `lattice_time_dilation` | Comparator branch only |
| Operational action per tick | `NodeAction`; generic `OperationalBilling`; `SectorBudget.refresh_bill` | Global equality follows from calibrated owned operations and local bounded phase/work debt; physical node inventory, clock and coupling remain unconstructed |
| Clock/capacity instance | `ParticleAction.SectorBudget.refresh_bill` | The aligned refresh length and substrate capacity term; no absolute price selected |

## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Catalogue generation identity and placed-channel/root tables | GenerationKeys; E8Action.ClockAlignment / ParticleSubstrate.GenerationClock; E8Action.GenerationEncoding/Walls | ParticleConstants MassHop and derived mass readings; ParticleFlavor family assignment | Check ChannelPlacement.generation_key_bridge and TrialityWalk. Look above for a mass or family failure. |


### Older ledgers still imported

| Module | Used by | Interpretation |
| --- | --- | --- |
| `TierLedger` | ParticleConstants `SectorCapacity`, `Localization`, `SupportDimension`; HadronTransitions `Emission`, `HadronicMatrixElement` (import only) | Declared tier sets; a comparison input, not a derived mass |
| `SubstrateLedger` | Hadrons `Nucleon` | Declared comparison ledger; not the ParticleConstants mass mechanism |

Retire each when its importers read the Tier Ladder instead.


### Reference Economy and chronological order

`NodeReferenceSelection.routingPrice` explicitly prices reciprocal exchange edges touching
support. `singleton_price`, `large_support_price`, `singleton_strictly_cheaper` prove that
any singleton undercuts every larger support for arbitrary positive edge weights. Equal
prices are unnecessary. `selected_support_singleton` applies FloorSelection.Selected with
visible nonempty-content and singleton-competitor admissions. Physical work completeness
and admission remain open; empty content is not excluded by stationary Map, which has no slot.

`singleton_amplitude` and `fixed_singleton_one_class` remove scalar normalization/global-phase
choice from the exact basis-fixing law. Ray fixation with eigenphase lambda!=1 instead gives
lambda direct-sum U(2). The canonical zero-mode reference is exactly fixed.
`forward_reference_order_count` proves that forward reference 2-before-0 admits three orders.
The node schedule still has no physical handoff word, ownership, deadlines or event/service
map. Even symmetric positive handoff prices can give one, two or three minimizing orders.
ClockSymmetry.full_generation_image fixes the clock class and only swaps the other two;
it does not enforce three equal edge prices. Details: tools/reference_selection_report.md.

The Flavor ownership audit is tools/flavor_split_report.md: 84 modules including the facade,
78 primary Action and 6 Transitions; no moves. Fourteen isolated moves are import-safe and
70 admit dependency-closed waves. Nine direct violations obstruct the complete partition;
rate wrappers and facade exports must be separated before those moves.


### Passive induced-whole construction

PersistenceMechanics.Execution.InducedWhole supplies CompositeExecution.ofCoarse and
WholeLinked without a second composite definition. The whole is only the coarse reading of
local rules; joint_tick_local proves no part reads that coordinate. Lumpability is necessary
and sufficient for its unique update on the observed image, and the whole trace is forced to
be the readout of the part trace. Physical read-model fields/pillars remain to be realized.
The whole demand is the coarse-changing subtotal of existing local work, never a surcharge.

Born weights alone are not generically lumpable: two reference-fixing unitary records can
have identical Born matrices and different next Born matrices under the same passage. Even
independent local phases can break an interference grain. At such a grain no autonomous
persistent induced whole exists under those rules; retain the necessary phase information.
futureReadout/future_minimal characterize the smallest closed refinement for a specified
local rule. Density/projector readings are sufficient coherent alternatives, not a selected
smallest physical node record without its admitted operation family.

`DensityGrain.density_update`, `density_lumpable` and `density_iterate` prove the
pure-state density reading closes under every linear update (hence every unitary).
`column_update`/`column_lumpable` prove closure of the indexed column-projector record under
left passages; `born_from_columns` recovers the Born matrix. `passageRecord` retains product
order, not necessarily the complete word: commuting or cancelling words can coincide.
Uniqueness is on the observed image by InducedWhole.lumpable_iff_unique_update.

`NodeDensity.node` is an explicit restricted ofCoarse specialization: each supplied local
service exposes one amplitude evolving by its own unit phase, so the induced three-class
update is diagonal. `node_linked` proves WholeLinked. `fixed_reference` proves OneClassNode
when the reference phase is exactly one. This does not construct arbitrary mixing passages:
independent local qutrit updates need an equivariant assembly into the three-class space;
diagonal component selection fails even density lumpability (tools/node_density_tests.py).
No such physical assembly is selected or assumed proved.

`StationaryRealization.frozen` supplies the reference's actual clock/payload substrate;
`NodeDensity.reference_tick_fixed` and `attach_reference_linked` join it locally without
altering the host quotient. The canonical VacuumCell account still owes work against its
own intake; the frozen payload is a realization, not a derived repair inventory.
`NodeAction.density_work_by_owner` reads exactly the rho-changing subtotal of supplied
local occurrences, with no whole surcharge. Physical read-model realization, primitive
prices/clock, and demand/work identification remain inputs.
A common phase leaves rho unchanged: phase-only upkeep stays in the original local account.
ModeRecord's eigenphase demand is not automatically a ray whole's coarse-changing demand.

| Whole pillar | Density construction status |
| --- | --- |
| Capacity | Open: identify intake, reserve and local-work demand; covariance sets no line count |
| Margin | Open: identify viable set and robust registration tolerance |
| Map | Open: identify the physical target/reference and nonzero record content |
| Protocol | Open: identify drives and drift in the read model |
| Toll | Inherits a supplied positive tick after clock identification; not a derived primitive price |
| Governor | Unitarity preserves density trace/norm (`trace_preserved`); identify this with the model's feedback observable |

A fixed admitted family may have a smaller closed grain. NodeDensity.referenceGrain_lumpable
proves that a fixed-reference family closes on its reference population and complement density,
forgetting cross-block coherence. Identity/diagonal families already close on Born readings.
For a fixed update futureReadout/future_minimal give the exact
characterization. For unrestricted unitary future probes, tomography recovers rho from Born
readings, so no smaller grain preserving those readings suffices. No physical admitted family
has been selected. See tools/node_density_report.md for scope, interface table and the
nucleon/nucleus requirements.

## Scheduled generation register

NodeCarrier uses one part with a local 43-position cursor and cumulative
three-class operator. The columns describe alternative preparations.
MaximinRefresh.slotEquiv dispatches the 32 supplied net gates. Other slots
act by identity on the register. service_gate proves agreement at every
NodeLaws.serviceTime. run folds the chronological nonidentity word from
the identity. Neither deletion of identity maps nor the number of columns
is a rule for counting paid events.

The passive observation retains cursor and ordered column projectors.
closed and local_rule prove descent. node applies ofCoarse on the image
and attaches NodeLaws.reference. linked certifies the host. The stationary
account supplies no instruction or changing reference vector. A Reading,
whole trace and interface are explicit inputs. Linearity suffices here.
Unitary and one-reference laws must be checked for the supplied gates.

cursor_needed proves an exact restriction on full-product observations
of the form (clock code, column projectors). If one active gate visibly
changes one input then no two clock positions can merge. A constant code
would identify that instruction with an idle step, and 43 is prime.
This says nothing about physical storage cost or a joint compression
on a smaller reachable set.

NodeFrame.transport and unique give the only relabelling that represents
the same vector in the next supplied permutation frame. fixed and pair
recover local reference fixation and the global two-gate product.
same_axis_iff proves that carrying the zeroth component unchanged for
all inputs works exactly when the two frames name the same global axis.

NodeAction.carrier_work_by_owner classifies a paid occurrence as changing
the column record when at least one column projector moves. An occurrence
moving several columns contributes its price once. Cursor movement alone
does not count as a change to this observable. The full inventory retains
any charged clock upkeep.

## Passage action

PassageAction.scheduled evaluates CommonResponse.bookedCapacity for a
prepared column over any finite run of NodeCarrier. The pre-passage
projector ρ and supplied local gate U give Tr((1−U)ρ(1−U)†)/4.
No comparison equipment feeds a decision back into the part. Each
preparation defines a different experiment. The sum over steps is
sensitive to intermediate work even for a returning path.

For a unitary basis probe j, basis_flag gives f = (1−Re Ujj)/2.
escape proves the total Born weight outside j is 4f(1−f)−(Im Ujj)².
This yields an upper bound without a phase convention. It does not
identify a paid registration count. A fixed reference has zero flag.
The one-reference complement remains the unitary block of NodeLaws.

calendar evaluates the WeakField clock-squared reading on the constant
calendar. bilinear exhausts dimension-at-most-four fermion bilinears
under Operators' hypotheses. Neither result selects a particle field.

## Named implementation premises

The following obligations concern a physical realization or a primitive
audit. PassageAction works for supplied local operators, prices and times.
Interpreting its flag as a detector event or equating the primitive bill
with phase requires additional evidence.

- **Registered primitive inventory and ownership.** Derive each tick's typed execution word and
  refresh state from the actual update. Apply TickRegistration once within each tick; retain
  time tags across ticks. Prove that the inventory includes part/service, reference maintenance,
  record/read/erasure, interface and whole work exactly once. A service opportunity need not
  perform an operation; several steps can merge or return, and multiple distinct events can
  occur within one opportunity. Include the already-paid refresh/record baseline separately:
  a coherent mode can have no extra ray-registered event while carrying positive phase.
  Discharge the actual-inventory bijection and clock/charge equations; sum tags alone do
  not establish physical disjointness.
- **Reference booking.** Derive the primitive maintenance/read contract mapping the reference's
  carrier, Packet bank and stationary Sites wall to owned services and a quota. Work already
  booked in an active service is a reassignment, not an additional service charge. Conversely,
  prove admission and price for any reference work outside that inventory. Resource counting
  alone does not select among the allowed quotas.
- **Stream naming.** Derive the service-to-port/bank/wall map and causal input/output deadlines
  that select the order. Both best latency families still tie. A fixed census operational
  action per tick is invariant under retiming and cannot select an order by itself.
- **Workload and width.** Relate RestWorkload's classical reversals and width to the actual
  registered amplitude execution, including motion, reference and marker maintenance. Its
  workload-times-width bound does not identify K with turns or select a physical width.

### K2 Record (Reversible Encoding)

- **Receiver contract and tolerance.** Identify RingReceiver ports, requests and packet registers
  with the physical pointer/readout; prove registration tolerance and count/price read, repair
  and disposal events on the common clock. Born row weights do not fix the update's absolute
  phase or identify those operations. Relate actual pointer errors to the viable set and
  record correction; RestExecution's spatial cell Margin and scalar Map target do not by
  themselves supply detector tolerance or physical reference restoration.
- **Primitive/output identification.** Prove that the typed steps used for K are the node's
  registered transitions, including the read/reference state and any shared work; do not replace
  the physical contract with injectivity of a supplied coding map.

- Identify paid primitive occurrences, intermediate states, owners, calibrated prices and
  clock, including stationary-reference maintenance. Prove their local composition realizes
  the admitted update and identify model demand with the rho-changing subtotal in
  NodeAction.density_work_by_owner or the column subtotal in carrier_work_by_owner. A frozen reference payload supplies no repair inventory.
  A global phase is invisible to rho; identify any claimed absolute phase demand through an
  actual relative-reference readout, not by charging phase-only part upkeep again.

### Physical realization

- **Primitive prices and phase coupling.** Calibrate c for the same primitive being counted in K.
  Distinguish duration floor, expected through-leg trial price, successful-event count and
  substrate-filter weight. Do not apply a probability twice or select c from desired saturation.
  Derive an unwrapped work-debt state receiving the node's actual phase demand, the local
  discharge law, cycle links and bounded boundaries required by OperationalBilling. For
  heterogeneous accounts retain their calibrated prices in parentDemand.

- **Event transport and clock.** Derive the class-event-to-service/operator intertwiner and its
  primitive-to-walk-to-substrate clock. The node-crossing count is not a list of registered
  one-tick operations. Admit mandatory trials, port conditions and the opposite-wall restoring
  process before using a leg bill or computing its phase.

- Identify the physical implementation of NodeFrame.handoff or derive a different frame contract with
  an actual primitive word, owner, slot allocation and deadlines. Reference-preserving root repair
  is not automatically a reference-changing handoff. Book shared work once. Derive whether
  this contract breaks the two stream-naming families' tie.

## Charged packet probe

PacketCurrent.charged_entries evaluates PacketTraceForm.weakGen on the
Paper II raising generator. Each active colour diagonal and the active
lepton pair have coefficient one. The inactive blocks vanish. In fact
PacketCurrent.vacancy_invisible proves that projecting away the static
vacancy on both sides preserves every such weak generator. Dynamics
before or after the vertex could still change an external overlap.

## Phase-sensitive crossing comparisons

CrossingProbe.diagonal uses an ordinary comparison and a quarter-turn
comparison to reconstruct the complex diagonal relative to a calibrated
reference. transfer_eq gives the escaping probability. first and second
identify the isolated crossings under the respective fixed-axis hypotheses.
For chronological axes 2, 1, 0, third_column gives p, (1−p)q, (1−p)(1−q)
from transfers p and q. pair_asymmetry reduces the last two outputs to
2q−1 if the pair survives. This calculation assumes the stated order and
axes. No physical quarter-turn standard is inferred from the projectors.

## Static input leakage

`StaticLeakage.occupied_wire` specializes the occupied Schur block to
the existing DetunedWire operator with a right diagonal weight.
`column` and `gram_edge` give two candidate outputs per static input
and one term per active pair. `cycle_balance` and `not_all_small` exclude
uniformly smaller shifted entries at stationary resonance, even after
both diagonal dressings. The flip placement and rates remain inputs.
See [the leakage report](../../tools/static_leakage_report.md).

## Active and omitted addresses

`Flavor.ActiveAddress.bank_class` reads both native classes directly
from the placed channel coordinates. The active class is one step
below the omitted class for both signs and every axis. For the first
two charged rows `first_pair` separates the direct active difference
from the joint label difference. `completion` fixes the net classes
for a single active carrier plus common translations. `colour_test`
excludes a uniform bare minimal displacement at fixed colour.
See [the diagnosis](../../tools/flavor_diagnosis_report.md).

## First quark transfer

`Flavor.FirstTransfer` uses the existing weak and inverse-triality
words on omitted addresses 0 and 2. `endpoints` transports the companion
as well as the live root. The raw tags are distinct. `decoded` shows
how an output-controlled triality can return them to a common frame.
The fixed active update is lumpable and `linked` constructs the passive
whole for admitted local parts with the specified class actions.
With static inputs idle, `future_iff` requires the present and next
labels. Physical admission and the output interface remain open.
See [the transfer report](../../tools/first_transfer_report.md).

## First-transfer port

`Flavor.FirstPort.recombine` gives a common final packet for change then
stay and stay then change. `same_record_iff` and `after_consumer` test
the clean heavy writer and its inverse. `bit_visible` and `exported`
track a supplied bit through the closed ring or open exchange.
`returned_flag` distinguishes the registration ledger from a reset.
`export_order` exhibits serial templates with early, late or absent
export. `shared_bank_blocked` excludes a shared pointwise protected
destination for the diagonal companion. The physical port attachment
is open. See [the port report](../../tools/first_port_report.md).

## Persistence at the first transfer

`Flavor.FirstSelection.export_tie` isolates the unpriced part of
the record export. `free_remainder` proves that lower bounds on that
part alone cannot select a schedule. `clean_iff` characterizes clean
minima by strict admitted replacements. `return_loss` and
`flag_properties` give the inverse comparison test. Under a compulsory
amplitude load, common positive marginal price, billed return loss and
an attainable clean budget, `selected_return` forces equal saturated
amplitudes and equal residual vectors in the comparison frame. See
[the selection report](../../tools/first_selection_report.md).
