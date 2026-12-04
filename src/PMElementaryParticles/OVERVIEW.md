# PMElementaryParticles

## How EP works now

Start with symmetry labels. Catalogue the supplied carrier representation.
Filter the entries with explicit persistence conditions. State which labels
an operation conserves. Then test decay thresholds and compare with data.
An allowed label combination is not yet a persistent particle.

Physical particles must be lowest rest-phase states of conserved sectors of
the native PMAction amplitude walk. Mass is rest phase per tick. Expected
classical turns per period give its small-rate Kac reading through
`RestPhaseBridge.frame_kac_error`; coherent Born counts are different.
One line has at most pi*Delta = `capacityTerm` of principal phase per period.
The required workload and the physical generator remain open.
PMKAutomaton supplies the node model for registration, records and decay.
Its classical census is a deterministic-limit comparison.

This is a finite representation inventory, not a Wigner classification of all
substrate representations. Continuous internal groups permit other content.
Sixteen channels and the weak continuous action are named inputs in
[SCOPE](../../SCOPE.md#named-premises). No Poincare representation theorem is claimed.

## Symmetries and sources

D = proved for the stated mathematical objects. P = supplied identification
or premise. O = open transport to physical modes. A D result can use a P input.
Names below omit the library prefix when the owning library is stated.

| Symmetry or label | Lean source | Status and scope |
| --- | --- | --- |
| Lattice translations | PMKAutomaton `AlignedRootWalk.shift`, `translation_unitary`, `homogeneous_walk_commutes` | D on the common periodic domain, with homogeneous coefficients. |
| Discrete time translations | PMAction fixed `SplitUpdate` iteration; `RestPhaseBridge.exact_energy_conserved` | D for the fixed momentum-block Hamiltonian. Physical time uses `ClockScale.TickDuration` (P). |
| Clock-fixing point group | PMKAutomaton `ClockSymmetry.Gplus`, `Gpm`; `ClockSymmetryGenerators.positive_generators_exhaustive` | D for the aligned placement. Gplus fixes the clock vector; Gpm also admits reversal. |
| Spin lift | PMKAutomaton `AlignedSpinLift.projective_mul`, `generator_implements` | D projective Clifford action. Its phase cover is not a certified finite double-group irrep catalogue. |
| Finite spin restriction | `CatalogueSpin.quaternionRepresentation`, `quaternion_irreducible`, `two_copies` | D: two Q8 doublets in Spin4, irreducible also for the full positive lifted word action (`positive_word_irreducible`). The full finite character table is O. |
| Rotation sign | `Catalogue.matter_rotation`, `gauge_rotation`; `WalkSpinTransport.spin_rotation_word` | D: the word [0,2,0,2] acts as minus identity on the spin fibre and identity on vectors. Sign alone fixes parity, not spin magnitude. |
| Colour | PMConstants `ReferenceAxis.axis_stabilizer`, `PacketGaugeActions.colour` | D SU(3) stabilizer, conditional on the reserved-axis carrier premises (P). |
| Hypercharge direction | PMConstants `ReferenceAxis.bl_unique`, `CarrierRepresentation.charges_from_carriers` | D from the axis and sign rule, conditional on carrier premises (P). |
| Weak sign pair | PMConstants `CarrierActions.same_axis_iff`, `PacketGaugeActions.weak` | D sign-pair moves; continuous SU(2) is P, not derived. |
| Generation cosets | `EPSpine.generation_card`, `FootprintNoGo.generation_preserved_iff` | D three nonzero keys. Key-zero steps preserve them; nonzero glue events change them. No rarity bound follows. |

## Where each property comes from

These sources prove facts about the stated carrier and walk. A physical
particle still needs a mode admission and a vacuum reference.

| Property | Source | Lean entry points and limit |
| --- | --- | --- |
| Spin | The spacetime D4 and its graded spin lift act on Sites, independently of internal carrier axes. | KA `TypedModes.clifford_internal_zero`, `onSites_entry`, `spinLift`; EP `TypedModesBridge.internal_clifford_zero`, `reference_placement`. Existing `WalkSpinTransport.spin_rotation_word` and `CatalogueSpin.angular_casimir` retain their stated representation premises. Physical mode admission is still required. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |
| Generation | The glue key labels the sector. A key-preserving walk keeps it. | `EPSpine.generation_card`; PMKAutomaton `AlignedRootWalk.walk_preserves_generation`; `GenerationIndexBridge.table` joins carrier, omitted-class and placed-key index maps. `GenerationIndex.root_survivors` leaves two balanced root-only incidence readings, related by wall names; the full Hamiltonian with the hop mixes incidence labels. For any exact tick the two conventions pass or fail conservation together (`GenerationIndex.no_unique_tick_survivor`). These support tests admit no physical mode map. A fixed generation still allows different catalogue charges (`same_generation_different_charge`). `FixedWalk.orientation_classes` leaves exactly two convention/reference-wall classes, with opposite cyclic steps. Generic Economy nulls have support on all three incidence labels and carrier classes (`orientation_nulls`, `carrier_support`); their amplitudes depend on kappa. The physical family map and Economy-mode charge remain open. |
| Mass | The admitted rest-phase operator and its explicit carrier inputs; critical-loop lifting is a candidate next-order effect, not a selected Margin deficit. | KA `LightSpectrum.plus_characteristic`, `CarrierRatio.economy_ratio`; `NodeCarriers.reference_wall_direct_zero`, `wall_asymmetry`. The reference constrains direct exchange on its own wall, while the opposite-wall block remains free. A normalized, clocked restoring-process bridge is still required before assigning the scalar node amplitudes to physical k/K or comparing species. |
| Occupancy | The moving amplitude carries the state. The unitary walk keeps its norm. | PMKAutomaton `SpinRootFamily.walk_unitary`; PMAction `SplitUpdate.update_population`. A physical occupancy readout is still needed. Nonzero momentum alone does not prove motion (`RestReversal.zero_rates_no_transport`). |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | KA `TypedModes.onSites`, `liftInternal`; PMAction `SectorObservation`, `RegisterHamiltonian`. |

Canonical graded reversal exchanges both beta modules and outer walls
(`RestReversal.rest_reversal_both_beta`, `rest_reversal_both_outer`). Beta and gamma chirality are
not the same. The zero-phase counterexamples exclude a universal rule that
zero rest phase forces zero crossing rates (`cancellation_counterexample`,
`positive_wrapping_counterexample`).

## Catalogue

`Catalogue.Object` has matter/conjugate entries and gauge-generator directions.
The counts do not include spin states, physical polarizations or composites.
The charge column reads `Hypercharge.electric`; there is no second charge table.
Antiparticles negate Q, B and L and conjugate the colour representation.
Their inventory does not itself prove a CPT theorem.

| Matter content per generation | Channels | Q | Colour | Weak content | B, L | Source and status |
| --- | --- | --- | --- | --- | --- | --- |
| Left quark pair | 6 | +2/3, -1/3 | fundamental 3 | doublet | 1/3, 0 | D `Catalogue.class_counts`, `weak_from_wall`, `colour_from_axis`, `channelLabels`; representation P. |
| Right up | 3 | +2/3 | fundamental 3 | singlet | 1/3, 0 | D same sources; representation P. |
| Right down | 3 | -1/3 | fundamental 3 | singlet | 1/3, 0 | D same sources; representation P. |
| Left lepton pair | 2 | 0, -1 | singlet | doublet | 0, 1 | D same sources; representation P. |
| Right charged lepton | 1 | -1 | singlet | singlet | 0, 1 | D same sources; representation P. |
| Right sterile neutral | 1 | 0 | singlet | singlet | 0, 1 | D same sources; representation P; removed by the stated Map observables. |

| Inventory | Count | Certificate | Meaning |
| --- | --- | --- | --- |
| Channels per generation | 16 | `Catalogue.channels_per_generation` | Supplied representation content; not sixteen Dirac particles. |
| Generations | 3 | `Catalogue.generations` | No ordering by observed mass is derived. |
| Matter channel components | 48 | `Catalogue.matter_count` | Three copies of sixteen. |
| Matter plus conjugate components | 96 | `Catalogue.signed_matter_count` | Conjugate inventory, before Map. |
| Colour generator directions | 8 | `Catalogue.colour_direction_count`; `CatalogueGauge.colourCoordinatesEquiv` | Six off-diagonal and two traceless diagonal coordinates. |
| Weak generator directions | 3 | `CatalogueGauge.weakCoordinatesEquiv` | Two off-diagonal and one traceless diagonal coordinate. |
| Electroweak comparison directions | 4 | `Catalogue.Gauge` | W pair and two neutral mixtures. The photon/Z names need physical mode admission. |
| Gauge directions | 12 | `Catalogue.gauge_count` | 8 + 2 + 2. |
| Full finite inventory | 108 | `Catalogue.object_count` | 96 + 12, without a scalar Higgs or composites. |

`CatalogueGauge.charged_weak_grade` proves electric adjoint weights +1 and -1
for the actual weak off-diagonal generators. `colour_electric_neutral` proves
that the colour generators commute with the electric observable.
The neutral unbroken direction is supplied by the upstream reference action
(`ReferenceStabilizer.electroweak_stabilizer`, `colour_unbroken`).
These are gauge-action results, not boson persistence or polarization proofs.

### Spin column

The declared matter spin fibre restricts to two Q8 doublets. `rotation_x` and
`rotation_z` intertwine the two beta subspaces with that representation.
`little_rotation_x` and `little_rotation_z` connect these rotations to actual
clock-group words. `generator_beta` keeps the beta subspaces invariant.
`angular_casimir` gives 3/4 on the constructed Clifford rotation module,
with the angular commutators (`angular_cyclic`), consistent with j = 1/2.
`reversal_exchanges` exchanges the two beta modules under clock-line reversal.
It uses the existing linear implementer J, not a derived antiunitary physical T.
The occurrence in a physical particle is O.
`restriction_intertwines` proves the actual restrictions; `word_beta` proves
invariance and `positive_word_irreducible` proves each doublet irreducible for
the full positive lifted word action, not just Q8. `two_copies` exhausts Spin4.
The finite scalar-kernel/character table for the full double group is not proved. A minus sign for one
rotation is not a substitute for that table or for physical mode admission.
A photon has no rest frame; its physical spin column needs a massless helicity
representation. Gauge entries use the vector action (integral parity). Spin 1, removal of the
clock/scalar component and massless photon helicities need physical restriction.
The Higgs comparison row has no admitted scalar entry in this catalogue.

## Persistence filter

The canonical typed sector predicates are KA `SectorPillars`, with the generic
necessity theorem in `PersistenceMechanics.PillarNecessity`. Physical viable-set,
readout, coin/coherence, leg-price and cycle identifications remain hypotheses.
The gauge-Map screen has 90 channel/key/outer-wall labels, or 45 under the
additional vacuum lock; these counts suppress spin polarization and are not a
physical survivor census. The locked screen still has 36 colour components.
`count_not_forced` proves there is no unique full six-predicate count yet.
The receiver-only PMChecks pillar predicates and their private toy enumeration
are deleted. No record-bit receiver reading is used to identify particles.

| Filter | Certificate or input | Output | Limit |
| --- | --- | --- | --- |
| Matter Map | `Catalogue.map_observable_iff`; `PMConstants.ProgramClasses.invisible_iff` | 45 matter components, or 90 with conjugates (`visible_matter_count`, `visible_signed_count`). | Removes only class 4 under these observables. It does not exclude neutral gauge particles. |
| Isolated colour | P `Catalogue.IsolatedColourPremise`, recorded once in SCOPE | 18 signed matter components and 4 electroweak directions (`isolated_counts`); total 22 (`isolated_total`). | `SectorPillars.coloured_exclusion_needs_input` leaves confinement to a physical Margin/coherence/Toll/cycle law. Quark/gluon components remain available inside composite systems. |
| Both conditions | `Catalogue.persistent_subset` | Any persistent entry satisfying these hypotheses is in `isolatedCandidates`. | Membership is necessary, not a recurrence certificate or proof of stability. |

The 18 matter components are six per generation: charged-lepton left/right
and one visible neutrino, with their conjugates. They are not eighteen species.
`EPSpine.programs_card = 15` instead counts five visible classes times three
generations. Its supplied-request witnesses do not select particles or masses.

## Conservation and stability

| Quantity | Exact certificate | What remains open |
| --- | --- | --- |
| Generation | `EPSpine.step_keeps_generation`, `FootprintNoGo.generation_preserved_iff`; PMKAutomaton `AlignedRootWalk.walk_preserves_generation` | Exact on aligned key-zero root walks. Glue events change it. No theorem makes those events rare or gives a lifetime. |
| Electric Q | `WalkCharge.free_links`, `wall_charge_iff`; `CatalogueGauge.charged_weak_grade`, `colour_electric_neutral` | Free payload conservation is D. Joint charged-vertex conservation needs the compensating boson and admitted current. |
| B | PMConstants `BaryonNumber.baryon_flipWeak`, `baryon_permuteColour`, `totalB_perm` | D for these operations. `totalB_perm` explicitly assumes pointwise B invariance; reversibility alone is insufficient. |
| L | `CatalogueSelection.lepton_flipWeak`, `lepton_permuteColour` | D for these operations. An exact interacting L law and physical neutrino assignment are O. |
| Colour representation | PMConstants colour action and reference stabilizer | Representation data D/P; joint singlet contractions and confinement O. A colour index is not an additive conserved number. |
| Energy | PMAction `RestPhaseBridge.exact_energy_conserved` | D for the stated time-independent momentum block. A common many-body energy and interaction thresholds are O. |
| Fermion parity | Explicit condition in `CatalogueSelection.Allowed` | P as a selection profile until transported to every admitted interaction; not inferred from a rotation sign alone. |

For an energy assignment E, `CatalogueSelection.stableCandidates E` is the
conditional stable set. `ThresholdStable` tests **all destructive final lists**,
not just lighter single-particle entries. `threshold_forbids_decay` proves that
this threshold plus an energy-conserving decay inequality forbids destruction.
An exact sector's lowest one-particle energy alone is not enough if a lower
many-particle state is allowed. `single_sector_minimum_insufficient` proves
this failure with a rational toy energy and a neutrino plus W-minus final list.
Neutral label tests also permit the empty final list; vacuum admission and
momentum conservation must be checked before declaring a photon stable.
Passing the persistence filter is also not enough.

With observed charged-lepton ordering, the electron/positron multiplet is the
natural charged-sector threshold candidate. This still needs positive energies,
physical multiplet admission and all final-state thresholds. The muon and tau
have label-allowed lower leptonic final states. The photon is a zero-energy
candidate only after a massless transverse mode is admitted. Neutrino flavour
labels do not specify mass eigenstates or a stable-neutrino set. Proton
stability is a composite-sector question outside this EP inventory.
No long-lived set follows from generation conservation: the amount of breaking
is unknown. `longLivedCandidates hazard maximumRate` makes the additional rate
input explicit. Under the observed ordering, the supplied muon/tau lifetime
adapters describe unstable leptons; their rates are not predictions of this catalogue.
For observed comparisons see the [PDG lepton summary](https://pdg.lbl.gov/2025/tables/rpp2025-sum-leptons.pdf).

## Label selection rules

`CatalogueSelection.Allowed` tests total Q, B, L and fermion parity.
It is a necessary-label profile, conditional on those joint conservation laws.
Spin and colour tensor contractions remain open; fermion parity tests only
the central rotation sign. It proves no vertex or rate. `allowedFinals n parent` is finite for each stated
arity; `mem_allowedFinals` proves its exact membership rule for every entry.
There is no finite complete decay list without an arity/energy cutoff:
`neutral_radiation_unbounded` permits any number of extra photons.

| Parent | Label-permitted template | Certificate or test | Further physical tests |
| --- | --- | --- | --- |
| Any charged lepton g | lepton h + neutrino g + antineutrino h | D `leptonic_template`, for all keys g,h. | Mass threshold, generation/flavour mapping, nonzero weak vertex. |
| Any charged lepton g | lepton h + photon | D `radiative_template`, including different keys. | [Current/mixing suppression is open in PMFlavor](../PMFlavor/TODO.md#radiative-flavour-change). |
| Neutral electroweak direction | charged lepton + its conjugate | D `neutral_pair`. | Threshold and physical neutral-mode/vertex admission. |
| Neutrino or antineutrino | neutral radiation plus same-sign lepton-number inventory | D test `Allowed`; no physical branch selected. | Mass eigenbasis, flavour rules and interaction. |
| W pair | final inventory with Q = +1 or -1, B = L = 0, even fermion parity | D `charged_gauge_labels`; `allowedFinals`. | Weak vertex, colour contraction and threshold. |
| Quark or antiquark component | same net Q/B/L plus radiation or compensated weak daughters | D `allowedFinals` test for every component. | Composite embedding and confinement; not an isolated-particle decay claim. |
| Gluon component | Q = B = L = 0 and even parity | D `allowedFinals` test. | Colour tensor contraction, nonzero vertex, composite state. |

## Comparison columns

Every cell carries D, P or O. Physical names and ordered generation names are
comparison labels (P), not a spectrum identification. G1/G2/G3 below denote
observed families only; the map to the three glue keys is O.
Q uses D `Catalogue.channelLabels` (Q); colour uses D `colour_from_axis` (C),
conditional on carrier premises. Multiplicities use D `class_counts` (M).
S denotes the constructed spin fibre: D half-integral sign and Casimir 3/4;
physical j=1/2 assignment is O. V denotes D vector integral parity; physical
spin 1/polarizations are O. H denotes the comparison Higgs scalar, still O.
T denotes O physical thresholds (`ThresholdStable`); A denotes the D label-only
selection predicate (`Allowed`). Lμ/Lτ link existing e8p lifetime rows below.
Every mass cell is O: see [PMAction workload and spectra](../PMAction/TODO.md#amplitude-spectrum-links).

| SM comparison particle (P) | Charge | Spin | Colour | Generation | Multiplicity | Stability class | Allowed decays | Lifetime | Mass |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| electron | D Q: -1 | D S; O 1/2 mode | D C: 1 | P G1; O key | D M: L/R = 2 | O T; observed stable within bounds | D A; destruction threshold O | O no e8p row | O walk |
| muon | D Q: -1 | D S; O 1/2 mode | D C: 1 | P G2; O key | D M: 2 | O T; observed unstable | D `leptonic_template`, `radiative_template`; vertex O | P/D Lμ | O walk |
| tau | D Q: -1 | D S; O 1/2 mode | D C: 1 | P G3; O key | D M: 2 | O T; observed unstable | D same templates; vertex O | P/D Lτ | O walk |
| electron neutrino | D Q: 0 | D S; O helicity | D C: 1 | P G1; O eigenbasis/key | D M: 1 visible | O T, mass-eigenstate lifetime open | D A; vertex O | O no row | O walk |
| muon neutrino | D Q: 0 | D S; O helicity | D C: 1 | P G2; O eigenbasis/key | D M: 1 visible | O T | D A; vertex O | O no row | O walk |
| tau neutrino | D Q: 0 | D S; O helicity | D C: 1 | P G3; O eigenbasis/key | D M: 1 visible | O T | D A; vertex O | O no row | O walk |
| up | D Q: +2/3 | D S; O 1/2 mode | D C: 3 | P G1; O key | D M: 3 colours x L/R = 6 | P isolated colour excluded | D A; composite admission O | O no isolated row | O confined spectrum |
| charm | D Q: +2/3 | D S; O 1/2 mode | D C: 3 | P G2; O key | D M: 6 | P colour excluded | D A; composite admission O | O no isolated row | O confined spectrum |
| top | D Q: +2/3 | D S; O 1/2 mode | D C: 3 | P G3; O key | D M: 6 | P colour excluded; physical width O | D A; weak vertex O | O no row | O interacting spectrum |
| down | D Q: -1/3 | D S; O 1/2 mode | D C: 3 | P G1; O key | D M: 6 | P colour excluded | D A; composite admission O | O no isolated row | O confined spectrum |
| strange | D Q: -1/3 | D S; O 1/2 mode | D C: 3 | P G2; O key | D M: 6 | P colour excluded | D A; composite admission O | O no isolated row | O confined spectrum |
| bottom | D Q: -1/3 | D S; O 1/2 mode | D C: 3 | P G3; O key | D M: 6 | P colour excluded | D A; composite admission O | O no isolated row | O confined spectrum |
| photon | D neutral `gaugeLabels` | D V; O helicities | D 1 `colourRep` | D no generation field | D 1 direction; polarizations O | O T; observed stable comparison | D A; threshold/vertex O | O no row | O massless-mode identification |
| W+ / W- | D +/-1 `charged_weak_grade` | D V; O polarizations | D 1 `colourRep` | D no generation field | D 2 directions | O T; observed unstable comparison | D A; charged vertex O | O no lifetime row | O walk |
| Z | D 0 `gaugeLabels` | D V; O polarizations | D 1 `colourRep` | D no generation field | D 1 direction | O T; observed unstable comparison | D `neutral_pair`; vertex O | O no lifetime row | O walk |
| gluon multiplet | D 0 `colour_electric_neutral` | D V; O polarizations | D 8 adjoint coordinates | D no generation field | D 8 `colourCoordinatesEquiv` | P isolated colour excluded | D A; colour contraction O | O no isolated row | O interacting spectrum |
| Higgs comparison | O scalar-mode charge bridge | O H: scalar admission | O scalar admission | O not in catalogue | O physical scalar mode | O T; unstable comparison | O scalar-mode/vertex bridge | O no lifetime row | O spectrum; existing constant label separate |

Conjugate matter rows negate Q/B/L and carry the conjugate colour representation
(`Catalogue.conjugateLabels`). These rows do not add separate spin multiplicities.
The sterile neutral singlet is in the supplied inventory and is excluded by
this Map profile, not by a theorem about sterile-neutrino experiments.
The gluon eight is an adjoint generator basis, not eight colour-singlet particles.
The photon, Z and W names label the gauge directions for comparison; generator
counting is not an interacting particle-spectrum result.

Lμ is [e8p `muon_lifetime_s`](../../tools/e8p/E8PConstants/Catalog.lean), an inclusive
QED comparison using the declared mass ledger and supplied theory corrections.
Lτ is `tau_lifetime_fs` / `tau_lifetime_e8_natural` in that same catalogue.
The tau rows take a supplied electronic branch; the corrected scaled row also
takes the measured muon time. They are conditional, not independent spectrum
predictions. No e8p data or row changes are made here. Composite lifetime rows
(neutron, pion, kaon) belong to PMHadrons and are outside this elementary inventory.

## Dynamics and masses

| Result | Certificate | Open physical link |
| --- | --- | --- |
| Unitary aligned factors and tick | PMKAutomaton `AlignedRootWalk.walk_unitary`; `SpinRootFamily.full_family` | Physical seed matrices, rates, on-site coin and factor-order covariance. |
| Three orbit coefficient family | `SpinRootFamily`, `AlignedRootWalk.same_orbit_iff` | Six forward, six backward, twelve silent roots do not fix a turn angle. |
| Spin covariance | `AlignedSpinLift.generator_implements`, `projective_mul`; `WalkSpinTransport.fixed_root_resolved` | Mode admission, full finite irrep catalogue, physical reference restriction. |
| Rest phase and capacity | PMAction `TwoStreamDispersion`, `AlignedRestPhase.relative_eigenphase`; `LineCapacity.cell_pillars` | Lowest physical sector energy and its vacuum reference; comparison targets alone select none. |
| Classical turn bridge | PMAction `RestPhaseBridge.classical_turns`, `frame_kac_error`; `AlignedRestPhase.half_gap_error`, `half_gap_match` | A small-rate classical reading, not equality to coherent Born flip counts. |
| Generation geometry | `TrialityWalk.key_index_table`, `reference_ray_fixes_generations` | Clock key (0,1), reference key (1,0), neither (1,1) are distinct. Observed family map O. |
| Conditional equal spectra | `AlignedRootWalk.homogeneous_sector_charpoly`; `TrialityWalk.typedWilson`, `typedLinks` | Common homogeneous coefficients, coin and periodic domain imply equal spectra. Geometry forces neither common inputs nor different inputs. |
| Generator selection | PMAction `GeneratorSelection.actual_rate_freedom`, `GeneratorConstraints` | Required workload per sector and operational action rate (9df4480). Flat economy does not select them. |
| Koide constraint | `KoideSelection.koide_of_selected_average`, `koide_of_selected_worst` | Q = 2/3 under the named `GenerationRecord` premise and selected uniform law, with nonzero total amplitude and positive breaking norm. A constraint for later lepton masses; the substrate record and mass identification remain open. |
| Declared mass comparisons | PMSubstrate `SpeciesFootprints`; EP `LeptonMasses`, `QuarkMasses`, `TierLedger` | Premise-based ledgers remain comparison targets, not sector spectra or input to this catalogue. |

The 4f782e0 degeneracy audit finds no **forced** generation dependence and no
unconditional forced degeneracy. It proves equality under the common-input
hypotheses above. The required-workload question on the assembled walk remains
the mass-column blocker. No mass comparison is used to fill a catalogue label.

## Legacy mass ledgers (to be replaced)

These modules remain in use. Their formulas and accounting do not select
physical sector spectra. The table lists direct importers found with `grep`
in `src` and `tools`; imports through library roots also reach downstream users.

| Module | What it defines | Downstream importers |
| --- | --- | --- |
| `PMElementaryParticles.TierLedger` | Declared protocol tier sets and per-tier mass/decay status. | `PMElementaryParticles`, `PMElementaryParticles.ChannelStatusLedger`, `PMElementaryParticles.GluedExcursions`, `PMHadrons.CompositeStates` |
| `PMElementaryParticles.LeptonMasses` | Charged-lepton legacy formulas and feedback identities. Muon F2 term test (`MuonPillars`) stops at currency/occupation gaps and the negative Map sign; muon remains declared, not derived. | `PMAtoms.SpectralMeasure`, `PMElementaryParticles`, `PMElementaryParticles.LeptonLifetime`, `PMElementaryParticles.LineCapacity`, `PMElementaryParticles.MuonLifetime`, `PMElementaryParticles.MuonPillars`, `PMElementaryParticles.TauBranching`, `PMElementaryParticles.TauE8`, `PMElementaryParticles.TauLifetime`, `PMElementaryParticles.Values`, `PMHadrons.CompositePhaseSpace`, `PMHadrons.KaonWidth`, `PMHadrons.Particle`, `PMHadrons.PionWidth`, `PMHadrons.SpinFlavour` |
| `PMElementaryParticles.QuarkMasses` | Quark mass formulas and named tier costs in electron units. | `PMAtoms.ShellGaps`, `PMElementaryParticles`, `PMElementaryParticles.CarrierSpecies`, `PMElementaryParticles.Values`, `PMHadrons.MesonMasses` |
| `PMElementaryParticles.MassScaling` | Contact-width dimensions and fifth-power mass scaling. | `PMElementaryParticles`, `PMElementaryParticles.MuonRate`, `PMElementaryParticles.SubstrateBridge`, `PMElementaryParticles.WeakMatching` |
| `PMSubstrate.SpeciesFootprints` | Shared declared lepton and quark occupancy footprints. | `PMConstants.StrongRunning`, `PMElementaryParticles.LeptonMasses`, `PMElementaryParticles.LineCapacity`, `PMElementaryParticles.NoGo`, `PMElementaryParticles.QuarkMasses`, `PMElementaryParticles.SpacetimeProgram`, `PMElementaryParticles.Values`, `PMSubstrate` |
| `PMElementaryParticles.MuonLifetime` | Continuum muon width and inverse lifetime using the declared mass ledger. | `PMElementaryParticles`, `PMElementaryParticles.LeptonLifetime`, `PMElementaryParticles.PhysicalUnits`, `PMElementaryParticles.SubstrateTransition`, `PMElementaryParticles.TauE8`, `PMElementaryParticles.Values`, `PMHadrons.BetaCalibration`, `PMHadrons.KaonWidth`, `PMHadrons.PionWidth` |

## Generation geometry: retained results

| Module | What it proves | Limit |
| --- | --- | --- |
| `FootprintNoGo` | The label- and generation-preserving single root set is the same 24 spacetime roots in every generation. | Does not force period-by-period vacuum contact. |
| `GluedExcursions` | Finite two-root return sets, spacetime displacements and clock readings. | Does not admit a native interaction or set a rate. |
| `GenerationOrbits` | Slice-generator actions fix glue keys. | These generators alone do not answer the full Closure question. |
| `FullGenerationOrbits` | Full raw clock group exchanges a pair; class-respecting placed-channel subgroup has trivial generation action. | Physical cost invariance is conditional on its actual symmetry. |
| PMKAutomaton `ClockSymmetry`, `ClockSymmetryGenerators` | Intrinsic stabilizers, exhaustive generators, induced glue action. | Full 43-state reading is additional data to the clock-root stabilizer. |
| `TrialityWalk` | Clock/reference breaker classes; separate-factor coefficient placement and class-support/index transport. | A reference-ray condition fixes all keys; no forced mu/tau map or turn law. |

## Decay interfaces and premises

| Topic | Existing modules | What is supplied or open |
| --- | --- | --- |
| Survival / mean life | `DecayLaw`, `Survival`, `MeanLife`; shared `PersistenceMechanics.Rates` | Hazard premises, positive rate; stable zero rate is not assigned lifetime zero. |
| Finite channels / measure | `RateModel`, `BetaLattice`, `LeptonLattice`, `PhaseSpace`, `PolarMeasure` | Physical support, normalization and external-state admission. |
| Weak widths | `MuonRate.muon_rate`, `MassiveWidth.closed_width`, `WExchangeRate`, `VATrace` | Contact/current/flux identification and radiative corrections. |
| Lifetime adapters | `PhysicalUnits`, `MuonLifetimeCorrected`, `MuonLifetimeHigherOrder`, `TauLifetimeCorrected`, `TauE8` | Declared ledger masses, units and labelled supplied coefficients/branch inputs. |
| Node records / renewal | `ReversalEvents`, `ReversalFootprint`, `ProgramWitness`, `IsolatedReceiverTrace`; machine `BoundaryErasure`, `JointSuccessorConstraints` | Conditional execution interfaces; these do not select native particle masses. |
| Premises | [SCOPE](../../SCOPE.md#named-premises) | Carrier content, weak SU(2), Closure, units, physical species readout, hazard inputs and conditional isolated-colour filter. |

Measured references stay in `tools/e8p/E8PConstants/Experimental.lean`.
Working details stay in Lean module docstrings. PMAction owns the generator;
PMKAutomaton owns node registration and renewal; EP owns mode identification,
comparison and physical decay readouts. A catalogue is the interface between
the symmetry facts and those later dynamical results.

## Tried and retired

Each hash identifies the relevant pre-retirement tree or result. Git retains
the former constructions and notes. `NoGo` keeps counterexamples that constrain later work.
Retired approaches are not open tasks.

| Approach | Why retired | Closing result or limit | Git hash |
| --- | --- | --- | --- |
| Derive ledgers by nested fermion levels and a muon parent | Counts, parent periods and promotion workloads were not derived. Ledger identities did not construct persistent systems. | `NoGo.phase_measure_not_event_count`, `unit_is_not_declared_quark_footprint`. | `9fbdf9d` |
| Infer six elementary charges from six pillar names | Pillar predicates do not assign six prices. Equal values do not identify resource ownership. | `NoGo.ring_pillars_do_not_force_six_prices`, `price_support_not_determined_by_value`. | `9fbdf9d` |
| Price full-record maintenance by a chosen Hamming code | An equally short reversible code changes the distance. | `NoGo.encoding_changes_distance`. | `9fbdf9d` |
| Force a fresh generation contact from period-end readability | A retained request can preload the generation. Identical observations cannot decode different initial identities. | `NoGo.preloaded_strong_family`, `no_reader_equal_initial_states`. | `9fbdf9d` |
| Minimize supplied flat ring programs to obtain particle masses | Supplied requests permit unit witnesses in every generation; they do not select native firing. A one-reversal window is not a closed cycle. | `NoGo.quiet_program_cost`, `NoGo.one_site_not_closed`. | `9fbdf9d` |
| Require occupied-background renewal before defining mass | Gross restoration is a decay/resource question. Net occupancy does not determine it. | `JointSuccessorConstraints.positive_matched_flows`, `net_debit_independent`; `BoundaryErasure.cycleErased`. | `9fbdf9d` |
| Classical autonomous-rule particle census | The Boolean receiver does not select the substrate amplitude generator. Full-cycle parity also excludes one turn per return. | `PMKAutomaton.ClassicalLimit.closed_cycle_even`, `NoGo.one_site_not_closed`; PMAction `RestPhaseBridge.exact_energy_conserved`. | `9df4480` |
| Stored per-site particle clock | Supplied clock copies were not derived from the native walk. The conditional 86-tick cycle is a comparison result only. | `PMKAutomaton.NoGo.Reader.no_packet_reader`, `no_receiver_field_reader`; `ClassicalLimit.SingleGate.unit_cycle`. | `9df4480` |
| Serialized carrier schedule as particle dynamics | Sector directions do not select native root events or a fixed full-symmetry serial word. | `PMKAutomaton.NoGo.CarrierDirections.no_integral_direction`, `SerialFrame.no_fixed_equivariant_frame`. | `9df4480` |
| Triality vector plus an equivalent spinor pair | Keeping both clock and reference rays fixes all three generation keys. Equal native readouts still do not select sector inputs. | `TrialityWalk.reference_ray_fixes_generations`; the former odd-readout certificates belong to the cited historical tree. | `b2f73e0` |
| Flat generator cost minimization as a particle law | Selection requires the native workload and action. The classical turn account alone selects zero, or has no positive minimum. | PMAction `GeneratorSelection.unique_classical_minimum`, `positive_no_minimum`; scaling ties require an explicit invariant-cost hypothesis. | `9df4480` |

## Per-type light spectrum

| Test | Checked result | Lean source and limits |
| --- | --- | --- |
| Forward spectrum | Zero lightest mass. The two remaining masses have product k^4 t^2 (t^4+t^2+1) and squared sum k^4 (t^8+2t^6+2t^2+1). | KA `LightSpectrum.scaled_invariants`, `plus_masses`, `plus_characteristic`, `plus_spectrum`; existing PMAction `DetunedWire.detunedWireOperator`. |
| Phase and root branch | Carrier phases and cube-root branches do not change the squared spectrum. | `phase_independent`, `cube_root_norm`. Equal carrier norms, swap/exchange order and Economy resonance are stated hypotheses; no reality premise is needed. |
| Forward bounds | For t >= 2, m2/|delta|^2 lies in [1,1+1/t^2]. The error of m3/|delta|^2 from t^2+1 lies in [-1/t^2,0]. Both errors vanish. | `plus_bounds`, `plus_small_limit`, `plus_large_error_limit`. |
| Same-order reverse | The proposed exact m3=|delta|^2(t^4+1/2) is false. The exact spectrum has trace k^4(t^12+t^8+2t^2+2) and product of squared masses k^8(t^14+2t^12+2t^10+t^8+t^4+t^2+1). | `reversed_exact_counterexample`, `reverse_characteristic`, `reverse_masses`. The t=2 witness satisfies resonance. |
| Hierarchy | The forward mass ratio grows as t^2; the same-order reverse ratio grows as t^5. In reverse, m2*t/|delta|^2 and m3/(|delta|^2*t^4) tend to one. | `reverse_bounds`, `reverse_small_limit`, `reverse_large_limit`, `hierarchy_laws`. Whole-word transpose is a different operation. |
| Conditional universality | With one supplied flip, forward types have second masses within the stated bounds of the same |delta|^2. | `SpeciesBlindFlip`, `conditional_universality`. `SharedFlip` shows that type/charge conservation does not supply this premise. |

The first-order spectrum still needs its physical mode map (`SameIncidence`),
coherent stationary pricing contract, carrier symmetry and per-type orientation.
Crossing normalization must be held fixed for a common physical mass conversion.

Forward t and 1/t have the same delta-normalized invariant pair (`LightSpectrum.reciprocal_normalized_invariants`). A large-t ratio fit does not select a carrier-ratio branch.

## Flip schedules priced by reads

| Question | Result | Lean entry point and contract |
| --- | --- | --- |
| Read price | An occurring read has positive price with positive occurrence probability and unit toll. No rate is set here. | KA `FlipReadPricing.positive_read_price`; PMAction `PersistenceSelection.event_price_pos`. The same execution-count rule underlies PMConstants `VevEntry.economy_one_insertion`. |
| Shared implementation | An accessible shared schedule is strictly cheaper than a nonempty conditioned-read schedule when their non-read bill is the same. | `shared_strictly_cheaper`. A zero-event schedule has no strict read saving. The internal read execution is a pricing contract, not inferred from a diagonal operator. |
| Exact conditioned types | For the exact target spectra and a supplied shared flip, the minimum reads each incompatible type-event once and reads no compatible type-event. | `LightSpectrum.Compatible`, `spectrumRequired`, `type_spectrum_selection`. Requires independent replacement/admission of the same-spectrum implementations and a common non-read bill. |
| Economy | Positive survival hazard selects exactly that read minimum. | `persistence_selects_reads`; reuse `RefreshSchedule.strict_if_extra` and `PersistenceSelection.survival_strictAnti`. |
| Limits | Positive read price alone does not order different non-read bills. | `total_cost_threshold`, `other_cost_counterexample`. Spectrum feasibility, carriers, event slots and other costs remain inputs. |
| Colour | Controls must have equal weights along each colour orbit. This does not force a common lepton/colour or up/down flip. | `colour_control_iff`, reusing PMConstants `ColourWallCrossing.weighted_equivariant_iff`. |

The conjugate up-type link (`SectorLinks.standard_links`) may require a different
flip or orientation. This is an open event-law question, not a conclusion of the
read-count selection theorem.

## Light-spectrum comparison interface

| Interface | Content | Scope |
| --- | --- | --- |
| KA `Values.lightPlusTraceQ`, `lightPlusProductQ`, `lightReverseTraceQ`, `lightReverseProductSqQ` | Exact rational evaluations of the proved invariant formulas. `light_invariants_degree` certifies their interpolation degree. | No fitted ratio or measured input is in these values. |
| [light-spectrum inverse diagnostic](../../tools/diagnostics/light_spectrum/LightSpectrumComparison.md) | Per-type inverse ratios, both orientations, reciprocal forward branches and the conditional shared-flip comparison. | Comparison only. Cross-sector interpretation needs common scale, scheme, mass conversion and crossing normalization. Carrier ratios and per-type orientation remain open. |

## Carrier ratio and reference accounts

KA `CarrierRatio.economy_ratio` gives t cubed equal to the heavy/small carrier
magnitude ratio; `economy_real_ratio` gives K/k under nonnegative-real K. The
forward ratio has reciprocal branches (`reciprocal_spectrum_ratio`). The reversed
operator does not share this identity (`reverse_reciprocal_invariants_differ`).
The [KA inventory](../PMKAutomaton/OVERVIEW.md#carrier-ratio-what-the-tree-supplies)
lists supplied amplitudes, coordinate counts, and boundary-conditioned admittances.
None selects the physical carrier ratio without a class/wall-resolved event and
clock map. Koide still needs its named GenerationRecord premise.

## Physical Map check

KA `ColourMap.PhysicalMap` is the generic corrected-record requirement, separate
from `SectorPillars.Map`'s gauge screen. `no_signal_not_persistent` proves failure
for an admitted positive drift with zero correction. The reference stabilizer
does not force all readouts to be colour-blind (`stabilizer_not_readout_blind`);
`ColourRegister.readout_colour_free` concerns A tensor 1 at fixed colour norm.
Gauge fluctuations and transport do not yet supply the typed record evolution,
allowed corrections and viable tolerance. Thus the isolated-colour premise and
the survivor table above are retained. No nine-label physical count is proved.

## Six-pillar presence audit

The `DecayLaw` module does not yet instantiate
`PersistenceMechanics.PillarNecessity.Model` with its own dynamics. Named ledger terms,
rate factors and routing constraints do not establish the six lifetime
mechanisms. See [TODO](TODO.md#six-pillar-necessity-execution-bridges-still-open)
for the mechanism missing in each system. No numerical definition changes.

## Operational light-mode Margin and Toll

`SectorStability.CheaperGaps` is the set of positive energy releases to
label-allowed destructive final lists. `Margin` certifies its least element
when one exists; an empty set means no cheaper final, and is not assigned a
fabricated zero gap. This matches the operational energy-release reading in
PMHadrons PILLARS, independently of the generic corrected-record radius.

| Mode | Stability statement | Hypotheses / Toll link |
| --- | --- | --- |
| Lightest charged lepton | No strictly cheaper final at the first-order zero mode (`lightest_stable`). A positive mass instead needs an all-final threshold. | Named `ModeIdentification` and nonnegative final energies. `threshold_no_cheaper` reuses `CatalogueSelection.ThresholdStable` / `threshold_forbids_decay` when that stronger threshold is supplied. Single-particle ordering alone does not prove many-body stability. |
| Second charged lepton | A cheaper charge-conserving final exists (`heavy_positive_gaps`); any attained nearest gap is positive (`margin_positive`). | A weak final also needs its neutrino threshold (`charged_current_gap`). Only-charged-current decay is the named `ChargedCurrentOnly` operator hypothesis. `muon_lifetime_link` requires equality to the existing muon width; no new spectrum/legacy-width equality is assumed. |
| Third charged lepton | Same positive-gap conclusion and channel qualification. | `tau_rate_link` reuses `TauLifetime.rate_ratio` for supplied mode energies. `tau_lifetime_link` uses an explicit total-rate calibration; total lifetime retains electronic branching and input-time premises (`tau_lifetime_tree`); no branching or rate is obtained from the gap. |
| Lightest neutrino | No strictly cheaper final at the first-order zero mode (`lightest_stable`). | Mode identification and nonnegative final energies. A lifted first mass needs an admitted all-final threshold. |

`forward_strict_order` derives the two nonzero forward modes' strict ordering
for k>0 and t>=2 from the existing closed forms; degenerate parameter choices
are excluded explicitly.

Q/B/L conservation is precisely the `CatalogueSelection.Allowed` test.
`radiative_cheaper` is an explicit obstruction to deriving charged-current
exclusivity from those labels: a heavier charged lepton plus a lighter one and
photon passes the label/energy tests. This does not assert a physical radiative
vertex; excluding it requires dynamics. `Toll` records the admitted
DecayChannel hazard, positive rate and supplied slow-rate ceiling, with
`DecayLaw` supplying the exponential survival reading. A nearest cheaper gap
and a physical slow channel are not inferred from an ordering alone.

## Critical zero-mode lifting

PMAction `CriticalLoop` owns the loop calculation. EP `CriticalSpectrum` only
adapts its coefficient to KA's existing critical forward singular energies.
`coefficient_matches` proves c(t)=t^6/(m2^2*m3) at unit small-carrier scale;
`coefficient_four` certifies 0.05820<c(4)<0.05821. This is a coefficient
identity, not a full proof of the perturbed physical mass law. The finite
quadratic estimate requires the heavy-denominator variation hypothesis in
`conditional_ratio_error_bound`; deriving it for the admitted complex operator
remains open. Event-mass ratios also need the common principal-branch reading.
`product_coefficient_four_lt_one` and `unit_product_limit_four_impossible` rule out treating the determinant's
fixed-t product coefficient as exactly one at t=4.

A determinant zero is not itself a non-viable particle state. The generic
positive-Margin counterexample prevents deriving a required eps>0 from
criticality alone. The energy-stability result above likewise retains a
first-order zero mode under nonnegative final energies. The electron-unit fork
therefore remains: an admitted next-order deficit effect could supply the
first-generation phase, but its physical law and calibration are unproved.

## Muon first: F2 pillar test

`MuonPillars` tests the legacy target term by term. It derives no occupied muon
footprint and changes no value. PMConstants `CarrierDirectionRegister` supplies
the single canonical direction register; its physical occupation remains an
admission. The target is never used as a physical premise.

| Step / target | Proved fact | Remaining reading or failure |
| --- | --- | --- |
| Capacity sigma*Delta | `occupied_register_count`: whole-register occupation has sigma labels. `width_one_classical`: the sharp width-one workload is Delta turns. `capacity_if_unit_tick_phase`: one radian per tick on each of sigma independent lines would sum to sigma*Delta events. | No muon occupation/independent-line state is selected. Classical turns are not phase events. `width_one_phase_events` gives pi*Delta for the quantum width-one fundamental mode; all sigma such lines give sigma*pi*Delta (`width_one_register_events`). Hence the requested saturation-to-currency step is not derived. |
| Protocol -2*pi | `full_phase_turn_events` prices a supplied uniformly distributed U(1) phase winding at 2*pi events. `regulator_sign` reuses NetCost removal. | No theorem selects one winding per refresh or a transition set removed by it. A spatial spin-half 2*pi turn gives pi phase events under the same cadence (`spatial_spin_turn_events`, `spatial_turn_is_not_two_pi_events`); `CarrierStatistics.two_pi_rotation` gives -1, not a paid 2*pi phase. |
| Map -chi | `map_provision_conflict`: no nonnegative provisioning count gives -chi. `legacy_map_is_credit`: the footprint explicitly sets map=-1. `positive_map_shift` certifies that positive provisioning instead shifts the target by 2*chi. | Provision-only conflict. LedgerSigns allows baseline-relative sharing/removal credits, but no physical muon overlap or removed-transition mechanism supplies this credit. |
| Toll/Margin alpha(chi+sigma)/(1-alpha) | `feedback_fixed_iff`: unique fixed point of x=(chi+sigma)*alpha+alpha*x. `calibrated_feedback_seed`: the admitted calibrated through-leg services have the existing SectorToll alpha price. `boundary_direction_labels` counts chi+sigma labels. | Identifying those labels with mandatory leak events, fixing the number of legs and admitting the recursive return schedule are readings. Scalar label count and feedback algebra do not select that execution. |
| Assembly | Nonnegative Map provisioning cannot supply this credit; a sharing/removal baseline has not been constructed. | STOP: no derived muon footprint; retain the declared legacy status. This is not a theorem that its arithmetic value is false. |
| Point-tier check | `point_register_count` is one. `point_unit_definition` retains cost(oneEvent)=1. | A label is not an event. Extending the same per-line tick sweep gives Delta, not one (`point_sweep_not_one`). A point-specific phase/primitive execution and electron calibration remain missing. |

For the feedback alpha is the calibrated THROUGH-event price at unit toll;
it is not a Hamiltonian carrier amplitude. The chi boundary labels plus sigma
direction labels are only a possible leak index set, not a derived set of
seven distinct compulsory events. Sigma already includes boundary directions,
so physical non-overlap and the additive leak decomposition also need proof. No leak rate or residual is fitted to the target.
The existing multi-line arithmetic permits F2, but this test does not derive
the muon or eliminate its named occupation, phase, regulator and leak inputs.

## One grammar for the nine legacy ledgers

`PMSubstrate.SpeciesFootprints.Grammar` uses the baseline-relative rule in
`PersistenceMechanics.LedgerSigns`. Every primitive magnitude is nonnegative
(`magnitudes_nonnegative`); provisions and leaks add, shared and coordination
savings subtract. A pillar name alone does not select a role or sign.
`baselineName` names each declared leading-region reference. `baseline_form`
proves the common grammar, and `values_unchanged` preserves all nine values exactly.
These are annotations of declared ledgers, not executions selecting those ledgers.

The table gives proposed physical readings. “No” means that the generic rule
does not identify the physical pillar, role or baseline. The displayed sign
follows conditionally from the proposed role, not from the pillar name.

| Particle | Term (canonical name/formula) | Proposed pillar | Role | Sign | Physically assigned by rule? |
| --- | --- | --- | --- | --- | --- |
| electron | `unit`: `1` | Unit definition | provision | + | No |
| muon | `sweep`: `Lepton.muonSweep` | Capacity | provision | + | No |
| muon | `anchor`: `Lepton.muonAnchor` | Map | shared-saving | − | No |
| muon | `spinLag`: `Lepton.muonSpinLag` | Protocol | coordination-saving | − | No |
| muon | `feedback`: `Lepton.muonFeedback` | Toll/Margin unresolved | leak | + | No |
| tau | `boundary`: `Lepton.tauBoundary` | Capacity | provision | + | No |
| tau | `coreLatency`: `Lepton.tauCoreLatency` | Protocol | coordination-saving | − | No |
| tau | `spacetimeAnchor`: `(D:ℝ)` | Map | shared-saving | − | No |
| tau | `boundaryAnchor`: `(chi:ℝ)` | Map | shared-saving | − | No |
| up | `anchorEta`: `Quark.anchorPoint/Quark.η` | Capacity | provision | + | No |
| down | `anchorEta`: `Quark.anchorPoint/Quark.η` | Capacity | provision | + | No |
| down | `symmetryEta`: `Quark.symWeight/Quark.η` | Map | provision | + | No |
| strange | `anchorEta`: `Quark.anchorLine/Quark.η` | Capacity | provision | + | No |
| strange | `dragEta`: `Quark.dragSym/Quark.η` | Protocol | provision | + | No |
| charm | `anchorDilutedEta`: `Quark.anchorArea/(Quark.η*Quark.colourDim)` | Capacity | provision | + | No |
| bottom | `anchorEta`: `Quark.anchorArea/Quark.η` | Capacity | provision | + | No |
| bottom | `latencyEta`: `Quark.latencyTerm/Quark.η` | Toll | leak | + | No |
| top | `volume`: `Quark.anchorVolume` | Capacity | provision | + | No |
| top | `capLeak`: `Quark.capLeakTerm` | Capacity | leak | + | No |

**Exception count:** 19 physical terms, 19 unproved physical assignments, and
zero algebraic sign incompatibilities after the declared roles are supplied
(`exception_counts`, `baseline_form`, `magnitudes_nonnegative`). This does not
prove those roles occur in a persistent particle. In particular, strange
coordination is a proposed expenditure, whereas a muon spin credit would need
actual coordination savings. Feedback has no selected Toll/Margin allocation.

Twelve implementation pieces remain in the original `Footprint.residual`.
`residuals_exact` proves this list exhausts that field; fractional region
remainders are accounting splits, not additional physical mechanisms:

| Particle | Retained residual pieces |
| --- | --- |
| electron | none |
| muon | negative spin lag; positive feedback |
| tau | negative spacetime anchor |
| up | fractional point/eta leading term |
| down | fractional point/eta term; symmetry/eta |
| strange | fractional line/eta term; drag/eta |
| charm | fractional colour-diluted area/eta term |
| bottom | fractional area/eta term; latency/eta |
| top | fractional combined volume plus capacity-leak term |

No residual term is promoted to a physical pillar field without a mechanism.
The original footprint representation and all values remain unchanged.
The generic finite inclusion-exclusion and Euler-count theorems justify savings
only after actual shared sets or cells and their additive cost are supplied.
They do not select a muon cell complex or derive its anchor credit.

The tier pattern is an observation: charged leptons progress point, line, area;
the down family has leading powers Delta^0, Delta^1, Delta^2. The up family
skips the line (powers 0, 2, 3), with a top volume term. Coefficients, eta
overhead, colour dilution and corrections prevent a universal generation
exponent theorem. Residual comparisons are tools-only targets in
`tools/diagnostics/ledger_residuals/`; they do not certify a mechanism.

## Tier Ladder

The working lower held levels use a point, worldline and one-spatial-dimensional
cone for tiers 0, 1, 2 under a named F2 occupation/price premise. Tier 3 is the
conditional budget-level reading in LeadingSlots, not a held-cone count.
The existing `TierLedger.TierLadder` predicate retains an all-cone extension
as a hypothetical geometric audit; do not identify its tier-3 clause with the
saturated budget branch. `tierConeCount` is geometry; physical occupation and
pricing are not derived. `OccupancyCost.cost_oneEvent` fixes the unit price.
The following declared multiplicities are retained for provenance, not used
as derivation targets. Remaining pillar bills still require executions.

`leading_tiers` proves Capacity = 1, Delta, Delta^2 through tiers 0,1,2.
The sigma interaction-direction register and chi boundary labels supply named
multiplicity identifications (`LeptonMultiplicities`), not selected occupied
lines. Under them, `lepton_leading` exactly reproduces `muonSweep` and
`tauBoundary`. `AnchorMultiplicity` names D anchors; `quark_leading` reproduces
D*Delta^n/eta for n=0,1,2. Eta overhead and charm's colour dilution remain
separate declared factors, not consequences of cone geometry.

| Particle | Tier | Multiplicity | Cone count | Declared leading expression | Full unchanged ledger | Data / leading |
| --- | ---: | --- | --- | --- | --- | --- |
| e | 0 | 1 (unit) | 1 | 1 | one event | tools only |
| mu | 1 | sigma, one line per interaction direction | Delta | sigma*Delta | `SpeciesFootprints.Lepton.muon` | tools only |
| tau | 2 | chi boundary labels | Delta^2 | chi*Delta^2 | `SpeciesFootprints.Lepton.tau` | tools only |
| u | 0 | D/eta | 1 | D/eta | `SpeciesFootprints.Quark.up` | tools only |
| d | 0 | D/eta | 1 | D/eta | `SpeciesFootprints.Quark.down` | tools only |
| s | 1 | D/eta | Delta | D*Delta/eta | `SpeciesFootprints.Quark.strange` | tools only |
| c | 2 | D/(eta*(sigma-chi)) | Delta^2 | D*Delta^2/(eta*(sigma-chi)) | `SpeciesFootprints.Quark.charm` | tools only |
| b | 2 | D/eta | Delta^2 | D*Delta^2/eta | `SpeciesFootprints.Quark.bottom` | tools only |
| t | 3 (declared label) | D (declared) | budget reading needs no cone; old geometric audit retained | declared D*Delta^3 unchanged | `SpeciesFootprints.Quark.top` | tools only |

The [tools comparison](../../tools/diagnostics/tier_ladder/Comparison.md) contains
the numerical ledger enclosures and data-over-leading ratios. No measured
value is used in the premise or its Lean consequences.

**Tier 3 is now tested as a budget level.** `tier_three_formulas`,
`leading_three` and `top_ladder_mismatch` retain the conditional all-cone
audit: neither cone has the declared volume expression. This is not a reason
to select another cone. LeadingSlots derives M=B under saturation and its
named readouts, without a cone count or a physical particle assignment.
The declared top ledger is unchanged. In this organizing reading the remaining
up-type held-tier skip is charm versus strange; its mechanism and the
conjugate link remain open.

`TierLadder` retains the hypothetical all-cone pricing test. `SectorCapacity` now
separates architecture from calibration: fixed demand above a single-loop
budget requires parallel capacity under Rule 1. A held-site event count
is not automatically rest phase. `tier_phase_bridge` states the exact
additional bridge required by the existing `massEvents` currency: the cone
count must equal Delta times the phase per tick. No occupied state or phase
is supplied by the count. The conditional architecture theorem selects no physical workload, line
admission or unit calibration.

## Six pillars for the Tier Ladder: mechanism rounds

**Method:** derive one pillar at a time, keep unknowns symbolic, and accept
whatever its mechanism yields. Do not search for a numerical match. Assemble
all six contributions before one comparison round. This round makes no
comparison with data or existing particle formulas and changes no values.

| Pillar | Nested rule | Mechanism | Proved | Open | Round |
| --- | --- | --- | --- | --- | --- |
| Capacity | Rule 1 Capacity Partitioning; Recursive Universality | Complete fixed demand within one refresh, with interface overhead, equal subsystem capacities and a uniform paid-level floor | `SectorCapacity.single_loop_iff`, `single_loop_overflow`, `refresh_global_budget`, `parallel_count`, `overflow_forces_parallel`; conditional cone/provision and depth results below | Physical demand, interface execution, independent line admission, held-cone/work/phase/pricing bridges, multiplicity, cone shape, budget and uniform floor | 1: mathematical bounds proved; physical inputs named |
| Map | Rule 2 Reversible Encoding | Retain absolute/reference information; share actual parent-maintained provision | `SectorMap.relational_count`, `ReferenceCost.marginal_eq`, `zero_credit_iff`, `rule1_no_double_payment`, `shared_once`, `vacuum_credit_bound` | Physical reference sets/identity, additive maintenance prices, local-to-parent metadata, overlap and baseline admission; strictly positive prices for zero iff no overlap | 2: conditional mechanism proved |
| Margin | Rule 2 metadata floor plus MinimumMargin robust correction | Retain required metadata and correct the admitted drifting record inside a closed viable radius | `SectorMargin.record_floor`, `independent_remainder_floor`, `shared_remainder_count`, `cheapest_gain_saturates`, `independent_minimum`, `corrected_ledger` | Physical coarse record, W, R, correction gain/rate/price/clock, and shared versus independent disturbance/correction execution | 2: conditional mechanism proved |
| Toll | Rule 3 Impedance Matching | Service transfer across the sector interface | Pending this round plan | Admit the transfer/resource law and derive its price | 3 |
| Protocol | Rule 3 Impedance Matching | Coordinate exchange within that interface's resource budget | Pending this round plan | Derive the coherence/coordination execution and priced operations | 3 |
| Governor | To be identified from its transition/feedback mechanism | Restrict transitions and bound gain | Pending this round plan | Identify the sector restriction and feedback execution | 4 |

The round labels organize this mechanism derivation; they do not erase the
older conditional results. Rounds 1 and 2 price Capacity, Map and Margin only;
Toll, Protocol and Governor remain for the next mechanism rounds.

### Capacity: one refresh, one common currency

The canonical line intake is C=pi*Delta phase events per refresh.
`line_maximum` reuses LineCount's attained principal-phase bound; it does not
force a line to run at that bound. `RefreshAllocation` is Rule 1's
nonnegative divisible service model for one sector task and finite workers.
All amounts refer to the same one-refresh deadline and resource currency.

If w+h>C, `single_loop_overflow` excludes one loop. For any feasible
allocation, `parallel_count` gives workers >= ceil((w+h)/C), where h is the
SUM of worker interface overheads. `overflow_forces_parallel` gives at least
two workers under overflow. Added workers must add capacity; splitting an
unchanged insufficient budget cannot cure overload. The ceiling is necessary,
not a constructed tick schedule, and does not select a split or saturation.
`refresh_service_balance` states the necessary cycle-total balance for a
repeating Delta-phase demand/service pattern with bounded backlog.

`additive_line_reading` links the same aggregate budget to LineCount IF
service plus overhead is the admitted additive phase of each independent line.
This is the precise architectural replacement for the old unit-fork reading:
fixed workload, currency and deadline make parallel capacity necessary under
overflow. Unit calibration remains a separate input, not an architecture
chosen to evade an overload.

### Geometry, depth and the Capacity entry

`labelled_cones_count` counts distinct subsystem-labelled cone copies.
Under `TierLedger.TierLadder`, `tier_partition` gives the Capacity footprint

    multiplicity * tierConeCount(shape,tier).

`first_tier_partitions` gives symbolic multiplicity times 1, Delta, Delta^2.
No multiplicity is selected. Physical disjoint/independent occupation and the
held-event-to-service/phase bridge remain named identifications.
`tier_workload_bridge` states the required phase equality;
`partition_worker_count` uses the separate workload admission to apply Rule 1.

`depth_le` reuses Hierarchy: a positive uniform per-paid-level floor and a
branch budget imply depth <= floor(B/c_min). `floor_only_maximum` proves that
this is the exact maximum in the floor-only budget model. Actual costs and
deadline restrictions may lower it. If tier zero is the first paid level,
`funded_tier_iff` gives label < floor(B/c_min); `maximum_funded_tier` gives
largest label floor(B/c_min)-1 when that depth is positive, and
`no_funded_tier` handles zero depth. That indexing convention is explicit.

`LinkBudgetIdentification` names the general B=y*v/sqrt(2) resource-budget
bridge. `link_budget_depth_in_Delta` retains the supplied coupling and the
existing VEV factors symbolically. Unit coupling is now derived in
`MassInterface.zero_reserve_depth` from admissible zero-reserve matching and
the named amplitude readout. The positive-real law, zero reserve and the
dimensional resource conversion remain application inputs. Impedance
matching alone does not select an absolute VEV scale or a tier maximum.

`provisionEntry` uses `LedgerSigns` with nonnegative expenditure and zero
saving; `capacity_ledger_value` is named baseline plus provision.
`tier_provision` instantiates that entry only under TierLadder's unit-pricing
premise, with symbolic multiplicity. The aliasing ceiling is not an actual
expenditure, and unused capacity does not create a saving by itself.

| Named identification/input | Required meaning |
| --- | --- |
| `RefreshAllocation` interpretation | One fixed workload, one-refresh deadline, common resource/event currency, independent equal-capacity subsystems and all service/overhead booked |
| LineCount phase reading | Subsystems are physical additive independent phase lines; service plus overhead fits their principal-phase intake |
| `TierLedger.TierLadder` | Hypothetical all-cone pricing audit; lower-tier occupation remains named; tier-3 budget saturation is a separate conditional reading |
| Cone/work/phase bridge (`hw`, `tier_workload_bridge`) | Occupied cone account is the required sector service demand in the same currency |
| Multiplicity and shape | Arbitrary supplied copy count and cone norm; no particle-specific assignment |
| Hierarchy inputs | Branch budget B, uniform floor c_min>0, actual per-level costs and a budget inequality; paid-level/tier-label indexing |
| `LinkBudgetIdentification` | General coupling times VEV/sqrt(2) admitted as a branch budget with its resource conversion; unit coupling requires the separately named zero-reserve matching model |
| `capacityLedger` baseline/pricing | Named nonnegative reference account and a nonnegative provision; physical expenditure is not inferred from available capacity |

## Round 2: Map and Margin from retained records

### Map: neutrality, sharing and ownership

`SectorMap.relational_count` reuses `relativeEquiv`: reference value plus
nonself differences has exactly the absolute record's state count.
`count_only_credit_zero` gives zero saving for any price depending only on
that count. This does not determine a hardware/operation bill.
`reference_value_floor` shows that unrestricted absolute constant shifts
require at least a reference value's worth of metadata.
`each_subsystem_needs_reference` excludes differences alone for every worker
with nontrivial group-valued data. The information can be inside the packet;
it need not be a separate external reference device.

`parent_reference_encoding` retains each worker's local-reference-to-parent
offset as well as local differences. One known parent reference then permits
exact recovery. Sharing that reference does not permit dropping those offsets
or the independent worker data. Quotient-only records or restricted states
require a separately specified model.

Let R_s be sector-required references, R_p parent-maintained references, and
c an additive maintenance cost with nonnegative singleton expenditures.
`ReferenceCost.marginal_eq` proves

    c(R_s union R_p) - c(R_p) = c(R_s) - c(R_s intersection R_p).

`map_shared_saving` gives the Map entry exactly -c(R_s intersection R_p).
`fresh_cost` and `marginal_is_fresh` identify the paid remainder R_s minus R_p.
`shared_not_sector_paid` makes the two ownership sets disjoint.
`rule1_no_double_payment` applies Rule 1 service conservation: one positive
reference-maintenance demand cannot be booked in full to both owners, under
the common service/price reading. Separate read or access demands are not the
same maintenance demand and are not priced here.

**Zero iff no overlap needs positive prices.** `zero_credit_iff` supplies that
result with strictly positive singleton costs. With only nonnegative prices,
`zero_prices_counterexample` gives overlap at zero price and zero credit.
The encoding rule alone does not prove positivity of a physical price.

`shared_once` charges one maintained reference once for N>0 subscribers;
`unshared_N_times` charges N separately labelled copies N*c. At N=0 no
subscriber-required reference is inferred. Access/distribution costs and the
parent's actual maintenance execution remain inputs. `family_union` reuses
finite inclusion-exclusion. `euler_marginal` supplies the alternating-cell
overlap identity only when actual graded cells are supplied; it neither
selects a cone cell complex nor identifies an Euler number with a price.

### Tier geometry and the named vacuum identification

`cone_origin` proves that every one-period cone has its zero-time origin
position in every spatial dimension. For held tier n>0 this applies at
k=n-1; tier zero instead has its single event. The position is not a retained
reference VALUE, frame or boundary maintenance set. No existing cone API
assigns required record observables, allowed global shifts, a frame decoder
or a reference-maintenance operation to its boundary. Thus `TierReferences`
keeps R_s(n) and R_p as named inputs; no reference count as a function of tier
is derived beyond the stated origin position and information requirement.

`VacuumReferenceIdentification` names c(R_p)=`mapTerm baseline`. This is an
identification of the existing vacuum Map provision with parent maintenance,
not a theorem that the scalar expression constructs R_p.
`vacuum_parent_nonempty` follows under it, and `vacuum_credit_bound` gives

    -mapTerm baseline <= Map shared credit <= 0.

The physical reference identities and sector overlap are still unknown.
No particle anchor amount is used.

### Margin: information floor and priced robust correction

`record_floor` reuses `remainder_capacity`: a coarse label admitting r
remainders needs at least r metadata states. If N records admit all independent
combinations, `independent_remainder_floor` requires at least r^N joint states.
For a common remainder, `shared_remainder_count` gives r states for N>0.
These are state counts, not N physical devices or a correction frequency.
`packet_record_floor` reuses RecordEncoding's six-state lower bound only for
the actual `HeavyFlipControl.labelRecord` description, under its named sector
record identification. It does not select that description for every sector.

The additional `MinimumMargin` dynamic model admits ALL histories bounded by
W per model tick, zero initial deviation and a scalar correction gain g in
(0,1]. The viable radius is CLOSED. `persistence_criterion` is W/g<=R.
For 0<W<=R and positive price p, `cheapest_record` and
`cheapest_gain_saturates` prove g=W/R and W/g=R, independently of price.
With supplied model ticks per refresh tau, the provision is

    refreshCost = tau*p*W/R.

It is positive under positive tau,p,W,R and strictly decreases as R grows
(`cost_positive`, `cost_decreases_radius`). The gain-as-paid-rate and clock
are pricing/physical contracts. Saturation of a closed viable radius does
not prove strict positive distance from a non-viable set along every history.

`independent_corrections` handles each admitted disturbance history separately;
`independent_minimum` proves the N-fold minimum under componentwise correction
and additive per-channel pricing. `shared_correction` permits one response
state for identical histories with identical initialization and gain.
`correction_bills` states the N-channel versus one-channel bills for active
subscribers. `independent_not_common` exhibits two independent histories with
different first responses, excluding their replacement by one common state.
A coupled implementation could have a different price law; independence alone
does not prove an N-fold hardware bill.

`zero_disturbance` gives robust persistence with zero correction when W=0.
This lies outside the positive-W/positive-gain regime, and shows why a Rule 2
metadata floor alone does not supply a positive correction-cost floor.
W, R, the remainder count and physical sharing mode stay symbolic unless
an actual record or disturbance mechanism supplies them.

`RefreshTickIdentification` optionally sets tau=Delta.
`VacuumMarginPriceIdentification` optionally names p=`marginTerm baseline`
as a per-correction price in the same currency; `vacuum_price_positive`
then proves positivity. This is not an identification of that scalar with W,
R or a correction frequency. No existing object here determines those inputs.

### The same-baseline partial ledger

`recordLedger` extends `SectorCapacity.capacityLedger` on the SAME named
baseline with Map sharedSaving and Margin provision. `corrected_ledger` gives

    Capacity ledger value - c(R_s intersection R_p) + tau*p*W/R.

The named baseline admission is B=B_other+c(R_s). `ledger_fresh` then leaves
B_other+Capacity+c(R_s minus R_p)+Margin; `ledger_nonnegative` proves a
nonnegative physical total when these other provisions are nonnegative.
Parent-owned maintenance is not paid again by the sector. Physical primitive
ownership across provision, reference maintenance and correction operations
is still an additive-accounting contract; it must be implemented without
counting the same operation in two entries. Toll, Protocol and Governor are
not included. No numerical or ledger comparison is made in this round.

## Three nested-rule subsystems of the sector

The paper's Systems 4-6 suggest the organizing split below. This is a named
sector interpretation, not a proof that each subsystem has only the pillar
listed as its main mechanism. Open entries are not zero charges.

| Subsystem / nested rule | Capacity | Map | Margin | Toll | Protocol | Governor |
| --- | --- | --- | --- | --- | --- | --- |
| A: generation ladder / Rule 1 | `SectorCapacity`: conditional loop count, depth and TierLadder footprint | Reference/work ownership still open | Disturbance/viability admission open | Access/interface prices open | Coordination execution open | `SectorCurrency.A_governor`: paid-depth bound proved; physical transition/gain execution open |
| B: colour record / Rule 2 | `ColourRecord`: fibre metadata floors and conditional grid register count; phase-price bridge open | Conditional one-cell reservation, parent sharing and fresh-reference bill | `colour_margin`: robust W/R correction under named dynamics; W,R not supplied | Read/access cost open | Record distribution/refresh implementation open | Colour isolation and admitted record-update restriction open |
| C: mass interface / Rule 3 | General link-budget depth; positive-real incident/transmitted load budget | Scalar-link charge pattern; physical impedance/record map open | Reserve floor and unused reserve after the paid draw; physical funding open | Convergent reflected-load handling series with symbolic price and leg count | Coherent bounce sum proved; coordination work and actual savings still named | `SectorCurrency.C_governor`: y<=1 proved, plus lossless cavity gain bound; physical transition/execution admission open |

### B: what the record fibres actually require

`ColourRecord.fibre_counts` reuses `RecordEncoding.record_fibers`: each
lepton record fibre has two states; each colour record fibre has 2*3.
`lepton_no_colour_metadata` decodes the colour coordinate with Unit metadata,
but `lepton_still_needs_metadata` keeps the full record's two-state floor.
`colour_labels_present` and `colour_decoder_floor` prove that even a
colour-only decoder requires three metadata states. `colour_metadata_floor`
keeps the stronger six-state floor for full reversible channel metadata. No wall/other fibre distinction is
discarded by calling the colour coordinate trivial.

For an unrestricted field on three colour axes,
`colour_axis_reference_chart` retains one reference value plus two nonself
differences, preserving the state count. `colour_axes_need_reference` excludes
differences alone. Identifying this absolute field with the physical record
is an additional input: a finite colour label does not alone prove a variable
three-axis field or an external reference device. Three colour labels plus
a reference value are not four interchangeable states or four priced events.

`reference_is_colour` reuses the internal-axis state
`RecordEncoding.colourSymmetric`: zero lepton-axis component and positive
colour components. `ReferenceCellIdentification` names storage of that state
at one phase-grid cell. The internal axes and the grid's direction rows are
different objects; their placement, preparation and word width are not derived.

### B: one reference cell, payload and availability

Under that one-cell allocation, `payload_count`, `place_enumerates` and
`payload_fraction` reuse AvailabilityAudit's `card_others` and `place` to prove

    payload fraction = (RM-1)/RM = overhead.

This is a register-position count. `four_row_mixture` also obtains the same
value as the existing uniform mixture over all four tick rows.
`one_trajectory_is_not_overhead` proves a single reference trajectory does not
have that availability fraction. Tick invariance alone does not select the
four-row mixture or a physical throughput/event price.

The one-cell reservation is not forced by the fibre count.
`fixed_reference_need_not_reserve` reuses the static full-payload encoding
with a fixed known reference. Conversely, `ternary_origin_not_one_slot` shows
that an independent grid-origin address cannot fit in one ternary word while
retaining all other full-width words. The alphabet/address model matters; this
is not an assertion that the physical colour word is ternary.

`reserved` is the named B-only booking rule: no colour distinction books no
colour-reference cell; an actively retained colour record books the identified
cell. `no_colour_cell` and `no_colour_map_cost` give fraction one and zero B
reference-maintenance bill in the first case. Other metadata and A/C references
are not removed. The retained flag remains an input, not a function selected
by the decay-rate ordering.

### B: the proposed lifetime cutoff does not follow

For positive Gamma and refresh rate r, `mean_life_comparison` gives
Gamma>r => mean life < 1/r and Gamma<r => mean life > 1/r.
A mean life is not a hard individual lifetime. `survival_not_binary` proves
that the existing exponential survival at time 1/r is strictly between zero
and one in BOTH cases. `short_life_record_still_lossy` also shows that a short
mean life does not remove the instantaneous reference-information requirement.
Rule 2 does not say that reference information is required only after the
first refresh; required readout times, actual lifetime and initialization must
be specified before claiming such a storage exemption.

As an explicit alternative, `expectedPayload` assumes uniform cell weighting
and charges a reference only when alive at the first full refresh. Then

    expected payload = 1 - exp(-Gamma/r)/RM.

`expected_payload_intermediate`, `fast_rate_counterexample` and
`slow_rate_counterexample` prove a value strictly between overhead and one,
including above and below the refresh rate. This is a named pricing/availability
model and counterexample to a universal hard cutoff, not a chosen physical
retention law. No decay or refresh rate is selected.

### B: Margin and same-baseline ledger

`remainder_floor` preserves the symbolic retained-remainder capacity bound.
`colour_margin` reuses MinimumMargin through SectorMargin: with 0<W<=R and
positive price, the optimum is gain W/R. The refresh correction provision is
tau*p*W/R under the existing gain-as-rate/clock/pricing contract.

| Existing candidate object | Supplies | Still missing for B Margin |
| --- | --- | --- |
| `RecordEncoding.record_fibers`, `colourSymmetric` | Finite distinctions and a reference-state candidate | Admitted recurring disturbances, viable set/metric and repair law |
| `AvailabilityAudit` | Grid counts, invariant mixtures and trajectory availability | A disturbance magnitude or viable radius; availability is neither |
| PMAction `GaugeFluctuation.hess`, `CommonResponse.stateFlag` (see KA `ColourMap`) | Gauge fluctuations and transport comparisons | Their realization as bounded recurring colour-record drift and correction |
| Substrate `Impedance.marginTerm` | Existing vacuum scalar; optional named correction price in SectorMargin | W, R and physical model tick; it is not a noise bound or radius by itself |

`mapEntry` is reference provision minus SectorMap's actual parent sharing
credit (`map_provision_and_sharing`); `map_is_fresh` is exactly the cost of
references not maintained by the parent. `shared_cell_no_map_charge` eliminates
the fresh cell bill when the same reference identity is already parent-owned.
No duplicate parent/sector maintenance is charged.

`ledger_value` and `corrected_ledger` preserve SectorCapacity's SAME named
baseline and symbolic A provision, adding only

    B Map = c(reference set minus parent references),
    B Margin = tau*p*W/R.

The phase-event price of a reserved word is a named cost, not the dimensionless
overhead fraction itself. Primitive ownership, retention/readout execution and
all common-unit conversions remain explicit. No C contribution, data or
particle-ledger amount is used in this round.

## C: mass interface from Nested Rule 3

The public entry point is `MassInterface`; its transmission, cavity and ledger
files share that one namespace. This round derives symbolic constraints,
not a particle coupling or a numerical partition.

### Transmission, coupling and reserve

`amplitude` is the power-normalized real amplitude

    t = 2*sqrt(Zs*Zl)/(Zs+Zl).

For positive impedances, `amplitude_sq`, `amplitude_bounds` and
`amplitude_one_iff` prove t^2=transmission, 0<t<=1 and t=1 iff matched.
`CouplingReadout` names y=t. For a positive incident load and an admissible reflected-load budget,
`ZeroReserveIdentification` and `zero_reserve_readout` derive matching and
y=1. Zero reserve is a physical premise, not an automatic Economy choice.

SectorCapacity now uses general `LinkBudgetIdentification` and
`link_budget_depth*` corollaries. The dimensional equality
B_branch=y*v/sqrt(2) remains named; the unit-coupling specialization is now
derived by `zero_reserve_depth`. The hierarchy branch budget and the interface
reflection reserve are different quantities. This does not derive v or its
conversion into an available resource budget.

For b=B_reserve/P, `admissible_coupling` gives y>=sqrt(1-b).
`least_coupling` and `least_attained` prove an attained minimum for 0<=b<1.
When b>=1 there is no least positive coupling; zero is an unattained infimum
(`no_least_when_full_reserve`, `full_reserve_infimum`, `realize_coupling`). This is a feasibility
floor, not an objective selecting it. `reserve_deficit_bound` and
`vanishing_coupling_reserve` show y->0 forces b->1 IF b<=1. Without that cap,
`excess_reserve` permits arbitrarily small coupling at constant b>1. In
general small coupling requires reserve approaching at least full incident
load, not necessarily a fraction exactly one.

`MarginReserveIdentification` names the available funding AFTER committed
record correction:

    B_reserve + q*(tau*p*W/R) = offered Margin budget.

`coupling_from_margin` substitutes this expression in the coupling floor.
The q weight may be identified with B's survival readout using
`RetentionIdentification`; it is not a lifetime cutoff. All accounts must
use the same clock and currency, and expectation budgets do not by themselves
prove pathwise robustness. A provision already spent on correction is not
also free reserve (`spent_margin_zero_reserve`, `weighted_margin_balance`).

### Coherent bounces, leg prices and the two walls

For real zero-extra-phase round-trip factor x=r1*r2 with |x|<1,
`coherent_bounces` and `bounce_tsum` prove

    sum_n t1*t2*x^n = t1*t2/(1-x).

Propagation phase, coherence and this return-factor reading are named
application conditions. These are infinite-return steady-state sums, not an
execution fitting infinitely many bounces inside one refresh. Round-trip time,
finite-duration truncation and event-to-refresh cadence remain open.
`retained_bounces` includes a supplied per-return amplitude-retention weight;
its relation to record survival probability is a separate identification. `per_leg_series` gives a/(1-a) for 0<=a<1, and
`L_leg_series` keeps the leg count L symbolic. `SubstrateLegIdentification`
optionally names a=causalCoupling; the existing bounds then give convergence.
This does not derive the identification or a physical leg count. An amplitude,
squared-reflection/load ratio and geometric price are distinct objects.

**Small t1,t2 do not imply product suppression.** `weak_return_error` bounds
the product approximation only with a small RETURN factor. `resonant_family`
has t1=t2=epsilon but total amplitude one for any 0<epsilon<=1. A reversed
interface instead gives epsilon^2/(2-epsilon^2) (`opposite_resonant_family`).
`passive_cavity` bounds the gain by one under lossless interface normalization;
it selects neither an occupied mode nor a coordination price.

`TwoWallIdentification` names the actual generator as the existing unit-hop
cutoff domain-wall Hamiltonian; this normalization is not selected physically. `named_wall_covariance` reuses GradedWalls' symmetry. WallBridge's
`directed_not_root_member` and generator obstruction still prevent silently
identifying an arbitrary E8 root family with that local Hamiltonian. A matrix
scattering/impedance extraction and the physical cavity orientation are missing.

The spectral equation in these cutoff units is the existing lightGap relation
m*(m+1)=delta^2. `scaled_wall_relation` keeps the positive hop rate R_hop
symbolic outside those units: m=R_hop*lightGap(delta/R_hop) obeys
m*(m+R_hop)=delta^2. No physical rate is chosen to make the two models agree.
`DetuningCostIdentification` names delta^2=effectiveCoupling*linkScale. ONLY
under this extra test does `named_wall_readout` give m*(m+1)=y*linkScale and
error |m-y*linkScale| <= (y*linkScale)^2. Scalar cavity amplitudes and the
Hamiltonian gap are not automatically the same function. No mass, coupling
value or orientation is chosen to supply that bridge.

### Conjugate link: the test that remains

`reflection_exchange` reverses reflection when source and load swap;
`transmission_exchange` and `amplitude_exchange` leave transmission unchanged.
One such reversal changes the cavity denominator from 1-x to 1+x.
`orientation_difference` gives the exact difference 2*t1*t2*x/(1-x^2).

`real_conjugation_not_reversal` proves that complex conjugation leaves real
reflection coefficients unchanged; it negates them only at zero reflection.
SectorLinks' `links_iff_yukawa` fixes the scalar/conjugate CHARGE pattern, not
impedance orientation or coupling magnitude. `ConjugateOrientationTest` is
the explicit hypothesis that the up-type link reverses one effective interface.
`charge_pattern_and_test` states its conditional consequence. The charge
theorem alone does not distinguish the two real cavity readouts.

### C entries and reserve ownership

`leak_draw_series` prices repeated handling of a supplied first reflected load
over L legs; `ReflectedPriceIdentification` names its first-pass calibration.
`priced_load_conservation` retains reflection in the conserved incident ledger;
handling cost is not erasure. `first_pass_not_full_series` shows that a reserve
covering one pass need not cover all returns. The full-series draw bound is an
additional scheduling/pricing budget condition.

`CoordinationPricingIdentification` retains actual coherence work and actual
removed baseline operations. The geometric sum itself fixes neither price
nor sign. Protocol provisions add, and only actual baseline savings subtract.

`interfaceLedger` retains the EXACT baseline and entries of either
SectorCapacity's or ColourRecord's ledger. C adds Toll handling, supplied
Protocol work/savings and UNUSED Margin reserve. `priced_interface_value`
proves their contribution is

    retention * exchange * (allocated reserve + coordination - actual savings).

Toll draw plus unused Margin equals the allocated reserve once. Charging both
Toll and the full reserve would double-book the resource. The named exchange
rate, retention/readout law, reserve funding, initial load, return ratio, leg
count, coherence execution and baseline ownership remain physical inputs.

## Tiers vs subsystems

A tier belongs to A's held-capacity geometry and paid depth. B describes the
colour record; C describes coupling and transfer at the mass interface. A
subsystem is not a tier, and a tier is not a generation-key identification.
These constructions do not derive a universal tier/generation correspondence.

In the proposed budget-level reading, the remaining up-type held-tier skip
question is charm versus strange; its mechanism remains open. The scalar/conjugate charge pattern
suggests testing `ConjugateOrientationTest`, but neither that hypothesis nor
any tier assignment is selected from a mass or coupling value. The tagged currency rules below prepare the common account. Next assemble and
compare once after the remaining physical inputs are admitted.


## One currency across A/B/C

`SectorCurrency` owns unit tags and conversion rules; `SectorMassReadings`
uses the same namespace for consistency and impedance inversion. `SectorLedger`
provides the assembly type. The inventory in SectorCurrency's module docstring
covers the native outputs of all three subsystems. An event is one additive
radian per refresh by definition. Physical occupation, event pricing and the
common refresh clock remain named admissions.

| Entry type | Event rule / Lean theorem | Physical input still needed |
| --- | --- | --- |
| Principal radians per tick | Delta times phase; `tick_phase_add`, `coherent_phase_currency` reuse massEvents / energy_events | Physical coherent tick and vacuum; positive principal branch for unwrapped energy |
| Additive radians per refresh | One radian is one event; `refresh_phase_events`, `refresh_phase_add` | Same refresh; this is not principal wrapping of a whole-refresh product |
| Held cells | cells times alpha inverse; `cell_events`, `natural_cells` reuse cost_oneCell_eq_inverse_coupling | Actual cell occupation and the substrate resource-to-mode identification |
| Payload fraction f | Delivering P events costs P/f; `payload_provision` gives positive overhead P*(1/f-1) | Uniform payload/time-availability admission and supplied event load |
| Retained reference weight w | f_w=1-w/RM; `retained_payload_bounds`, `retained_payload_antitone`, `retained_payload_full`; paid cost increases with w | Storage, observation measure and survival readout; no cutoff |
| Per-leg reflection fraction a | P*a/(1-a) per leg; `reflected_events`, `reflected_provision` | Carried event load, repeated handling, leg count, clock and price calibration |
| Interface coupling t | t*B events; `coupling_event_reading` | `LinkEventBudget`: B=vevRatio(alpha)/sqrt(2) in event units; no absolute scale selected |
| Reference maintenance, correction, coordination and savings | Already event-priced native execution, with retention weights if admitted | Actual operations, W/R, event prices, baseline ownership and shared vs independent execution |

`Quantity unit` and `Entry unit` have no implicit cross-unit coercion.
`eventSum` accepts only event entries. `dimensionless_not_events` proves the
payload/reflection/coupling tags differ from events. Fractions acquire an
event load or budget through the named rules. A caller can unpack a number
and assert a new price; the type system cannot prove that physical assertion.
Metadata cardinalities alone are not event costs.

### Two mass readings, one event mass

`MassConsistency` names M_A=y*B. In SectorLedger's readiness contract, M_A is
A's event total including the original baseline once, not an independent
fitted scalar. `ModeLedgerIdentification` names its equality to the occupied
mode's canonical massEvents. `same_mass` then equates the two readings, and
`consistent_coupling` proves y=M_A/B and y<=1 iff M_A<=B for B>0.
This consistency is not automatic: a held-execution account and a scalar
interface amplitude have different native constructions. The physical mode,
clock and price admissions are still needed. `consistent_governor` combines
this reading with C's bound; A's separate paid-depth bound is `A_governor`.

On the branch 0<rho=Zs/Zl<=1, `invert_amplitude` and `inverse_formula` give

    rho(t) = ((1-sqrt(1-t^2))/t)^2
           = t^2/(1+sqrt(1-t^2))^2.

`impedance_ratio_error` proves t^2/4 <= rho(t) <= t^2/4+t^4 for 0<t<=1.
The branch is supplied; transmission alone does not choose a reciprocal
impedance ratio. For the separately named symbolic leading term M_A=k*Delta^n,
`tier_consistency` gives rho(n)=rho(k*Delta^n/B). This power law is not a new
claim that all causal-cone shapes have that count. Let t=k*Delta^n/B and keep
Delta*t<=1. `tier_ratio_error` proves the explicit bound

    |rho(n+1)/rho(n)-Delta^2| <= 4*Delta^2*(Delta^2+1)*t^2.

`tier_ratio_limit` sends the supplied coupling to zero at fixed Delta. It does
not send the tier to infinity at a fixed finite budget. All multiplicities,
workloads, event-to-mode admissions and impedance choices stay symbolic.

### Conjugate test and existing-reflector audit

`conjugate_tier_iff` proves (1+x)/(1-x)=Delta iff
x=(Delta-1)/(Delta+1)=21/22, under |x|<1. This is `ConjugateTierTest`, a
condition to test against a mechanism, not a reflector construction.
`multiplicative_kernel` reuses MassCurrency.kernel_currency: multiplying a
kernel operator by any scalar leaves the same zero event mass. A multiplicative
conjugate factor cannot lift the first-generation kernel.

| Existing object searched | Result |
| --- | --- |
| Generic ImpedanceMatching reflection / realize | Supplied impedances can realize reflection; no sector impedance selected |
| PMConstants SurfaceBudget source/load | `existing_surface_not_test` excludes 21/22 for its reflection and its square; no sector identification follows |
| PMConstants PersistentGain | Reflection depends on the supplied gain and pricing law; no return-factor identification or forced 21/22 |
| Root/Pin/gauge reflections and clock-plane angles | These are operator/geometric objects, not the scalar round-trip factor; no conversion is present |

**No existing substrate reflection mechanism forcing the test factor was
found.** MassInterface's real-conjugation obstruction still applies. No
impedance is constructed by solving backward from this test.

### Assembly and the Governor audit

`SectorLedger` requires all eighteen A/B/C x pillar entries, each with explicit
`EventSource` provenance for its provision and saving. Native sources are
already event-priced executions, not dimensionless shortcuts. No default
zero fills an unknown entry. `capacity_once`, `capacity_baseline` and
`subsystem_assembly` keep SectorCapacity's baseline and Capacity provision
once; B and C are marginal accounts. `savings_funded` is an explicit admission
and `ledger_nonnegative` proves its consequence.

`assembly_requirements` lists the remaining application obligations: held-cone
occupation; record execution and W/R; colour isolation; interface and conjugate
execution; common clock and event pricing; disjoint primitive ownership;
mode-ledger identification; mass consistency; and optional VEV event-budget
calibration when that readiness contract is used. It is an audit equivalence,
not a theorem that typed bookkeeping supplies physical persistence. Toll paid
from C reserve must still leave only unused Margin, as proved in MassInterface.
A's depth restriction and C's y<=1 are proved Governor constraints. B's isolated
colour filter is open. No account is evaluated against data in this round.


## Leading slots: saturation and incremental displacement

`LeadingSlots.zero_reserve_mass` composes zero_reserve_readout with
MassConsistency: positive incident load, positive impedances, the named
coupling and mass readouts, admissibility and zero reserve imply M=B.
The composition does not require a held-cone count or a selected B.

`ReserveMarginIdentification` is a NEW resource identification:

    reserve = w * SectorMargin.refreshCost(tau, price, W, R).

Only with this link does `retention_zero_reserve` prove zero weighted Margin
and zero reserve at w=0. SectorMargin.zero_disturbance independently supplies
zero correction at W=0 (`no_disturbance_margin`). The earlier allocation law
reserve + retained correction = offered funding does not imply zero reserve:
`zero_retention_not_zero_allocation` gives a positive-reserve counterexample,
and reuses weighted_margin_balance at zero weight. Expected weighting never
becomes a lifetime cutoff or a pathwise persistence guarantee.

### Tier 3 is a budget level

The saturation reading of tier 3 is `BudgetLevel M B`, not a two-spatial-
dimensional held cone. It needs no new cone to compute M. It also proves no
absence of occupied geometry: `saturation_does_not_exclude_geometry` keeps
saturation and a nonempty cone together. If an EXTRA held-cone charge shares
the same exhausted budget, `saturation_no_extra_charge` proves it must be
zero under M+extra<=B and extra>=0. That budget/ownership condition is named.

TierLedger's numeric definitions, declared tier sets and multiplicity table
are unchanged. Its all-cone TierLadder predicate and tier-3 mismatch theorems
remain hypothetical geometric audits, explicitly separated from the budget
reading. No B is compared with any particle or declared ledger value.

### Which coordinates does an increment move?

`LeadingMultiplicity` uses the existing RegulatoryLabels hop
(channel, wire, boundary), its additive first-order deviation and the
missing-label failure. With parent-fixed set P and admitted support S,
`repairs_iff` proves correction succeeds exactly when S is covered by parent
and paid labels. `minimum_paid_labels` and `residual_repairs` give the minimum
coordinate count. For a nested record, prior-tier labels are also already
paid, so the NEW count is

    k(type,n) = card(S(type,n) minus (P union prior supports)).

`nested_reference_cost` reuses LedgerSigns inclusion-exclusion: actual old
structure is counted once. `cone_nesting` and `spatial_two_sides` embed the
existing point, time-line and one-spatial-dimensional cone in one ambient
space, with both spatial sides. Geometry supplies neither the stored record's
displacement nor a map to wire or boundary labels.

`ParentChannels` names the candidate that the vacuum fixes all channel
labels. Impedance's scalar mapTerm and the gauge partition do not supply a
parent action on hop-label deviations. `parent_not_selected` exhibits two
parent choices allowed by the template. `ParentReferenceIdentification` names
the missing hop-to-reference action; `parent_from_displacement` then reuses
fixes_iff to characterize its fixed labels, without selecting that action.
ReferenceDirections.fixes_iff and
displacement_dim concern a neutral carrier and a three-real-dimensional
repair space; they provide no cone-to-hop identification.

| Conditional support model, same channel-fixed parent | New k at levels 0,1,2 | Status |
| --- | --- | --- |
| wireThenBoundary, for either record kind | 0, sigma, chi | Consistent countermodel; not selected |
| boundaryThenWire, for either record kind | 0, chi, sigma | Equally consistent countermodel |
| No admitted displaced labels | 0, 0, 0 | Also allowed by the template; does not infer a free physical record |
| Reuse the same wire labels at all levels | sigma, 0, 0 | Old coordinates paid once; constant positive NEW count does not follow |

`two_consistent_assignments`, `new_labels_repair` and `nested_supports`
certify the models and their restoration/nesting. These are countermodels to
a forced label assignment, not admitted physical executions. **No unique
lepton k is derived.** Even the point's displacement count does not prove its
physical occupation, baseline price or a one-event mass.

For colour, RecordEncoding.Axes is `Fin 4 -> Q`, not four states.
`record_axes` proves four coordinate directions; `reference_colour_support`
shows the existing colourSymmetric reference has three nonzero components.
Neither identifies axis directions with hop coordinates. `colour_not_forced`
allows both a type-blind map and a different colour map. Its tier-dependent
countermodel is not a derived colour law. Thus no physical contradiction with
the declared constant colour table has been proved. Reusing identical labels
at all nested tiers does fail to produce a constant positive NEW multiplier;
a tier-indexed identity/action map would be needed to claim otherwise.
No coordinate map is chosen to reproduce D, eta or any declared multiplier.

### A/C source constructors and exclusive ownership

`aCapacity` produces k times the supplied held-event count in event units
under `LeadingCapacityIdentification`; `saturatedCapacity` supplies the
B-event saturated readout. These statements do not derive occupation or a
sector's branch. `duplicate_readout` proves that charging both readings of
the SAME positive B mass adds 2B. `fillLeading` therefore offers a NAMED
exclusive Capacity booking: (A,C)=(k*held,0) for held execution, or (0,B) for
saturated interface. The zero is the excluded duplicate/extra charge under
that ownership admission, not a default for an unknown mechanism.
`other_slots_unchanged` keeps the other sixteen entries supplied;
`assembleLeading` requires the exact original Capacity baseline and funded
savings proofs. No physical sector is selected for either placement. The
previous AssemblyReady contract reads A's total; it must not be silently
applied to a different full-sector mass readout in the saturated placement.
The mass/baseline ownership identification remains open before assembly.

### Eighteen-slot mechanism scoreboard

D = derived mechanism, N = derived under named input, S = supplied.
This is the mechanism status (`slotStatus`), not a claim of a fixed event
bill. In particular a proved Governor bound prices no Governor transitions.
`scoreboard_size` verifies eighteen slots.

| Subsystem | Pillar | Status | Proved / remaining input |
| --- | --- | --- | --- |
| A | Capacity | N | Localization counts coordinate-site services: owned point/line/area supports, or D times the whole colour cone. Locality, ownership, occupation/unit service and the generation-cone floor/map remain named; credits and saturation are separate |
| A | Map | N | BoundaryCredits gives 0/2/2 for isolated reference sharing under BoundaryReferenceShared; the two configuration-reference coordinates, parent identities and unit event price are named. Other sharing remains open |
| A | Margin | N | CorrectionsIIMargin derives Delta*marginTerm/provision under MarginQuantum, MarginRadius and clock/price contracts. Actual record owner/execution remains named |
| A | Toll | S | Access/interface transition execution and price |
| A | Protocol | S | Actual coordination operations and savings |
| A | Governor | D | Paid-depth bound; physical transition bill still supplied |
| B | Capacity | N | Metadata floors / cell conversion; physical record/grid occupation named |
| B | Map | N | Fresh reference minus actual sharing; parent ownership named |
| B | Margin | N | Robust record correction under W/R and pricing admissions |
| B | Toll | S | Read/access execution and price |
| B | Protocol | S | Distribution and refresh coordination execution |
| B | Governor | S | IsolatedColourPremise remains supplied; boundary ownership is an additional identification, not derived confinement |
| C | Capacity | N | M=B under zero reserve/readouts/admissibility; exclusive mass booking named |
| C | Map | S | Physical impedance/record/correction map |
| C | Margin | N | Available reserve and unused funding; retention-reserve link is new and named |
| C | Toll | N | CorrectionsII uses current restored coupling support: only-if gives upper bounds, CompleteLegActivation gives 0/sigma/(sigma+chi). Colour coupling map, activation converse, load, cadence and ownership/funding remain named; the constant seven-leg audit applies only at full support |
| C | Protocol | N | Coherent bounce sum; CorrectionsIIProtocol tests P1/P2/P3 support and return clocks. No structural-phase baseline/ownership bridge or candidate/addition rule is selected |
| C | Governor | D | y<=1 and passive gain bound; physical transition bill still supplied |

Under the proposed budget-level organizing reading, the remaining up-type
HELD-tier skip is charm versus strange. The tier-3 label is tested as budget
saturation, not a top volume cone. Sector-to-branch, generation and conjugate
identifications remain open; the declared tier sets choose none of them.


## Support dimension and isolation: Round 7 test

The new `SupportDimension` and `SupportIsolation` modules test whether geometric
typing closes the leading-slot choices. **SupportRule alone excludes the swapped boundary-first
example, but does not fix the lepton row or colour multiplier.** Round 8 below
adds full displacement and restoration, which do force the fresh lepton row. No declared
TierLedger multiplicity is used in a proof or selected as an output target.

| Coordinate / account | Existing value proof | Named support dimension | Tier consequence of the upper-bound rule |
| --- | --- | --- | --- |
| Held count / unit event | `unit_price`, OccupancyCost.cost_oneEvent; `family_counts` | 0 | May occur from tier 0; not a new RegulatoryLabels hop coordinate |
| Channel values | Existing RegulatoryLabels channelLabels | 0, parent-fixed reading named | Parent action is still named, not forced by counting |
| Isolated-defect configuration (wire family) | `geometric_values`: sigma=configDim(D,q)=(D-q)+2 | 1 | Forbidden below tier 1; occupation at tier 1 is not forced |
| Own closed boundary (boundary family) | boundary_sphere / euler_eq_two_iff; chi is the sphere Euler characteristic | 2, and a supplied closed-surface witness | Forbidden at tier 1; may be delayed beyond tier 2 |

`geometric_values` reuses one_time and boundary_sphere. The signature and
boundary postulates remain premises of those geometric equalities.
`SupportTyping` names the 0/1/2 support dimensions. It does not follow merely
from finite register cardinalities. The existing RegulatoryLabels sum has
channel, wire and boundary labels only; a held unit is represented separately,
not silently inserted into that hop space.

`SupportRule` is the requested GENERAL necessary condition: an admitted
coordinate needs support dimension no greater than the held-object dimension;
an Euler coordinate also needs a supplied ClosedSurface. A cone's spatial-plus-
time dimension is a separate `ConeDimensionIdentification`: CausalCones counts
lattice events and has no surface complex or topological dimension field.
No actual cone-to-surface realization is derived from the count.

### What the support rule does and does not select

`chi_not_tier_one` proves exclusion at tier 1. `swapped_violates` applies it to
LeadingMultiplicity.boundaryThenWire, ruling out that earlier countermodel.
Fresh counts remove all parent and earlier labels; histories are nested.
Even granting a unit at zero, a closed surface when allowed and the SAME
complete final coordinate set, `examples_obey_support` and `support_not_unique`
prove both examples below valid; `uniqueness_refuted` states the resulting
formal refutation of a forced row:

| Unselected example | New counts at tiers 0,1,2 | Support test |
| --- | --- | --- |
| earliest | 1, sigma, chi | Passes |
| delayed | 1, 0, sigma+chi | Passes; configuration is delayed to tier 2 |
| lateBoundary | 1, sigma, 0, chi at tiers 0..3 | Passes; a positive new boundary count remains at tier 3 |

Thus nesting and support dimension <= d do not force exact dimension d,
nonzero displacement, every coordinate value, or first-eligible occupation.
`not_forced_end_at_two` refutes termination from these premises. The physical displacement/restoration admission is additional input. Round 8
names it generally and derives first-eligible regulation; no separate desired
row or first-eligible equality is assumed. The tier-3 budget reading of LeadingSlots
remains a conditional alternative, not a topological successor theorem. The
hop register contains no next-volume invariant that selects this transition.

`time_excluded` proves configDim already removes q=1 before adding the boundary
configuration. `ParentClockIdentification` separately names equality of a
lepton record's clock map and the parent's. The integer equality alone proves
neither this physical clock admission nor a correction/event price.

### Isolation is not boundary ownership

Catalogue.IsolatedColourPremise constrains the supplied isolated-persistent
predicate to singlets. `coloured_not_isolated` proves its actual contrapositive.
BoundaryPostulate is a predicate on a ClosedSurface; it contains no object,
isolation predicate or boundary-ownership map. Applying it to isolated defects
is a forward physical reading, not its converse.

`isolation_does_not_forbid_surface` exhibits the gap: the catalogue premise can
hold while a non-singlet is supplied with a spherical, postulate-satisfying
surface. To infer no OWN surface requires the explicit
`BoundaryOwnershipIdentification` (only isolated-persistent objects own one).
To exclude a record's Euler contribution additionally requires
`EulerOwnershipIdentification` (that record's Euler support belongs to its
own boundary). Under both, `colour_no_owned_boundary` and `colour_no_chi` prove
the requested exclusions. `ConfigurationExtensionIdentification` likewise
links an abstract boundary extension to ownership; `colour_no_boundary_extension`
then excludes it conditionally. No two specific Fin-5 labels are identified
as the +2 extension by the existing hop register.

These links are admissions, not a derivation of confinement. No catalogue
premise is removed, and no coloured-channel persistence or hadron filter is
changed.

### Own cadence and the colour count

`ColourCadenceIdentification` names a clock on the existing D x Delta grid
and the ColourRecord reference cell. Its physical independence from the
parent clock is still an interpretation. The four-row mixture and one-cell
storage count are reused unchanged; a single trajectory has different
availability, as already proved in AvailabilityAudit.

`row_service_card` counts D opportunities if ONE service per row is supplied.
`cadence_not_count` keeps the same grid clock, reference and four-row mixture
while exhibiting one or D service events. These are countermodels for an
unspecified service law, not proposed physical carrier executions. Neither
availability nor own cadence identifies these events with fresh displacement
coordinates, fixes which rows are serviced or supplies their price. Thus
k(colour,n)=D and its tier independence are **underdetermined**. The missing
object is a counted, tier-indexed, parent-relative colour record execution,
including its row/action map and ownership. No rate, retention cutoff or
numeric multiplier is chosen.

### Consequences and Capacity slot

| Requested consequence | Formal result / missing input |
| --- | --- |
| Neutrino row equals electron row | Under SupportRule alone this needs the same-record identification. Under Round 8 forcing, each admitted record with the same typing and parent has the same fresh lepton_row; physical particle admission stays separate |
| No colour chi term | `colour_no_chi`, conditional on supplied confinement, boundary ownership and record-to-own-boundary links |
| No +2 colour boundary configuration | Conditional `colour_no_boundary_extension`; the actual wire-label decomposition is not supplied |
| Lepton held ladder ends at tier 2 | Not forced by SupportRule alone. Round 8 derives empty later fresh sets and zero coordinate-admission price under Economy; Localization allows new service events on larger cones; the physical budget-branch admission stays separate |
| A Capacity | `capacity_identified` / `A_slot_value`: admitted fresh count times supplied held events in canonical event units |

`fillA` reuses LeadingSlots' exclusive held-execution placement; the other
entries, baseline and physical ownership remain supplied. It does not choose
which support example is a particle record. The eighteen-slot scoreboard
above is updated in place: A Capacity stays N (derived under named input),
with no new slot promoted to unconditional derivation. The status counts stay
2 derived mechanisms, 10 conditional mechanisms and 6 supplied mechanisms;
none of these counts fixes a physical event bill.


## Regulation forcing: may versus must (Round 8)

`RegulationForcing` is the public mechanism; its consequences and nested
accounting files use the same namespace. Two new application premises are
stated once:

- `SupportedDisplaceable`: every coordinate whose named support dimension is
  at most the held-object dimension admits an independent first-order deviation.
- `TierPersistence`: each tier restores every admitted deviation using its
  parent, retained history and current regulation. The availability of that
  parent/history regulation is part of this model admission.

These are not count-fitting rules. Restores reuses RegulatoryLabels.regulate,
deviation and missing_label_fails on the label part, plus the explicit independent
held-unit readout. The unit is not a fourth scalar-hop coordinate.
`restores_iff_coverage` proves that this first-order restoration is equivalent
to coverage of the admitted labels. Full scalar label coverage specializes to
the existing restores_iff logic. No price, physical particle, closed-surface
realization or clock map is supplied by that logical equivalence.

### Fresh forcing and lepton uniqueness

`forced_fresh` combines restoration with the support upper bound and the
existing nested history. A label cannot be regulated before its support can
exist; it cannot be delayed past a tier already required to restore it. Thus

    fresh(n) = {c outside parent | supportDimension(c) = n}.

Under the named support typing, cone dimension and channel-fixed parent,
`fresh_eq_earliest` proves equality with earliest; `lepton_row` gives:

| Tier | Fresh coordinates forced under these premises | Count |
| --- | --- | --- |
| 0 | Independent held-unit readout | unit = 1 |
| 1 | Configuration / wire labels | sigma |
| 2 | Closed-boundary labels | chi |
| n >= 3 | None of this model's non-parent labels remain fresh | 0 |

The counts come from the existing coordinate sets, not TierLedger's declared
table. `earliest_persists`, `full_admission` and the earlier support witness
provide a consistent model. `delayed_fails_persistence` fails at tier 1 on a
wire coordinate; `lateBoundary_fails_persistence` fails at tier 2 on a boundary
coordinate. `missing_tier_witness` gives a residual deviation exactly one via
missing_label_fails, so this is a failure of restoration, not a selected price.
`boundary_required_at_two` also proves a closed-surface witness is required at
that tier in this full-support model; its physical realization remains input.

**Only fresh regulation is unique.** `raw_equality_not_forced` supplies a raw
record retaining all supported non-parent labels, including old ones. It
satisfies full admission, SupportRule and TierPersistence but is not earliest.
Those old labels do not become a second coordinate-admission increment. Their
regulation on newly occupied events can still require execution (Localization). The same theorem
therefore resolves fresh-row underdetermination without claiming raw-record
uniqueness or removing valid tests of the weaker SupportRule alone.

### Termination and the saturated branch

The existing Label has three families (channel, wire, boundary); the separate
held count adds the baseline unit. In this typed model every non-parent family
has support dimension at most two. `all_nonparent_in_history` proves complete
coverage by history for n>=3; `regulation_terminated` proves empty fresh sets.

`EconomyUnpricedEmpty` now takes the set of new executed events. Empty
coordinate admission is only one specialization.
`no_paid_late_coordinate_admission` proves that specialization's consequence;
it replaces the overbroad name `no_paid_late_cone`. Empty fresh names do not
imply an empty execution on a larger region. `Localization.coordinate_price_conflict`
proves the conflict if that admission-only rule is used for spatial service.
lateBoundary's late fresh charge is still excluded by tier-2 restoration.

`within_model_only_saturation` states the exact branch scope: in LeadingSlots'
explicit held-execution/saturated-interface placement, a positive leading bill
with a separately established zero held-execution bill must use saturation, with the budget-level readout B.
Exhaustion of physical sector models by those two branches, a positive occupied
mode and the zero-reserve saturation admission remain physical inputs. The
regulation theorem alone neither selects B nor proves a saturated sector
exists; it supplies no new volume invariant outside this admitted label model.

### Colour: total regulated count versus fresh increments

`OwnCadence` names inequality of actual sector and parent clock maps.
`own_cadence_not_zero_subtraction` shows why inequality alone supplies no
configuration-price dimension: a distinct clock can coexist with one accounted
shared time direction. Zero SUBTRACTED parent time is an extra ownership
identification; it is not a claim that the physical signature has q=0.

`ColourConfigurationIdentification` names the configDim construction with a
boundary-presence term. Given the earlier confinement/boundary-ownership links,
no owned boundary, and zero parent-time subtraction, `confined_colour_configuration`
proves D coordinates. These identifications remain named. `UnanchoredColourFrame`
names an empty parent-fixed axis set. `unanchored_colour_count` and
`colour_total_count` prove D TOTAL regulated labels if all D independent axes
are covered by the admitted restoration/readout. A physical colour frame,
all-axis displacement and restoration map still have to realize that condition;
the scalar-hop labels and clock inequality alone do not provide that map.

The requested constant FRESH count does not follow and is false for the SAME
nested identities. `colour_fresh_not_constant` proves that if all D axes are
regulated at tier 0, new counts are D at zero and 0 thereafter.
`colour_constant_fresh_impossible` states the contradiction with k=D for every
tier. A constant D may describe total current regulation, independent records
at each tier, or fresh tier-indexed execution identities. Round 9 names the regulation-region and coordinate-site execution reading
explicitly: total D coordinates recur on the whole held cone. Their fresh
identities still end after zero; no coordinate reset is inserted. RM=D*Delta (`grid_consistency`) is only
a grid consistency check, not a derivation of this record or its rate.

### Nested cone accounting remains a correction-level choice

`cone_events_nested` embeds the k-spatial-dimensional cone into the next one
with the added coordinate x=0, for both existing shapes and every period.
`nested_event_count` proves no lower events are lost by the embedding.
LeadingSlots.cone_nesting already includes the point-to-time-line step.
These are event-set inclusions, not identities of executed primitive work.

Let U be the upper provision and L the lower record's admitted event-priced
execution. All accounts below use the SAME baseline U:

| Ownership / execution | Added provision | Saving relative to U | Net ledger |
| --- | --- | --- | --- |
| Separately executed lower copy | L | 0 | U + L |
| Parent already maintains the lower execution | 0 | L | U - L |
| Same execution, same payer, remove a duplicate booking | L | L | U |

`nestedLedger` and `nested_ledger_values` prove the additive and same-payer
accounts. `parentCreditLedger` and `parent_credit_value` give the genuine
parent-funded credit. `nested_ledgers_consistent` and `parent_credit_consistent`
prove funded savings with nonnegative primitives; the credit uses old subset
new and the additive, nonnegative cost. `added_vs_credited` gives their exact
difference 2L. Merely removing a duplicate lower provision leaves U, not U-L.

`shared_union_account` reuses LedgerSigns.union_cost/inclusion-exclusion for
actual nested structure. Distinct tagged executions and identical shared maps
witness the two identity contracts. `NestedOwnershipIdentification` names
actual primitive sharing; `NestedFundingIdentification` separately requires
that parent-paid identities cover the lower execution. Geometry alone proves
neither a payer nor free maintenance/coordination. Choosing which account
represents the physical execution remains a correction-level assembly input.
No account or correction amount is selected from data or declared ledgers.

### A Capacity and the scoreboard

`forced_fresh_admission_slot` (renamed from `forced_A_slot`) is the earlier
fresh-label admission calculation. It does not price the full recurring
regulation domain. `Localization.localized_A_value` fills that domain's A
Capacity slot under the named locality and service contract. A remains N;
the other seventeen slots remain supplied to this constructor. The mechanism
scoreboard still has 2 derived, 10 conditional and 6 supplied entries, with
no change to a numeric ledger or to `slotStatus`.

## Localization: when a coordinate starts versus where it is regulated

`Localization` and its Provision/Economy/Floor companions use the existing
point, worldline and one-spatial-dimensional area cone, embedded by x=0 in the
same event space. The tier domain is the existing four-value Tier type. The
hypothetical tier-3 full cone remains available for geometry tests; budget
saturation does not require it.

| Question | Mechanism / named input | Result |
| --- | --- | --- |
| When does a label start? | RegulationForcing's support + full displacement + restoration | Fresh dimension layer: unit, sigma, chi; none later |
| Where is an owned-boundary label regulated? | `LocalizationByBoundary` | Its support sub-cone: point, x=0 worldline, area |
| Where is a boundary-free label regulated? | Same named locality rule | Whole held cone, once admitted |
| What is paid? | One occupied coordinate-site service at unit event price | `regulationEvents`, `provision`, `regulation_currency` |
| Where is the reference stored? | ColourRecord's named reference cell / colourSymmetric value | One designated cell, separate from regulation location |

`region_is_held` proves each supported region lies inside its held cone.
`localized_card` and `delocalized_card` give its exact size.
`single_site_storage_compatible` witnesses compatible fields for the existing
reference-cell contract and the regulation-region contract. This is logical
compatibility; it supplies no transport, read schedule, word width or signal
propagation mechanism. Storing a reference does not make its correction domain
single-site.

| Record / tier | Raw provision (all current regulation) | Optional parent-funded lower credit |
| --- | --- | --- |
| Isolated, 0 | 1 | None |
| Isolated, 1 | 1 + sigma Delta | Full tier-0 credit leaves sigma Delta |
| Isolated, 2 | 1 + sigma Delta + chi Delta^2 | Full tier-1 credit leaves chi Delta^2 |
| Boundary-free colour, 0 | D | Unselected |
| Boundary-free colour, 1 | D Delta | Unselected |
| Boundary-free colour, 2 | D Delta^2 | Unselected |

`isolated_provisions`, `colour_row` and `isolated_credited_variant` prove these
counts from event sets, with no declared particle multiplicity table. Boundary
ownership, the earlier D-axis restoration contract, physical occupation and
one service per coordinate-site remain named. A joint correction serving
several coordinates needs its own sharing contract. eta/payload dilution and
retention remain separate currency rules; no eta is inserted in this raw floor.

`no_new_names_but_new_events` proves the colour line enlargement is nonempty
even with zero fresh coordinate names. Thus event-based Economy permits its
positive service price. This revises the earlier admission-only termination
reading, rather than keeping two incompatible pricing rules.

### Shared generation cone is a floor; saturation can sit above it

`GenerationSharesCone` is the named lower bound M_A >= P on the generation's
regulation cone. It takes a supplied generation-to-tier map. GenerationIndexBridge
certifies index bijections but does not select a physical family ordering;
that missing map is explicitly required here. No particle assignment is inferred.

Under `LinkEventBudget` at the canonical causalCoupling, the existing PM-derived
VEV-ratio and sqrt bounds prove

    D Delta^2 < B,       46 < B / (D Delta^2) < 47.

`pm_budget_ratio` uses JointConstants' geometric bounds; no measured scale or
particle value enters. `zero_reserve_above_colour_area` combines this with
LeadingSlots.zero_reserve_mass. A zero-reserve record mapped to the third
(area) cone therefore lies strictly above its floor: saturation, not a second
cone charge. `equality_incompatible_with_zero_reserve` excludes M=P whenever
P<B. A positive reserve alone also permits matching (`positive_reserve_can_match`),
so neither the charm shift nor a non-saturated charm coupling is determined.

There is a second accounting conflict: `floor_credit_conflict` proves that
M=P-credit with positive credit violates the uncredited floor M>=P. The
credited variant remains a valid parent-funded account, but cannot by itself
be the whole mass under GenerationSharesCone; compensating provisions or a
different full-account interpretation would be needed. Neither is selected.

### Leg probes and the A slot

`leg_probes` records isolated active-coordinate counts with the unit
(1, 1+sigma, 1+sigma+chi), and without it (0, sigma, sigma+chi).
`colour_leg_probe` records D axes or 1+D if a separate held-unit tag is added;
axis zero is not a unit to subtract. No probe is selected as a physical node
leg count or Toll price.

`Localization.fillA` replaces only A Capacity by the event provision.
`other_slots_supplied` preserves the other seventeen entries. A stays
**derived under named input**: locality, boundary/frame ownership, unit service,
occupation/currency and generation-cone admission still require mechanisms.


## Corrections I: rates, coupling legs and the event unit

The `Corrections` module and its Weak/Toll/Unit companions add no measured
inputs and compare no declared particle ledger. Standard decay formulas enter
through named rate laws, with the existing PM allocation formulas as inputs.

| Correction / issue | Mechanism and proved result | Named / open input |
| --- | --- | --- |
| Refresh duration | Natural-unit phase law u*T=1 gives T=1/u; one refresh phase event has canonical cost one | `NaturalRefresh`: physical phase-clock/unit calibration, no clock in seconds derived |
| Retention | `RefreshRetention`: w=exp(-Gamma); finite Gamma gives w>0 | Exponential survival model, Gamma in event units |
| Above-threshold weak channel | Width strictly increases above M; Gamma(M+20000)>=50; all larger masses have w<=exp(-50) | `TwoBodyWeakWidth`: one massless daughter plus vector M, with PM fermi and wMassSquared at unit mass |
| Budget-point rate test | Gamma(B)>=3000; w<=exp(-3000) | Named rate law and the same B=vevRatio/sqrt(2) event calibration; physical budget-level record still requires admission |
| Approximate saturation | reserve/P<=exp(-c)*refreshCost/P and 0<=B-M<=B*reserve/P<=B*exp(-c)*refreshCost/P | ReserveMarginIdentification, nonnegative correction cost, positive incident load, admissibility and MassConsistency |
| Weak-only record | Gamma<=eps gives w>=exp(-eps) | No rate assigned and no binary retained-cell rule |
| C Toll | Per-unit carried load T=7a/(1-a); total P*T; fixed point T=7a+a*T | ChannelIsIdentity full template, SubstrateLegIdentification, event load and primitive ownership |
| Nested account | Floor iff mass=provision+nonnegative correction | Full-regulation floor admission; a bare positive credit cannot lower the whole mass below it |

### Retention, finite rates and funding

`CorrectionsWeak.profile_derivative` proves the requested derivative
3*(m^6+M^4*m^2-2*M^6)/m^4, positive for M>=0 and m>M. Certified rational
bounds on the canonical alpha, PM VEV, pi and square roots prove the two rate
thresholds. No experimental mass or width is used. The massless-daughter law
is named and only asserted above threshold. The small massive-daughter
estimate appears only as a diagnostic note under an additional named rate
law, and is not a certified input to any retention theorem.

`approximate_saturation` never sets a finite survival weight to zero. Its
budget specialization is a rate evaluation at B, not a proof of existence or
uniqueness of a self-consistent physical mass. For an actual mass below B the
rate must be evaluated at that mass; `threshold_retention` gives the uniform
exp(-50) bound when its threshold holds. A physical top identification is still
input. Weak-only records receive a lower retention bound, without a chosen rate.

Toll and reserve cannot silently use the same money twice. If C's full Toll
is drawn from the SAME retained reserve for incident load P,
`toll_reserve_constraint` requires

    7a/(1-a) <= exp(-c) * refreshCost / P.

Thus exponentially small retention does not excuse an already admitted
positive Toll. Actual load/funding and correction cost must satisfy this
constraint, or the purported same-reserve identification fails. Existing
MassInterfaceLedger prices the paid draw and UNUSED reserve separately.

### Seven coupling legs and the scalar's full template

`ChannelIsIdentity` fixes a supplied record/channel indexing convention and
its identity along the hop. It also explicitly identifies the coupling repair
set with all wire and boundary template values. Under that contract,
`fermion_legs` gives L=sigma+chi=7 for every tier. Bare identity alone permits
a completely constant hop (`bare_identity_not_leg_count`); it does not derive
full displacement or repair support. The seven-leg result is conditional on
the admitted restoration template, not on an identity count alone.

`scalar_fermion_consistency` proves nu+(sigma+chi)=23=label_count; Catalogue's
existing channels_per_generation certifies the sixteen identity channels.
This does NOT delete scalar channel labels or prove zero channel deviation
on the link: `channel_link_deviation` exhibits a channel deviation of one.

`ReflectionOwnership` interprets SectorLedger's named ownership Prop using
actual disjoint A/C primitive execution sets and puts reflection in C.
`assembly_A_booking_double_spends` forbids charging those SAME primitives to
A as well. A regulated-coordinate probe is not itself an identity map; equal
counts can describe disjoint operations. The physical interpretation remains
named rather than inferred from an opaque Prop or a numerical coincidence.

`fillCToll` fills only C Toll via the existing reflected-load event currency.
`other_slots_preserved` retains every other supplied slot, including A's
localized Capacity floor. C Toll remains N in the eighteen-slot mechanism
scoreboard; the totals stay 2 D, 10 N and 6 S. Load P and the remaining
Margin/Protocol bills are not silently set to zero.

### Unit normalization before assembly

OccupancyCost.cost_oneEvent=1 fixes the currency; the physical electron's
microscopic decomposition is still a named unit calibration. With a provision
ALREADY equal to one canonical event, adding positive Toll makes more than one
event (`extra_toll_conflicts_with_unit`). Two readings remain conditional:

| Reading | Consistency requirement | What is not forced |
| --- | --- | --- |
| A: electron's total defines the unit | Raw-to-event exchange q=1/(1+T_e), giving m_f=(provision_f+T_f)/(1+T_e) | The raw entries cannot simultaneously be those same already-normalized event entries. Derive a common primitive calibration or a unit decomposition that includes Toll; transform all dimensional inputs consistently |
| B: no tier-zero coupling legs | `TierZeroNoCoupling`, or a separately justified execution exception | Contradicts the same all-tier ChannelIsIdentity contract if that coupling is required at zero. Neither currency nor tier label derives the exemption |

`ratio_reading` proves A's algebra under `ElectronNormalization`.
`no_zero_leg_exception_under_identity` gives B's conflict with the all-tier
contract. `currency_does_not_choose_exemption` witnesses both occupancy policies
with the same phase/event conversion. `included_toll_requires_split` states
that a unit already including Toll needs a remaining provision 1-T_e.
No rescaling, compensating saving or tier-zero exception is selected by data
or a target ledger. This physical unit/execution decision is required before
assembly; neither reading follows from OccupancyCost alone.


## Corrections II: active legs, Protocol tests and a conditional Margin

| Item | Proved result | Named / open input |
| --- | --- | --- |
| Isolated active legs | LegActivation (only-if) gives L0=0, L1<=sigma, L2<=sigma+chi; CompleteLegActivation gives exactly 0,5,7 | The converse that every restored coupling coordinate activates a leg is extra, not hidden in “only if” |
| C Toll | T(n)=L(n)*a/(1-a), per unit carried event load; tier zero is zero under only-if alone | Actual activation, SubstrateLegIdentification and the same primitive ownership/funding as round 10 |
| Colour legs | Boundary-free D-axis record permits 0 through D active axes; full activation gives D at every tier | No existing map identifies those four record axes with the scalar-hop coupling labels. No count is selected |
| Protocol | Wall fundamental mode has pi per refresh; full signed return is 2*pi over TWO refreshes | Phase origin, identity readout, priced cycle/frequency, baseline and actual removed work remain inputs |
| Margin | margin(P)=Delta*marginTerm/P=1/(7998*P), positive and decreasing | MarginQuantum W=1 event, MarginRadius R=P, refresh model ticks=Delta and vacuum scalar as correction price |
| Unit | Raw point total is 1+margin(1); ratios send that total to cost_oneEvent=1 | A common raw-to-electron exchange is named. Every floor, event price and dimensionful rate input must transform consistently |

The held unit is not a hop label and channels remain parent-fixed in the
forcing model. `restoredLegs` uses current retained support, not fresh admission:
wire labels remain active at tier two. The single complete-support rule gives
the row 0,sigma,sigma+chi, with no tier-zero exception. A logical limitation
is recorded by `only_if_not_exact`: the requested implication alone admits
both no reflections and full restoration reflections. The round-10 all-tier
seven-leg contract cannot describe that same tier-zero execution
(`old_all_tiers_not_active`). It remains a full-template mathematical audit,
not a second canonical physical activation law.

### Protocol candidates and their support checks

`DynamicalPricing` is a named baseline decomposition: uncoordinated provision
contains dynamical plus structural work; a coordination saving removes the
structural part once. The resulting price is dynamical. Subtracting a geometric
phase from an account already pricing dynamical work would need a different
baseline. `merging_lowers` bounds attempt counts only; no number of radians,
removed operation price or physical phase origin follows from that bound.

| Candidate | Support | Clock / result | Status |
| --- | --- | --- | --- |
| P1: orientation/projective return | 1, with a realized held path | The 86-cycle fundamental mode gives pi in Delta ticks; its phase factor is -1. A projective readout may identify the sign | Conditional structural saving: wall eigenphase alone is not proved geometric |
| P2: full signed/double-cover return | 1, with a realized held path | Full return gives 2*pi in TWO refreshes; its per-refresh average is pi. Charging 2*pi every one refresh contradicts that same mode/clock | A different removed-work cycle/price/frequency would need an explicit bridge |
| P3: boundary covering | 2 and owned closed boundary | GaussBonnet plus degree-one curvature/solid-angle and SpinHalfHolonomy identifications gives phase pi*chi | Conditional on actual covering/support realization, unwrapping, baseline and event-price bridge |

`identity_readouts` exhibits both projective and signed readouts of the same
orientation orbit of two. `state_identity_card` selects neither readout.
`phase_origin_not_identified` exhibits the same phase total with different
origins. `funded_candidate_accounts` shows that zero, pi and 2*pi are consistent
abstract credits under suitable priced decomposition; it does not identify
them as the same one-refresh wall phase. No P1/P2 credit is forced.

The scalar GaussBonnet and SpinHalfHolonomy equations alone do not encode a
parameterized Gauss map or a dimension theorem (`scalar_data_do_not_force_dimension`).
`CoveringSupportIdentification` names the link to an actual restored boundary
coordinate. With SupportDimension.SupportRule it gives two held parameters
and an owned surface, excluding tier one; tier two is support-eligible but no
surface embedding is constructed from a finite cone. A spherical boundary
has chi=2 under the existing BoundaryPostulate.

Solid angle modulo 4*pi gives the same spin-half phase factor after a 2*pi
phase shift (`angle_branch_ambiguity`) but a different unwrapped amount.
MassCurrency sums per-tick principal readings on its admitted branch; it does
not price arbitrary whole-loop winding or choose a geometric decomposition.
An unwrapped, clocked execution/price bridge is needed for any such saving.

Tier zero has no supported path/boundary candidate. Colour with no owned
boundary has no P3; P1/P2 can be support-eligible from tier one only if an actual
return path is admitted. Colour axes and a held cone alone supply no return
path or structural phase. At tier two, addition versus replacement of path
and boundary credits needs primitive overlap/ownership: neither is selected.
`fillProtocol` therefore remains a conditional constructor, not a selected
physical saving or a silently zeroed open slot.

### Margin, event owners and ratio normalization

`margin_reading` uses the four named inputs explicitly. The MinimumMargin
optimal correction has gain 1/P for P>=1. `margin_bound` proves

    0 < margin(P) <= Delta*marginTerm = 1/7998 < 0.00013 events.

No finite record size proves W=1 or a viable radius equal to that size.
`fillRecordMargin` assigns one correction to one supplied subsystem owner;
it does not copy that same event into A, B and C. Independent records need
their own disturbance/ownership admission.
The proved Margin-versus-Toll inequality also forbids funding a unit-load
positive Toll solely from a reserve no larger than this correction Margin.
The correction-price and C-reserve identifications cannot be combined
automatically; actual funding must be checked, as in round 10.

`ratio_unit` sends the raw electron total 1+margin(1) to one and derives a
common conversion q=1/(1+margin(1)). This is a named physical calibration,
not an identity asserting that the original complete one-event price also
includes an extra positive Margin. `raw_unit_still_differs` retains that
conflict. Floors must scale too (`normalized_floor`); even a positive raw
Margin can fall below an unscaled floor after division
(`unscaled_floor_counterexample`). No price or raw definition is changed.

### Open Map and the correction scoreboard

A universal -chi credit makes the point account negative
(`universal_chi_credit_negative`). A credit restricted to regulated boundary
labels gives tier one zero and tier two chi. Neither sharing execution or
funding policy follows from these tests; Map is the next open round.
For admitted nonzero candidates, the order-one pi/chi credits exceed active
Toll (about 0.037 at tier one, below 0.052 at full isolated support), which
exceeds the conditional Margin bound. This is PM arithmetic, not particle
data. A Protocol/Map candidate may be absent, so that hierarchy is not a
universal ordering of actual corrections. At the point tier the strict
ordering reverses: positive Margin exceeds zero Toll
(`point_margin_exceeds_toll`).

C Toll, Protocol and record Margin remain N under their listed contracts.
The eighteen-slot mechanism scoreboard remains 2 D, 10 N and 6 S. Their new
values are functions of the admitted active set, chosen phase execution and
record provision/owner; there is no completed physical assembly or data test.


## Boundary credits and conditional interval assembly

### Map: configuration reference data versus Euler support

`BoundaryCredits.configuration_split` gives configDim=(D-q)+2, q=1 and sigma=5.
A finite coordinate split witnesses three position slots plus two extra slots;
it does not select a physical chart or two actual sphere points.
`BoundaryReferenceShared` names an injective attachment of two reference data
to configuration coordinates, their vacuum parent ownership and unit event
price. Every such coordinate is restored from tier one, under the existing
support/restoration model. These reference data are distinct from the Euler
labels in `regulatedBoundary`, which start at tier two.

| Record | Boundary-reference credit | Reason / admission |
| --- | --- | --- |
| Isolated tier 0 | 0 | No attached configuration reference coordinate is restored |
| Isolated tier >=1 | 2 | Two required reference identities already maintained by the parent |
| Boundary-free colour | 0 from this mechanism | No owned boundary-reference attachment is admitted |

`credit_bound` proves credit<=parent price=mapTerm; active sharing exhausts it.
`one_reference_shared_once` reuses SectorMap.shared_once, so the same parent
identity is not multiplied by the number of tiers/users. The point total stays
positive, while tier-one credit is nonzero. Other colour references or parent
sharing are not thereby zeroed.

The sharing argument counts two reference-coordinate identities. Its general
surface reading is a constant two under that same chart/coordinate contract,
like intrinsic surface dimension; it is not the Euler valuation chi(S).
An Euler reading instead gives chi(S), which is zero for a torus and can be
negative, and therefore cannot generally be a count of positive-price shared
references. BoundaryPostulate makes chi(S^2)=2, where the two readings agree.
Their numerical equality on a sphere does not identify the mechanisms.

### Protocol consolidation and the remaining admission

P1's pi per refresh equals P2's 2*pi divided by TWO refreshes. This clock
consolidation is proved, but the prior wall eigenphase still has no derived
geometric-origin/removed-work pricing bridge. `BoundaryProtocolPricing` names
that remaining admission. RegulationForcing certifies fresh Euler support at
tier two. Adding its phase requires distinct, this-payer Protocol executions;
retaining a lower record alone proves neither identity nor non-overlap.

| Row type / accounting | Map | Protocol credit | Toll | Margin | Governor price |
| --- | --- | --- | --- | --- | --- |
| Isolated point | 0 | 0 by support | 0 by only-if activation | 1/7998 under named laws | Not derived; point closure is an extra account admission |
| Isolated line | 2 shared | pi under structural pricing | sigma*a/(1-a) under complete activation | 1/(7998*held provision) | Residual event-price input |
| Isolated tier 2, lower path kept | 2 shared | pi+pi*chi under distinct execution ownership | (sigma+chi)*a/(1-a) | Same held-radius law | Residual event-price input |
| Isolated tier 2, parent-funded lower path | 2 shared | pi*chi; no duplicate parent path credit | Same active support price | Held radius, not signed net cost | Residual event-price input |
| Colour | 0 from boundary sharing only | 0 only under BoundaryOnlyProtocol; otherwise bounded extra credit is an input | 0..D admitted axes, coupling map named | Held-radius law | Residual event-price input |
| Saturated total | All corrections must already be allocated inside the total budget | No extra duplicate budget charge | Allocation open | Allocation open | Allocation open |

`state_identity_card` is a generic two-orbit cardinality theorem. It does not
say that its symmetry is boundary orientation, nor that this is the only
invisible merger. `no_boundary_not_no_symmetry` exhibits a colour-label
permutation with an invariant readout and a two-element orbit. Ownership plus
`BoundaryOnlyProtocol` gives zero colour credit; ownership alone does not.
No route in the current tree derives a nonzero priced colour Protocol either.
Without a cap on other admitted symmetry prices there is no finite universal
lower endpoint (`unbounded_unknown_credit`).

### Nested accounts: three different widths

Let U=1+sigma*Delta+chi*Delta^2 be the full upper regulation provision and
L=1+sigma*Delta the full lower record. The existing Localization/NestedAccounting
contracts prove the following distinct accounts:

| Comparison | Capacity difference | Additional physical input |
| --- | --- | --- |
| U versus parent credit U-L | L | Genuine lower funding, not merely removing duplicate booking |
| Separate lower copy U+L versus U-L | 2L=2*(1+sigma*Delta) | Separate execution versus parent-maintained lower execution |
| Wire-only A+S versus A-S, A=1+chi*Delta^2, S=sigma*Delta | 2S | Additional unit-paid-once and wire-only lower billing convention |

Thus 2*sigma*Delta is NOT the width of the existing full-record accounts.
`wire_only_width` proves it only for the additional wire-only convention.
A wire credit below U also conflicts with the uncompensated GenerationSharesCone
floor unless other provisions or a different full-account reading compensate.
The accounts remain consistent monetary comparisons, not simultaneous physical
mass identities under that unchanged floor.

### Interval convention and canonical endpoints

`IntervalConvention` supplies a finite colour Protocol cap H, a top loss bound
E, and residual price bounds r_lo(row), r_hi(row). Those bounds include unpriced
Governor/other work and non-boundary sharing; they are not selected constants.
Colour retention weights and active counts vary independently per row. The
finite account hull includes wire-only keep/credit, full lower separate/credit,
and same-payer U. The held radius used for Margin does not change with a credit.

All raw endpoints below are divided by the SAME positive electronTotal.
Floors and every price must use that same exchange, as normalized_floor proves.

| Included row | Raw low / high | Unresolved widths |
| --- | --- | --- |
| e | electronTotal / electronTotal | Exact only under point-account closure; normalized endpoints are 1 |
| mu | line total+r_lo / line total+r_hi | Residual prices; line total includes the named Map, Protocol, Toll and Margin |
| tau | A-S-2-(pi+pi*chi)+T7+margin(U)+r_lo / U+L-2-pi*chi+T7+margin(U)+r_hi | Outer hull across all listed accounting contracts and path-credit ownership; capacity hull width=1+3*sigma*Delta, with an additional pi Protocol envelope |
| d, s, b | P-H+margin(P)+r_lo / P/eta+T_D+margin(P)+r_hi, P=D,D*Delta,D*Delta^2 | Retention w in [0,1], 0..D active legs, 0..H extra Protocol, residual prices |
| t | max(0,B-E) / B | Actual loss admission; Corrections requires rate/reserve/price/load hypotheses before supplying E |

eta remains the derived full-retention payload endpoint, separate from P.
No lifetime cutoff or full allocation is chosen. The budget rate evaluated
at B does not prove a self-consistent top mass or fix its free correction-cost
factor. The saturated row uses a TOTAL budget readout, not B plus another copy
of the corrections. u and c have no included-row constructor: first-generation
floor/charm shift and the physical generation-family map remain open.

`every_choice_in_interval` proves closed-interval containment for EVERY choice
in this explicitly bounded account family. EP Values exports ONLY the new
`boundaryIntervalLo` and `boundaryIntervalHi` functions, with their convention
parameters exposed. No defaults, measured values, point predictions or e8p
changes are supplied this round.

### Readiness limit and premise manifest

BoundaryAssembly's module docstring collects the required physical admissions
in one place: occupancy/family/isolation; reference sharing and parent funding;
activation/coupling/cadence/ownership; structural Protocol/covering/overlap;
Margin noise/radius/clock/price/owner; payload retention; bounded residual and
extra symmetry prices; top rate/loss readout; common electron calibration.
`SixPillarReading` additionally requires all six ACTUAL event sources and their
net reading. `complete_reading_covered` transfers the interval theorem to such
a supplied reading; it does not derive those sources.

The requested unconditional all-six physical readiness is blocked:
`five_fixed_do_not_price_governor` changes Governor by any nonnegative event
price while leaving the other five slots fixed. The previous gain/depth
mechanisms supply no such price or bound. Unbounded extra symmetry prices
similarly block an unconditional finite colour interval. The financial
scoreboard therefore remains conditional: 2 derived mechanisms, 10 under
named inputs, 6 supplied; no absent execution is priced as zero. Comparison
in e8p next round must expose these interval parameters and conditions.


## Locked boundary convention and the one official comparison

`BoundaryClosures`, `BoundaryRates`, `BoundaryTop`, `BoundaryConvention` and
`BoundaryCertificates` define the conditional six-role execution model before
any measured comparison. Earlier open interval functions remain generic audits;
they are not competing official predictions. The new canonical Values interface
is tierLadderBounds with its per-row tierLadderPremises metadata.

### Mechanism closure status

| Item | Formal result | Physical identification still needed |
| --- | --- | --- |
| Nested execution | Localization puts the lower services inside the upper service set. If these are the same primitive execution, disjoint separate booking fails; a duplicate lowers maximin margin. wireKeep already equals U. | SingleExecution / actual primitive identity. Geometry does not exclude a tagged second copy by itself |
| Nested credit | NoNestedFunder plus nonempty credited services excludes a maintaining-holder subset, hence both credit cases | NoNestedFunder: vacuum reference storage is not defect sigma regulation. A scalar mapTerm does not prove the parent/other-holder absence |
| Canonical tau | The admitted same-payer account has U=1+sigma*Delta+chi*Delta^2 and keeps its path | Structural Protocol baseline/ownership remains the earlier named admission |
| Governor | Any viable restriction of an identified minimal required service provision is the identity; its additional removable-transition saving is zero, for every record type | MinimalRegulation: actual paid coordinate-site services equal required services; Governor is this removal-price reading in the six-role model, not an arbitrary unpriced controller. TierPersistence alone is not a clocked service-demand law |
| Colour retention | Named nine-channel contact weak bound plus PM Fermi inputs gives Gamma<=0.0000004 for 0<=m<=7500; survival is at least exp(-0.0000004) | ThreeBodyWeakBound and RefreshRetention. No free coloured asymptotic state or weak-only channel admission is inferred |
| Colour payload | Full eta endpoint with explicit error P*0.0000004/(RM*eta^2) | Uniform payload and event-load/currency identification; retention is not set exactly to one |
| Colour Toll | Three position wires, sigma-chi=D-1; no boundary-point or Euler labels in this coupling set | WireLabelsAreConfiguration and complete position-wire activation; the independent cadence/time coordinate is not a scalar-hop wire |
| Colour Protocol | Zero at tier zero; from tier one the only open structural credit is [0,pi], P3 absent | Physical P1 identification and the exhaustiveness of this admitted Protocol family. No endpoint is selected |
| Top | Actual-mass bootstrap: small retained correction reserve puts the mass above threshold, then Gamma>=50 puts it within one event of B, then Gamma>=3000 gives loss<=50/2^400<1e-100 | Unit incident load, retained-Margin reserve, actual-mass TwoBodyWeakWidth, admissibility and MassConsistency, Gamma>=0, record radius>=1. Toll is separately funded, not also drawn from this tiny reserve |

No ColourGovernorZero premise existed to retire. The general minimal-regulation
restriction theorem supplies the zero saving in the specified model instead.
It does not contradict the earlier arbitrary-Governor ledger counterexample,
which lacks this execution/price identification. No additional unclassified
sector expense is silently declared proved absent: six-role execution scope,
disjoint ownership and complete price reading are listed premises.

### Final pillar table in the locked model

| Included row | Capacity account | Map saving | Protocol saving | Toll | Margin | Governor |
| --- | --- | --- | --- | --- | --- | --- |
| e | 1 | 0 | 0 | 0 | 1/7998 | 0 under minimal service reading |
| mu | 1+sigma*Delta | 2 | pi | sigma*a/(1-a) | 1/(7998*held provision) | Same reading |
| tau | U, same payer | 2 | pi+pi*chi | (sigma+chi)*a/(1-a) | Same law at U | Same reading |
| s,b | P/eta with bounded retention error, P=D*Delta or D*Delta^2 | No owned-boundary credit | [0,pi] | 3a/(1-a) | Same law at P | Same reading |
| t | Total budget reading B with the proved tiny loss | All corrections allocated inside total, not added again | Same total allocation | Separate funding required | Retained correction/reserve bridge | Minimal reading; no second budget credit |

All raw totals are divided by electronTotal=7999/7998. This common physical
calibration, including clocks and dimensionful rates, remains explicit. The
strange and bottom upper endpoints certify the low-mass range needed by the
weak-width law. The rational certificate rounding is not model uncertainty.

### Locked predictions (electron units; no measured input)

| Row | Certified enclosure | Structural status |
| --- | --- | --- |
| e | 1 | Defining normalized unit |
| mu | [210.86879771, 210.86879772] | Point, certificate rounding only |
| tau | [3902.13878971, 3902.13878972] | Point, certificate rounding only |
| s | [169.86507016, 173.00627048] | Protocol interval plus certified finite-retention error |
| b | [7435.20227224, 7438.34348955] | Same interval mechanism |
| t | [340669.6039, 340669.6040] | Budget point with loss<1e-100; certificate precision limited by existing VEV/sqrt bounds |
| d,u | Not derived | First-generation Economy kernel is zero at this order; the D/eta resource floor is not a mass prediction |
| c | Not derived | Charm shift/held-tier identification remains open |

These arithmetic results are unchanged if they differ from an approximate
internal check. In particular the top enclosure is 340669.6039..6040 rather
than the approximate integer 340669. No premise or value is tuned to it.

### Premise manifest and comparison lock

The per-row tierLadderPremises list is canonical metadata. It includes held-cone
occupation/localization and family labels; single primitive execution and
NoNestedFunder; minimal paid-service Governor pricing and six-role scope;
BoundaryReferenceShared; structural Protocol/covering ownership; complete
activation; MarginQuantum/MarginRadius/clock/vacuum price; common electron
calibration; and row-specific colour wire/rate/payload or top rate/reserve/load
admissions. Conditional predictions are not a proof of those physical premises.

The official comparison uses the pre-registered PDG 2024 mass convention in
[the e8p module](../../tools/e8p/E8PConstants/PMElementaryParticles/TierLadderPredictions.lean).
Measured values and results live only in tools/e8p. Source hashes are frozen
before references/evaluation, and no source value or premise may change after
that comparison. The report is [e8p_output.txt](../../tools/e8p/e8p_output.txt).
Every quark comparison is labelled scheme-dependent; the bottom pole estimate
is printed alongside the prescribed running-mass comparison. No aggregate
score or interpretation is assigned.


## Tier Ladder v2: configuration boundary in Subsystem C

V1 is permanent (commit c0ff3d3): its theorems, premises, Values exports and
saved report are unchanged. V2 supersedes its physical interpretation in new
modules. Provenance is explicit: Error 1 was noticed with the v1 muon miss in
view. Its justification is PM-3 section 3, System 5's stabilization of local
topological-defect boundaries, not the comparison. The paper itself calls the
unit-floor interpretation a spectral hypothesis.

| Subsystem | Object | Tier dependence | Status |
|---|---|---|---|
| A | Held spacetime cone, unit/configuration line | Held dimension and execution matter | Tier-one line conditional; no derived fresh isolated tier-two layer after reassignment |
| B | Colour record and retained reference cell | Weighted survival/payload | V1 contracts retained |
| C | Mass interface INCLUDING the defect's configuration-space S^2 | Owned-boundary terms from configuration restoration at tier >=1, once | Named BoundaryStabilizedByInterface, full activation, geometry/clock/pricing and overlap contracts |

SupportRule is generic; its cone reading needs ConeDimensionIdentification.
P3_not_tier_one also needs CoveringSupportIdentification attaching the cover
to that cone's increment. Neither says a defect's own configuration boundary
is a spacetime-path covering. BoundaryInterface keeps those spaces distinct.

| Row | V1 account | V2 account/change |
|---|---|---|
| e | 1+Margin(1), used as divisor | ElectronIsMarginFloor: complete unit=1, no second Margin |
| mu | Separate unit, five legs, path pi, v1 divisor | sigma*Delta-chi-pi*chi+seven-leg Toll+Margin(lowerRecord); no separate existence bill; divisor 1 |
| tau | Same-payer upperRecord, kept path plus boundary | EXCLUDED: chi*Delta^2 used the boundary family now assigned to C; new A-side leading provision absent |
| s,b | Raw colour account divided by v1 electronTotal | Same RAW account, bounded retention and [0,pi] Protocol; divisor 1 |
| t | Total budget/tiny-loss divided by v1 electronTotal | Same total budget/tiny-loss; divisor 1 |
| u,d,c | Not derived | Unchanged |

UnitSubsumption proves the inconsistent separate unit bills in the old isolated
and colour templates. An added Unit state factor adds no distinctions. The
physical price consequence remains ConfigurationImpliesExistence, with Economy's
strict duplicate-bill penalty; topology alone does not imply configuration.
ElectronIsMarginFloor absorbs the electron correction. It does not determine
other records' W/R. Their existing Margin law and held-radius arguments remain:
removing a charge does not derive a different viable radius. The certified
non-electron rows lie above 131 events, so Margin is less than 1e-6 relative.

| Attempted reading | V2 status |
|---|---|
| Two walls give two independent 2*pi spin returns | Rejected: a single mode's two-wall vector acquires one overall minus sign under a 2*pi spin rotation (`two_walls_one_sign`), not a phase price per component. The existing wall fundamental mode still takes two refreshes for its signed return |
| Tier-one legs restricted to sigma | Superseded: it applied the held-cone boundary support to C's configuration-boundary execution |
| P1 alone at tier one | Superseded by admitted per-refresh boundary holonomy pi*chi. GaussBonnet, degree-one configuration cover, SpinHalfHolonomy and pricing remain named |
| P1 added to the full holonomy | Not forced. BoundaryHolonomyOwnsPath is the explicit primitive overlap needed to count it once. Scalar phase prices admit overlapping and disjoint examples |
| Tau chi*Delta^2 from the old fresh layer | Underived after the same boundary family moves to C |

The boundary-reference credit remains chi once under BoundaryReferenceShared.
Colour has zero OWNED-BOUNDARY contribution, retaining its separate three-wire
node Toll and bounded non-boundary Protocol; no symmetry is silently removed.

TierTwoGap proves A's reassigned fresh layer is empty and the old layer cannot
simultaneously be disjointly owned by A and C. It proves zero ADMISSION price
under the corresponding Economy contract. It also gives an execution-Economy
counterexample: no fresh names need not mean no newly regulated events.
Therefore the requested no-paid-tier-two-cone conclusion is blocked without
an additional execution law; tau remains excluded rather than given zero mass.
CausalCones has no disk/circle cell-complex realization. Triangle/boundary Euler
arithmetic is checked, but Euler 1/0 for the actual held cone is not proved.
causal_cone_card's docstring calls the region Margin's; its theorem type is only
a cardinality equality, with no exclusive pillar type. C's two reference points
can fund at most 2*Delta unit services, strictly less than sigma*Delta.

New canonical exports: tierLadderBoundsV2 (Option: tau=None),
tierLadderPremisesV2, tierLadderChangesV2. V1 exports are unchanged. The v2
comparison is [e8p_output_v2.txt](../../tools/e8p/e8p_output_v2.txt), via
`e8p --tier-ladder-v2`. It preserves the registered PDG 2024 conventions and
prints v1/v2 side by side. No v2 source value changes after that run.


## Tier Ladder system audit and canonical partition coefficients

This audit supersedes DERIVATION STATUS, not the permanent v1/v2 values or
reports. No value, rate, fit or comparison is added. `Coefficients.entry` is
one typed registry of upstream references, owners, pillars, identity theorems,
physical premises and status. It is deliberately not exported in Values.
`SubsystemAudit.rowStatus` marks both tau and bottom UNDERIVED; top's generation
is OPEN even when its conditional saturated C budget is admitted. A coefficient
identity does not prove its physical application or a whole sector mechanism.

### Partition-coefficient table

P = proved identity/bound; N = named physical application. A record-owned entry
has ONE supplied owner, not one copy in every subsystem. Eta is a payload
fraction, not an event price to add directly. The registry references existing
functions; it does not create a second set of scalar constants.

| Coefficient | Canonical reference | Owner / pillar | Deriving theorem | Application premises / status |
|---|---|---|---|---|
| Line capacity pi*Delta | PMSubstrate.capacityTerm baseline | A / Capacity ceiling | LineCapacity.lineBudget_capacity; AlignedRestPhase.line_phase_bound | P, principal branch; additive independent lines needed for sector sum. A ceiling is not occupied workload |
| Tier-one configuration count sigma | E8Values.sigma | A / Capacity | Derived.configDim; SupportDimension.geometric_values; RegulationForcing.lepton_row | N: signature/boundary, occupied line, full displacement/restoration/localization and event price |
| Colour multiplier D | E8Values.D | A / Capacity, with frame supplied by B | RegulationForcing.colour_configuration_D; colour_total_count | N: own cadence, zero parent-time subtraction, no owned boundary, unanchored fully regulated frame. Does not supply a tier-two cone |
| Payload eta | E8Values.overhead | B / Map overhead provision | ColourRecord.payload_fraction; four_row_mixture; retained_payload_full | N: physical cell/grid/word/measure; finite retention is weighted, full eta is an endpoint with error |
| Link budget B | Corrections.linkBudget, an abbrev of ElectroweakE8.vevRatio causalCoupling / sqrt 2 | C / Capacity | LeadingSlots.zero_reserve_mass; Corrections.approximate_saturation | N: link/event calibration, physical mode, coupling/mass readout and actual reserve. Does not select generation |
| Per-leg reflected price a/(1-a) | CorrectionsII.toll 1 causalCoupling | C / Toll | MassInterface.per_leg_series; toll_formula | N: SubstrateLegIdentification, carried event load, return/price law and clock |
| Full leg count sigma+chi | Corrections.couplingLabels.card | C / Toll | coupling_label_count; BoundaryInterface.admitted_leg_count | N: full template, interface execution, CompleteLegActivation and hop-unit orientation readout |
| Boundary holonomy pi*chi | BoundaryInterface.boundaryProtocol true 1 | C / Protocol | CorrectionsII.spherical_phase; BoundaryInterface.holonomy_reading | N: owned sphere, GaussBonnet, degree-one cover, SpinHalfHolonomy, priced refresh and path overlap |
| Boundary reference credit | BoundaryCredits.referenceCost.value univ | C / Map | shared_credit; parent_price | N: chart/reference identity, parent maintenance, unit price, actual overlap and once-only funding; equals mapTerm baseline only in the admitted spherical model |
| Margin law | CorrectionsII.margin (radius argument) | One record owner / Margin | SectorMargin.cheapest_record; margin_reading; margin_formula | N: disturbance, viable radius, clock, price, MarginQuantum/Radius. Electron floor already included; other radii remain admitted |
| Governor price zero | Existing minimal-removal reading (governorEntry 0; BoundaryClosures.governor_zero) | One record owner / Governor | required_restriction_is_identity; Coefficients.governor_minimality | N: minimal paid services and viable restriction/removal price. Not zero controller work or derived colour isolation |

The boundary credit is now filed under C: `Coefficients.bookBoundaryMap`
reuses `BoundaryCredits.fillMap .C`; `owner_change_preserves_credit` proves its
price unchanged. `map_component_transfer` additionally proves a pure A-to-C
component move preserves the total when the background has no copy of that
component in either Map slot. This is replacement, not an added credit.
Historical A-Map labels are not current ownership. The generic
fill function and frozen records are not rewritten. Other independently funded
C credits must be combined, not overwritten or counted a second time.

### Duplicate/alias inventory for later cleanup (not rewritten)

| Quantity | Definitions or wrappers found by source search | Audit distinction |
|---|---|---|
| pi*Delta line budget | PMSubstrate.capacityTerm; EP LineCapacity.lineBudget | Equivalent scalar definitions (lineBudget_capacity). Keep capacityTerm canonical in cleanup |
| Same line maximum | PMAction.AlignedRestPhase.line_phase_bound; MassCurrency.line_events_le; KA LineCount.line_maximum_in_events; WallRestPhase.capacity_comparison | Bounds/currency bridges, not four independent prices |
| Refresh phase currency | PMSubstrate.OccupancyCost.massEvents; PMAction.MassCurrency.energy_events; EP SectorCurrency.tickPhase/refreshPhase | Existing conversions of different tagged inputs; compare branches and unwrapped/principal readings before retiring anything |
| B | EP Corrections.linkBudget; SectorCurrency.LinkEventBudget; SectorCapacity.LinkBudgetIdentification; raw expression in LocalizationFloor | Abbrev versus identification predicates, not independent selected budgets. No separate KA B scalar was found |
| Reflected load | EP SectorCurrency.reflectedCost; CorrectionsII.toll; MassInterface.leakDraw; Corrections.couplingToll; per_leg_series/L_leg_series | Same geometric-price factor with DIFFERENT load/leg inputs. Cavity amplitude is not its probability price |
| Record Margin | EP SectorMargin.refreshCost; CorrectionsII.margin; BoundaryConvention.margin_exact | General law, admitted specialization, and equality theorem. KA has no surviving t-as-radius law; do not restore it |
| Boundary credit | BoundaryCredits.credit/referenceCost; BoundaryInterface.boundaryMap; PMSubstrate.mapTerm | First counts references; second and third use chi. Equality is spherical, not a general-surface identity |
| Boundary phase | CorrectionsII.boundary_phase/spherical_phase; BoundaryInterface.boundaryProtocol | General curvature/holonomy implication and fixed spherical account; per-refresh frequency remains admitted |
| Zero Governor | BoundaryClosures.governor_zero; BoundaryAssembly.governorEntry 0; fixed ledger slots | Conditional removal theorem versus chosen monetary entry. Unitary gain alone does not identify the price |
| NOT duplicates | KA SectorToll node price a; full reflected series a/(1-a); carrier amplitudes; WallRestPhase.gap/periodPhase | Different objects/units. Do not equate node price, amplitude, phase and total feedback by matching numbers |

### Findings by error type (severity, evidence, smallest fix)

| ID / error | Severity | Evidence / premise | Smallest fix, without a new value |
|---|---|---|---|
| L1: bottom inherits Error 2 | Leading term | Localization.GenerationSharesCone takes an admitted generationTier; TierTwoGap.old_layer_cannot_be_disjoint_A; bottom_export_is_only_a_certificate | Mark v2 b UNDERIVED. Rebuild an A-side third-generation object and map before using D*Delta^2; leave export untouched |
| L2: depth/three-generation cascade | Leading term | no_A_layer_after_one; two_supported_admission_levels; zero_later_admission | Current template supports two fresh A admission levels, not three. Derive an additional object/execution and then a physical generation count |
| L3: empty labels treated as no paid cone | Leading term | TierTwoGap.empty_labels_not_empty_execution; Localization.no_new_names_but_new_events | Restrict the zero conclusion to admission cost. A no-paid-cone theorem needs an actual event/execution law; this audit does not assume one |
| L4: shared floor used as leading equality | Leading term | GenerationSharesCone is <=; cone_floor_not_equality; floor_does_not_select_generation_tier | Supply an occupied minimal execution and physical tier/family map. Applies to lower colour floors too; bottom additionally lacks tier two |
| L5: saturation used as a generation label | Leading term | saturation_does_not_select_generation; LeadingSlots.BudgetLevel; saturation_does_not_exclude_geometry | Keep C matching/budget conditional; derive top's generation independently. Saturation neither labels a generation nor forbids geometry |
| L6: held-event count versus phase capacity | Leading term | TierLadder admission; OccupancyCost; LineCount; MuonPillars.width_one_classical / width_one_phase_events | Derive the held-service/phase/currency map. pi*Delta is a bound, not automatically Delta occupied events or a sigma-line spectrum |
| L7: one count of two typed as another | Leading term / correction | SupportDimension.boundaries is a Fin-2 HOP-label family; SupportTyping gives it dimension two; Derived.boundary_sphere supplies Euler two separately | Derive a typed geometric/readout map. A count equality is not an identification of Euler data, orientations or spacetime ends |
| C1: references need not be boundary-chart data | Correction | sharing_does_not_select_boundary_chart supplies a position-wire attachment satisfying BoundaryReferenceShared | Add/derive BoundaryChartAttachment plus actual parent maintenance. Do not infer it from price two or the existing finite witness |
| C2: P1 and full holonomy overlap | Correction | BoundaryHolonomyOwnsPath; phase_counts_do_not_select_overlap | Derive shared primitive execution; do not add or subtract another phase from scalar prices alone |
| C3: colour Protocol cap/exhaustiveness | Correction | BoundaryProtocol.no_boundary_not_no_symmetry; unbounded_unknown_credit; v1/v2 [0,pi] contract | Admit/derive actual non-boundary symmetries and their prices; no owned S^2 does not prove zero Protocol |
| C4: finite retention replaced by one/zero | Correction | positive_rate_not_full_retention; BoundaryRates.payload_error; BoundaryTop.top_self_consistent | Keep the proved error and actual-mass bootstrap. A positive finite rate gives 0<w<1, never exact endpoints |
| C5: Margin size versus viable radius | Correction | MarginQuantum/Radius; UnitSubsumption; v2 retains lowerRecord radius | Keep the electron floor once and other laws conditional. A cheaper unit bill does not select a new physical radius or an operational decay gap |
| C6: count/price mistaken for mechanism | Correction | five_fixed_do_not_price_governor; Coefficients.governor_minimality; Catalogue.IsolatedColourPremise | Provide viable dynamics, reference correction and actual admitted transitions; zero B Governor price does not prove confinement |
| B1: boundary Map credit filed under A | Bookkeeping | Coefficients.boundary_credit_owner; map_booked_C; owner_change_preserves_credit | File the same funded entry in C, retaining independent A/B reference tasks and the same baseline |
| B2: A/C label overlap mistaken for event disjointness | Correction / bookkeeping | Corrections.ReflectionOwnership; equal_counts_can_be_disjoint; SectorLedger ownership input | Assign primitive event identities. Capacity and Toll may use the same labels without being the same service, but disjoint execution must be established |
| B3: normalizer/existence/Margin duplication | Bookkeeping / correction | UnitSubsumption.ConfigurationImpliesExistence and ElectronIsMarginFloor | V2 books electron once under these admissions; no extra Margin on it. Do not call either admission a state-count theorem |
| B4: nested lower line funded twice or credited without holder | Correction | SingleExecution, NoNestedFunder; TierTwoGap.C_reference_cannot_fund_all_wires | Keep the once-only identity/holder conditions. A C reference chart funds at most its admitted two line services, not all sigma wires |
| D1: positive electron fed to zero-mode stability theorem | Leading decay input | SectorStability.ModeIdentification.charged_zero; lightest_stable | Supply a positive-energy many-body threshold theorem for the event-unit reading; do not relabel the first-order zero mode as energy one |
| D2: mass fifth power treated as A-only released energy | Leading decay input | MuonRate.muon_rate uses parent m with massless daughter; v2 mu includes C corrections | Use the full admitted parent mass and daughter phase space. Neither A-only Capacity nor (m_mu-m_e)^5 is this theorem |

MuonLifetime.muonCoefficientE8_eq factors the contact denominator as an
integer expression in architecture counts. That arithmetic identity is not a
construction of the physical phase-space measure or a Protocol mechanism.
This is a correction/application gap: derive the native measure rather than
using the factorization as its proof.

No assertion here proves exactly TWO physical generations. Existing three-key
catalogues remain three labels. The current A-template explains only two fresh
admission levels; neither its Economy theorem nor the independent C budget
selects a physical family count. Tau, bottom and top's generation remain open.

### Four different 2's and their general-surface forms

The scalar-generalization mismatches below are correction-level findings;
typing a C label as A's tier-two invariant is leading-term finding L7.

| Term / object | Meaning of two | General form | Definition versus derivation |
|---|---|---|---|
| sigma=(D-q)+2 | Dimension/coordinate count of the defect boundary chart | (D-q)+dim(S), with dim(S)=2 for a closed surface | Derived.configDim adds two independently of Euler. No two distinguished points are constructed |
| Map boundary credit | Two shared boundary-chart coordinates | unit reference price times shared chart-coordinate count (two if that chart is admitted) | BoundaryCredits counts references; boundaryMap/mapTerm use chi. Same on sphere, different on torus; actual chart attachment still missing |
| Protocol boundary holonomy | Euler characteristic chi(S^2) | pi*chi(S) for the admitted degree-one spin-half cover | GaussBonnet includes 2*pi*chi curvature; spin half gives pi*chi. Not a count of orientations. For negative Euler this is negative, so the nonnegative-saving construction needs a new domain/pricing justification |
| Toll boundary-unit labels | Two orientations of a connected orientable boundary | o(S)=2 given a nonempty coherent orientation; no such automatic pair on a nonorientable surface | RegulatoryLabels supplies Fin 2, not a native orientation map. PM-1 6_system2_impedance Toll explicitly distinguishes orientations from Euler |
| Upstream vacuum tollTerm in a's definition | Two valid orientation configurations | o(S)*(RM-sigma)/(N^3*sigma*RM) under the stated measure | tollTerm uses the Euler field in Parameters; PM-1's Toll proof counts orientations. Restrict that equivalence to the spherical domain; do not generalize it to arbitrary genus |
| Upstream vacuum governorTerm in a's definition | Turning/closure budget chi spread over the clock | -chi(S)/Delta only with its turning-budget interpretation | Not the two orientation choices, and not the sector's zero minimal-removal price. Do not remove a vacuum cost when a sector has no removable transitions |
| Full Toll legs | sigma wires PLUS orientation labels | ((D-q)+dim(S))+o(S) | The two chart wires inside sigma and the two hop-unit labels are disjoint (chart_and_orientation_units_distinct). Writing sigma+chi uses spherical equality |
| Colour position legs, sigma-chi | Three position wires after removing the chart coordinates | sigma-dim(S), not sigma-Euler(S) | BoundaryClosures derives the position subset; chi is only a spherical numerical shorthand |
| Old fresh tier-two chi layer | Fin-2 hop labels assigned Euler support by a named typing | No derived spacetime form after reassignment | A finite label family is not the Euler invariant of a held cone; do not reuse it for spatial ends |
| New candidate: slice ends | chi(S^0), two zero-cells at nonzero spatial extent | Two ends of a nondegenerate compact interval, independent of the defect's genus | slice_two_ends and ends_as_zero_sphere; absent on the time line, typed A. No Capacity or particle assignment |
| Proposed sigma-chi generation channels | A proposed channel complement, not an established family map | Must first specify whether the subtracted object is chart dimension, orientations or Euler | The integer relation does not select generation count or the key-to-family identification |
| Spin double-cover/sign factors | One overall sign on a single two-wall mode under a full spin turn | A representation phase, not another cardinality of boundary data | BoundaryInterface.two_walls_one_sign. No independent phase bill per component |

The S^0 candidate is checked on the actual existing spatial cone at a
nondegenerate slice, with both ends absent on the time line. Distinct tagged
constructors separate it from chart data, defect Euler data and orientations.
This is a TYPE/GEOMETRY candidate, not a new physical premise or coefficient.
Its S^0 topological dimension is zero, but its existence requires a spatial
interval. Do not feed dimension zero alone to the old dim-only forcing rule
and infer admission at tier zero: the underlying-object existence condition
is essential and has not been converted into a physical restoration law.
The next round must decide (i) where its regulation occurs: edge histories
versus a held area, with an actual paid execution; (ii) whether a depth theorem
with tier 3 at LeadingSlots saturation, or the proposed sigma-minus-boundary
channel mechanism, yields three physical generations. Neither is chosen.

### Owner, double-count, space and equality audit

| Pillar | A Ladder | B Colour Record | C Mass Interface |
|---|---|---|---|
| Capacity | Held-work/phase bridge and first two admission levels; generation three missing | Frame/metadata cardinalities do not alone allocate an occupied cone | B-event readout only under matching/reserve/mass contracts; do not add another A bill |
| Map | Any independent A record/reference still needs its own execution | Colour reference storage/payload and actual parent sharing | Owned-boundary reference credit now filed here, once; boundary-chart readout remains open |
| Protocol | No additional P1 bill if admitted inside C holonomy | Possible non-boundary symmetry and its price still open | Holonomy/readout/pricing and BoundaryHolonomyOwnsPath remain named |
| Toll | No second charge for the SAME C reflection primitives; unrelated A transitions need pricing | Retention/storage weights do not supply decay width or coupling price | Per-leg series, active legs, carried load and node/clock identification are conditional |
| Margin | One admitted record correction, not one per slot | Colour drift/viable radius/correction remain missing | Electron is the admitted floor; other correction owners and reserve links supplied, not copied |
| Governor | Depth bound and restricted support are mathematical constraints, not a family selector | Zero removal price by minimality DOES NOT derive colour isolation | Unitary gain/matching bounds do not prove physical transition admission or no controller work |

Only finite LABEL disjointness is unconditional here. Unit/existence, electron
Margin floor, nested line, Map sharing, structural Protocol and reflection
Toll are once-only only under their respective baseline, payer and primitive
ownership contracts. A numerical sum cannot verify global non-overlap.
SupportRule is generic: its held-spacetime interpretation requires the named
cone/cover link. It must not be transferred to the configuration surface merely
because both have two parameters. Conversely C's S^2 does not price A's S^0.
The Delta^2 causal count is a Margin-region description in PersistencePremises;
its TYPE is a cardinality, not a Capacity or Margin price. An occupied Capacity
domain requires its own admission. Neither use licenses a second charge.

| Inequality sometimes promoted to equality | What Lean actually proves | Missing condition / correct use |
|---|---|---|
| GenerationSharesCone <= mass | A supplied floor for a supplied generationTier | Minimal occupied execution and family/tier map; does not determine s or b equality |
| Per-line phase <= pi / tick | Principal aliasing bound | An occupied saturated line/workload is extra |
| Service capacity/depth inequalities | Necessary budgets and a bound on admitted paid levels | Feasible schedule, positive per-level floor and a physical branch; not exactly three generations |
| Admissible coupling >= least coupling | Inequality from reserve | Economy/realization selecting the minimum is not automatic |
| Zero-reserve saturation M=B | Equality is DERIVED when actual reserve=0 and all readouts/admissibility hold | Positive reserve can still match; finite short life does not imply reserve=0 |
| Top approximate saturation | Explicit loss bound using width at ACTUAL mass | Gamma(B) alone is not the actual-mass bound; retain the nonzero-error enclosure |
| Retention <=1 or exp(-epsilon)<=w | Survival weight bound | Positive Gamma gives w<1; full payload is only an endpoint with proved error |
| Boundary credit <= parent cost | Sharing bound | Equality requires all admitted reference identities, parent maintenance and price; not a generic Map equality |
| Supported/active labels subset | LegActivation only gives upper counts | CompleteLegActivation supplies the converse; a constant hop can have no deviations |

Generic Capacity, reversible encoding/correction, unitary coherence/gain,
positive transition duration and priced node paths are established in their
stated model classes. No current coefficient table instantiates all six
mechanisms for a physical sector. In particular Map lacks an admitted drifting
record and actual reference correction, Margin lacks physical W/R/viability,
Protocol lacks the structural-phase/baseline/refresh execution, Toll lacks the
full clocked transition price law, and B Governor lacks confinement. Impedance's
unit weights remain a model definition; no number is promoted into a mechanism.

### Decay readiness inventory (findings only; no conversion)

Mass/generation and zero-mode/positive-unit mismatches are leading decay-input
findings (D1/D2); the other missing rate/current/clock/pillar bridges below are
correction/application gaps. Proposed owner labels without execution are
bookkeeping until their stated bridge is derived.

None of the following is a completed six-pillar physical-sector instantiation.
A parameterized DecayChannel with six positive factors is not six_necessary
applied to a supplied sector persistence Model.

| Module(s) | Ledger/mass input actually used | Established function / pillars | What Tier Ladder conversion still needs |
|---|---|---|---|
| DecayLaw | Generic per-tick cost or supplied DecayChannel; no selected mass ledger | Exponential/product/continuum and six-factor rate identities | Physical open channel, hazard/cost coefficient, time homogeneity and root-tick calibration |
| MeanLife | Supplied cost rate and hazard coefficient; no ledger | Mean-life positivity; hazard-form implication | Clocked sector execution and nonzero cost/hazard; no six physical mechanisms follow |
| Widths | Generic hbar/width, widths and supplied factors | Positive lifetime, order, total/branch algebra | Actual amplitudes/widths/normalization; no pillar identification by these identities |
| MuonRate / MassScaling | Symbolic G and parent m; no legacy/v1/v2 value in the theorem | V-A/contact dimensions, amplitude-density contraction, flux/measure and integral | Native physical external states, decay rule and phase-space measure; denominator is not yet a Protocol price |
| WeakMatching / WExchangeRate | Symbolic reference coupling/VEV and contact/on-shell states; no ledger | Reference mass/matching and spectrum moments; conditional W-exchange amplitude | Identify C interface with this vertex/current, state normalization, phase-space/probability law and event currency |
| MuonLifetime | LeptonMasses.muon, exported from legacy SpeciesFootprints | Tree contact width, positive inverse lifetime | Substitute an admitted complete Tier Ladder mass symbolically, not an equality to the legacy mass; derive clock/current bridge |
| MuonLifetimeCorrected | Same legacy mass plus PhysicalUnits; massive phase and supplied one-loop QED | Conditional phase/radiative correction | Reprice phase-space variable, full parent/daughter energies, running law, clock/unit and all error propagation |
| MuonLifetimeHigherOrder / MuonQEDLoops | Legacy muon in phase and running logs; supplied loop coefficients | Fermi-theory radiative series | Same mass/current/unit bridge. Supplied higher-order coefficients include virtual tau/hadronic effects; precision work is not wholly independent of generation three |
| LeptonLifetime | Legacy muon and minimal-cube BetaLattice cutoff | Candidate finite spectrum equals its continuum width at the old cutoff | Admit the spectrum/cutoff for the new mode and redo the opening statement; not a new mass law |
| TauLifetime | Generic ratio theorem; tauLife uses legacy mu/tau plus supplied muon time and electronic branch | Shared-G cancellation and lifetime interval transport | Generation-three mass/mode first; then physical common-current and branch/hadronic admission |
| TauLifetimeCorrected | Legacy mu/tau; finite-W and running-QED/phase corrections | Conditional corrected partial-width ratio and total transport | Generation three, same phase/clock/current readout and supplied branch; no direct v2 width |
| TauBranching | Legacy mu/tau, colour count and supplied hadronic factor | Conditional electronic branch formula and phase bounds | Admitted hadronic channels, QCD factor, thresholds/confinement and generation-three mode |
| TauE8 | Legacy mu/tau and MuonLifetime plus supplied electronic branch | Tree transport from the legacy natural muon lifetime | Generation three and branch/current normalization; not a new Tier Ladder prediction |
| SectorStability | Symbolic Catalogue energy and F1 LightSpectrum mode hypotheses; lifetime links target LEGACY widths | Conditional threshold/ordering/radiative/charged-current gap and named Toll statements | Positive electron energy and all-many-body thresholds; ModeIdentification fixes charged_zero, so lightest_stable does NOT apply to the positive event unit |
| Corrections / CorrectionsWeak | Symbolic mass or C budget, PM reference parameters; named two-body width and survival | Rate monotonicity, retention and reserve/matching inequalities | Actual decay/channel admission, dimensional clock and reserve/readout; no particle lifetime is selected |
| BoundaryRates / BoundaryTop reused by v2 | Named weak-only bound or actual-mass budget bootstrap, not SpeciesFootprints | Conditional survival-error / near-saturation bounds | Keep these admissions and errors; neither supplies a general muon width or a generation label |

PhysicalUnits/SharedUnits are existing unit/comparison support, not a derived
root-refresh calibration or a new sector ledger. This audit adds no data and
changes none of those modules. Their natural/SI conventions must be admitted
consistently in a later conversion, not silently reused as a clock theorem.

### Muon conversion map checked against Lean

“Generation 1–2” means the algebra can be reused in a two-family attempt;
it does not mark the physical conversion complete. Tau work waits for the
missing generation-three leading term and mode. Higher-order muon loops may
still need tau/hadronic inputs or retain them as explicit supplied coefficients.

| Proposed map | What is proved | Gap / correct owner or reading | Generation scope |
|---|---|---|---|
| G_F -> C interface | WeakMatching.fermi_from_reference; WExchangeRate.exchange_rate_fermi | Reference/contact matching holds under stated inputs; no theorem identifies it with MassInterface.CouplingReadout or a sector execution | 1–2 reusable, C bridge open |
| m^5 -> A released mass | MuonRate.muon_rate for the COMPLETE parent mass, massless daughter | V2 mu includes C corrections and Margin. A-only Capacity and m_mu-m_e are not the parent argument. MassiveWidth supplies the separate daughter correction | 1–2 algebra reusable; full mass/phase bridge open |
| 192*pi^3 and spectrum -> Protocol | MuonRate amplitude/flux/measure integral; WeakMatching.spectrum_normalized/spectrum_mean | Normalization and moments are not a controller/coherence or pi*chi price theorem. Physical measure and Protocol reading remain open | 1–2 reusable, not an instantiated Protocol |
| m_mu-m_e threshold -> Margin | SectorStability.heavy_positive_gaps gives a radiative cheaper final; charged_current_gap needs the neutrino threshold | Not the nearest gap or a charged-current-only proof. Need admitted positive energies, neutrinos and full finals | 1–2 attempt; positive-unit stability/threshold theorem missing |
| Charged-current only -> Governor | ChargedCurrentOnly is an explicit hypothesis; radiative_template/radiative_cheaper show Q/B/L also allow radiation | Derive the actual restricted transition/operator set; unitarity or minimality price does not select it | 1–2 open operator admission |
| Lepton-number identity -> Map | CatalogueSelection.leptonic_template, lepton_flipWeak preserve the relevant label | Conserved identity is not drifting-record readout/correction; physical Map mechanism still needed | Generation-independent algebra; 1–2 application open |
| Retention near full -> Toll/retention | Corrections.weak_only_retention for a supplied weak rate bound and refresh law | A survival/booking weight, not a derivation of decay rate from the reflection Toll. Clock/current/hazard bridge still needed | 1–2 conditional after actual rate admission |
| Electron stable -> Margin | SectorStability.lightest_stable for the FIRST-ORDER ZERO mode and nonnegative energies | Cannot feed it the positive unit. Need ThresholdStable/all many-body energies; ordering within one sector is insufficient | 1–2 attempt, full admitted spectrum needed; no positive-unit stability theorem yet |

Next work is generation three (slice ends, regulation domain and count), then
remaining leading-term findings, then the muon conversion. Tau decay conversion
comes only after generation three. BoundaryHolonomyOwnsPath, colour Protocol,
charm/conjugate link, physical key-to-family map, first-generation next-order
mass and confinement remain open. No coefficient, report or ledger is changed
in response to this inventory, and no e8p build/comparison is run.


## Generation-three test: slice boundaries and regulation

`SliceBoundary`, `GenerationCount` and `TierTwoRegulation` test the proposed
chain without a particle amount as a target. The chain does **not** close.
No permanent v1/v2 value or export changes; tau and bottom remain underived,
and the top's generation remains open. The independently proved budget and
comparison counts must not be read as a new generation or mass assignment.

### Slice-boundary table

Tier n uses `CausalCones.cone shape (n-1) Delta`; tier zero is the separate
point event. `fixed_time_slice` identifies every admitted time slice with the
existing ball, and `apex_is_point`/`apex_boundary` prove the apex convention.

| Tier / spatial k | Slice / boundary | Euler | Components b0 | Facet normals | Fresh A price |
|---|---|---|---|---|---|
| 1 / 0 | Point, empty boundary | 0 | 0 | None | No endpoint object |
| 2 / 1 | Interval; two ends for t>0 | 2, proved by `ends_euler` | Two isolated vertices | Two ends | Candidate, not physically admitted/priced |
| 3 / 2 | Box shell 8t sites; diamond shell 4t sites | Abstract V=E polygon: 0, proved | Abstract polygon: one; geometric incidence/connectedness bridge not proved | Four supporting-normal indices for either shape | Euler zero is not a proved zero union-reference price |
| 4 / 3 | Box/octahedral surface candidate | V-E+F=2 conditional on a sphere cellulation | Expected one, not formalized here | Six box vs eight diamond normal indices | Even multiplier two times cone count is over budget |

`box_boundary_card` and `diamond_boundary_card` prove the actual shell counts;
`polygon_euler` is explicitly an abstract cell complex, not an implicit proof
that any selected ordering of shell sites gives the geometric boundary cycle.
A diamond shell has no nearest-neighbour L1 edges: consecutive perimeter sites
need diagonal polygon edges. The graph/incidence map, component counts and
3D cellulation/facet identification are still topology work. `facet_counts`
and `facets_shape_dependent` certify the normal-index counts, not that missing
incidence theorem. The only existing shape equality reused as context is
`CausalCones.one_dimension_agrees`; it does not equate higher-dimensional cones.
The two ends have A/spacetime type; `SubsystemAudit.end_is_not_C_data` separates
them from configuration-chart, defect Euler and orientation objects. k=0 has
no spatial boundary (`no_spatial_boundary`).

### NerveReading is a named net-price bridge, not inclusion-exclusion alone

`NerveReading` states the requested Euler-valued NET reference price.
`ends_net_two` and `cycle_net_zero` prove its conditional implications for S⁰
and a polygon. It is a pricing premise, not a theorem forced by ordinary
inclusion-exclusion: `finite_inclusion_exclusion` alternates **intersection
costs**, while `eulerCells` alternates **cell dimensions**. A nerve/incidence
and valuation identification is the named bridge.

For contrast, `UnitReferenceUnionReading` is a DIFFERENT price: one unit per
covered reference address. A nonempty coverage union then has strictly positive
cost (`nonempty_coverage_positive`), so it cannot equal a cycle's Euler zero
(`cycle_positive_union_reading_impossible`). This is a counterexample to deriving
NerveReading from inclusion-exclusion alone, not a refutation of the named
signed-net premise. Two disjoint singleton references give two under either
reading (`two_disjoint_references`). `coverage_union_not_alternating_cells`
exhibits ordinary sharing with positive union cost. Components and facet counts
also differ from Euler: a nonempty abstract cycle has Euler zero and vertices,
while the normal-index count is four. No positive-union price is silently
substituted for the user's named net account.

### Generation count: budget results and blocked implications

| Requested step | Result / exact limit |
|---|---|
| 5: Euler-zero tier 3 is not paid | Does not follow. `ZeroNetNotPriced` addresses fresh coordinates; `zero_net_does_not_exclude_paid_execution` satisfies it and event-Economy while retaining positive recurring execution. The existing Economy law applies to empty executed EVENT sets, not zero net accounts |
| 6: tier-4 cone exceeds budget | Proved for BOTH shapes: `cone_three_lower` gives at least 178456 events, from disjoint cubes at times 21..23 (radius 7), 24..35 (radius 8), 36..42 (radius 12). Multiplier two gives at least 356912, greater than `Corrections.link_budget_bounds`' upper bound 340715. `tier_four_over_budget`; `overbudget_depth_zero` is the uniform-floor exclusion, consistent with SectorCapacity's depth theorem |
| 7: b0 multiplier one permits tier 3 | Proved budget comparison `component_one_funded`: either 2D cone fits below B. Actual admission and payment do not follow from fitting |
| 8: exactly three paid levels plus top | Not derived: named net-price/incidence bridge, missing coordinate/execution bridge, no physical admission/exhaustive branch or generation-to-family map. `channel_number_only` proves sigma-chi=3 arithmetically; no link identifies those channels with boundary Euler/depth |

Saturation still proves a budget mass under its existing premises; it does not
choose a generation label (`SubsystemAudit.saturation_does_not_select_generation`).
`GenerationSharesCone` is still a floor with supplied generationTier, not a
map supplied by this boundary calculation. Consequently steps 14-15 do not
restore the bottom derivation or assign the top's physical generation.

### Tier-two regulation: exclusion versus complete execution

| Step | Proved / named / blocked |
|---|---|
| 9: reject edge-only R1 by TierPersistence | Not established. `endpoint_information_independent` shows both bounds matter for an independently varying interval. Existing symmetric cone membership is already computable from t and x (`symmetric_membership_without_readouts`). No admitted independent endpoint disturbances/readout requirement links that record to TierPersistence |
| 10: apex | Proved single point and empty boundary; `apex_no_area` gives zero for the conditional comparison account |
| 11: end comparisons | `NoSelfRegulation` forbids self comparisons only. `no_self_does_not_force_comparisons` permits none, and `dropping_references_obeys_no_self` permits the reading that omits endpoint events. It excludes the fully closed self-comparison model (`closed_self_comparison_excluded`), but does NOT exclude both readings requested |
| 11: complete comparison count | With the explicitly COMPLETE all-nonself execution, `complete_comparison_count` counts 4t actual event/reference pairs. `slice_price_two`, `area_formula` prove the symbolic sums; excluding all reference events would instead omit two comparisons per nondegenerate slice |
| 12: midpoint and line | `midpoint` and `remaining_configuration_coordinates` give the algebra and 2+2 remaining coordinates. Pricing the implied position needs a new bridge: ConfigurationImpliesExistence controls the separate UNIT bill, not position maintenance. `unit_subsumption_does_not_price_midpoint` records its unconstrained price. End-reference and configuration labels are disjoint (`no_double_booking`) |
| 13: conditional sum | Under `RegulationPriceIdentification`, `conditional_tier_two` gives chi*Delta*(Delta-1)+(chi-2)*(Delta-1)+sigma*Delta-Delta+1. At chi=2 the extra term vanishes. `muon_line_unchanged` retains tier-one sigma*Delta. No physical tau amount is derived |
| 14: common C | `common_interface_kept` appends the SAME symbolic C account; its prior BoundaryInterface identifications remain required. No b/tau status upgrade |

These candidate formulas settle arithmetic only. Area/line coordinate sharing
beyond the midpoint is OPEN, together with comparison completeness, endpoint
record admission and midpoint-price subsumption. They must precede physical
assembly; no extra correction term is introduced.

### New coefficient-registry candidates (not Values)

| Kind | Owner / pillar | Reading / theorem | Status / remaining inputs |
|---|---|---|---|
| `tierTwoArea` | A / Capacity | chi*Delta*(Delta-1)+(chi-2)*(Delta-1); `area_delta`, `complete_comparison_count` | Underived physical application: complete nonself execution and event price, admitted endpoint record; NoSelfRegulation alone insufficient; named NerveReading net-price/incidence bridge |
| `tierTwoLine` | A / Capacity | sigma*Delta-Delta+1; `line_formula`, `midpoint` | Underived physical application: occupied nested line and an inferred-position price bridge; unit subsumption alone insufficient |

These entries record the partition expressions canonically without exporting
new values or altering any existing registry coefficient.
