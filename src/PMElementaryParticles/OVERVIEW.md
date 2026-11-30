# PMElementaryParticles — checked results

## How EP works now

EP treats particles as lowest rest-phase states of conserved sectors of the
native PMAction amplitude walk. Mass is rest phase per tick. Occupancy,
measured as expected classical reversals per period, is its classical
reading through the Kac bridge. The bridge is a small-rate limit; coherent
Born flip counts are different. One line carries at most pi*Delta =
capacityTerm of principal rest phase per period. Generation is a conserved
sector. The clock key (0,1), reference key (1,0) and third key (1,1) are
geometrically distinct. The assembled aligned walk and physical generator
remain open. Generator selection needs a required workload per sector and
its operational-action rate (9df4480). PMKAutomaton is the node machine for
registration, records and decay. Its classical rule census serves as a
deterministic-limit comparison, not a particle spectrum.

## Current scorecard

| Target | Existing amplitude result | Open question |
| --- | --- | --- |
| Gapless propagation | Vacuum modes are fixed and the Wilson tangent has the stated origin kernel (`VacuumSplit.vacuum_preserved`, `ConcreteFermion.kernel_coordinates`). | Physical photon sector, polarization and the full aligned-root propagation. The kind-1 mover remains a node-model comparison. |
| Charged leptons | Supplied-parameter branches, exact Hamiltonian energy conservation, and generic root-stencil generation conservation (`AlignedAmplitude.stencil_preserves_generation`). | Physical conserved sectors and the laws for p, delta and Y. Free detuning does not select a smallest positive gap. The receiver's average-one pattern is not a native electron proof. |
| Proton / colour composites | Unitary confined axis factors on the 27-site cube (`ConfinedWalk.cube_axisStep_unitary`). | Interacting multi-carrier spectrum and its charge/colour sector. The free cube is not a bound proton. |
| Classical cost link | Classical turn/phase limit (`classical_turns`, `frame_kac_error`); two-stream maximal phase equals the Capacity price; conditional target line counts (`LineCapacity`). | Vacuum-relative energy reference and transport to the full native sector spectrum. No fractional count or fitted residual is inserted. |

## Aligned walk, cell budget and sector transport

`AlignedAmplitude.forward_cubic_neighbours` matches the six forward roots
with the six cubic spatial neighbours. The twelve silent roots change two
spatial coordinates (`silent_spatial_support`). The backward set has the same six spatial neighbours
(`backward_cubic_neighbours`). No root changes all three
(`no_root_spatial_corner`). `SplitUpdate.update` instead multiplies three
directional rotations and a supplied on-site coin. Its links are not scalar matrices (`split_coefficient_not_scalar`).
Equal scalar weights do not specify its Clifford links, silent-root treatment or factor order.
The three-forward-link product is nonzero (`split_triple_link_nonzero`).
The bare equal-weight 24-root average is not unitary: its spatial parity
symbol vanishes (`scalar_average_not_unitary`). This does not exclude a
matrix lift or a generator-level link. The existing native odd-carrier
representation already contains the Clifford links
(`native_coefficient_intertwining`, from `CarrierVacuumSector`). This uses
the stated coherent phase and odd-sector admission. It does not assign those
internal operations to spacetime roots. The earlier counterexample uses a vector carrier permutation.
`WalkSpinTransport.fixed_root_resolved` proves that the spacetime spin lift
of the same internal reflection commutes with all links. The lift uses the
existing Clifford matrices and is projective (`AlignedSpinLift.projective_mul`).
`carrierLift_intertwining` transports it through the native odd-carrier isometry.
`SpinRootFamily.full_family` gives all Gplus-normalized links from three
stabilizer-compatible two-wall seeds. The Gpm subfamily adds reversal equations;
its forward and backward rates agree. `rest_matrix` gives the exact rest product.
The vector rotation word closes while its spin lift is minus identity;
a second traversal is plus identity (`spin_rotation_word`, `spin_rotation_twice`).
This is not an 86-tick return theorem. The zero-rate identity tick is admitted.
Common homogeneous seeds, coin and periodic domain still give equal generation
spectra (`homogeneous_sector_charpoly`). The clock/reference geometry permits
different inputs but forces no different seed, coin, domain or reference restriction.
Physical seeds, factor-order covariance, the clock slice and vacuum remain open.
For now the cell reading uses the centered **two-stream** principal phase.
`LineCapacity.cell_pillars` proves the arithmetic identity
`impedance baseline = lineBudget + mapTerm + protocolTerm + governorTerm + tollTerm + marginTerm`.
Here `lineBudget = pi*Delta`; the other five terms total about 1.947515108.
This is a decomposition of the declared cell price, not a derivation of those
five terms from the walk. The Nambu/MacGregor mass-quantum comparison is
context only. It supplies no premise or turn parameter.

| Declared target | Target in electron units | Minimum lines at pi*Delta each | Meaning |
| --- | --- | --- | --- |
| Electron unit | 1 | 1 | Unit target; no electron-sector identification. |
| Muon | 206.7682716 to 206.7682718 | 2 | Declared comparison ledger. |
| Tau | 3477 | 26 | Declared comparison ledger. |
| Up | 688/171 | 1 | Confined quark comparison entry. |
| Down | 172/19 | 1 | Confined quark comparison entry. |
| Strange | 31304/171 | 2 | Confined quark comparison entry. |
| Charm | 1272112/513 | 19 | Confined quark comparison entry. |
| Bottom | 6996616/855 | 61 | Confined quark comparison entry. |
| Top | 1351619/4 | 2502 | Confined quark comparison entry. |
| Nucleon base expression | Delta squared = 1849 | 14 | Target expression only; no hadron import. |

`LineCapacity.lines_minimal` proves arithmetic coverage and minimality for
all targets. It does not prove a physical line count, a persistent pattern,
or the existence of a state that saturates each line budget. Ledger electron
units have not been identified with native phase units. Tick phases
are added before reduction modulo 2*pi. Hamiltonian energy is not bounded
by this principal-phase statement. Nor is it a maximum turn-count theorem:
a phase pi has Born flip probability zero (`same_born_different_phase`).
The classical turn/phase bridge is a small-rate result.

| Conserved quantity | Checked transport | Remaining link |
| --- | --- | --- |
| Generation | `AlignedAmplitude.stencil_preserves_generation`: any matrix-weighted sum of the 24 translations preserves each glue-key support sector. | Admit the split factors as such translations and identify their physical sector. No choice of amplitudes is made by this theorem. |
| Electric charge | `stencil_payload_commutes` gives the coefficient-by-coefficient criterion. `WallExchange.payload_symmetry_iff` requires both C*Y=Y*C and C*Y-adjoint=Y-adjoint*C. | Define the physical carrier-charge operator on the walk's payload space and prove those two commutators. A canonical rational charge rule alone is not that operator bridge. |

## Turn quantities: meanings must stay separate

Write `r(q) = -log(1-2q)/2`. The existing classical bridge gives this centered
angle per original tick only when q is the **supplied lazy-transfer
probability**, with 0 <= q < 1/2. Its unwrapped phase per period is Delta*r(q).
For a general angle a, the principal period phase is
`F(a) = Delta*arccos(cos(a))`; it can differ from Delta*a.
For a coherent two-stream Born flip weight q on the half branch, the angle
is instead `asin(sqrt(q))` and the period phase is Delta times that angle.
A coherent **through** weight q gives `acos(sqrt(q))`. These maps differ.
None of the fractions below becomes a lazy-transfer parameter by its value
alone. The carrier class c in the sampling and detuning results names a
D4 minimal-vector class; it is not an identified EP generation sector. In the following table, “unlinked” means no theorem gives a turn
angle or period rest phase for that quantity.

| Quantity | Source | Pillar role | Existing sector dependence | Turn angle; phase per period |
| --- | --- | --- | --- | --- |
| Equal forward/backward root weights | `ClockTickWeights.forward_one_orbit`, `backward_one_orbit`, Closure premise | Protocol/transition symmetry constraint. | Each six-root orbit is uniform under Closure; relative weights, normalization and matrix lift remain unspecified. | Unlinked; six neighbours do not determine a mixing angle. |
| Supplied p in (1-p)I+pP | `RootTransfer.transfer`, `RestPhaseBridge.original_tick_encounter` | Attempt law for a root transition; Toll spends on the event. | Same free p is available for every carrier class; `actual_rate_freedom`. | r(p); F(r(p)) principal, Delta*r(p) unwrapped. |
| Gibbs attempt probability exp(-b*c)/(1+exp(-b*c)) | `RootTransferAccounting.gibbsRate_formula`, `gibbsRate_range` | Toll action bias; supplied history model. | Depends on supplied b,c; no physical sector law. | r(q) if this law drives the lazy transfer; F(r(q)) principal. |
| Sampled root activation 1/2; attempt-and-activation p/2 | `SelectedSampling.selected_activation`, `RootTransferAccounting.expected_root_cost` | Toll event count under uniform carrier sampling. | Activation is 1/2 for all three carrier classes. | Unlinked. 1/2 is outside the finite lazy log-generator domain. |
| Reflection comparison flag 1/4 | `CarrierResponse.reflection_flag`, `reflection_repair_cost` | Map/Toll comparison readout. | Same uniform result for every carrier class; preparation still matters. | Unlinked; this is a flag probability, not an attempt law. |
| Balanced branch pulse | `BranchPulseContract.balanced_angle_iff`, `transfer_weight` | Protocol comparison task. | Supplied balanced task, carrier-pair independent. | pi/4 for this pulse; native ticks per pulse are not selected. |
| Coherent flip i*sin(theta); Born flip sin(theta)^2 | `LocalUnitary.rotation`, `TwoStreamDispersion.born_flip` | Executed transition: Toll; not a tariff identity. | Supplied angle, no derived physical sector dependence. | theta on [0,pi/2]; Delta*theta. Same Born weight can have a different principal phase. |
| Wilson flip coefficient -r*beta/2 | `CarrierFlip.hop_split`, `flip_anticommutes` | Chirality-changing part of a hop. | Supplied common Wilson r; no generation or charge law. | An isolated Hermitian kappa*beta factor has angle kappa*tickDuration. Not the rest phase of the full product. |
| Detuning delta; native gap -2log(1-2p) | `NativeDetuning.generator_split`, `NativeFlavourWall.native_observed2` | On-site flip generator, not one pillar price. | Supplied class, p, link and detunings; the two walls may differ. | Original tick: r(p), F(r(p)); an isolated real delta*beta factor gives angle delta*tickDuration, F(delta*tickDuration). No physical tick selected. |
| Reference-axis crossings of beta | `NativeDetuning.beta_crossings`, `lepton_always_crosses`, `colour_crosses_iff` | Map/reference geometry. | Four of eight vector carriers cross; neither spinor class does. Within vectors the reference and colour axes differ. | Unlinked. This is an axis-incidence count, not a temporal flip law. |
| Fixed carrier-coordinate chirality with full colour-axis relabelling | `NativeDetuning.colour_invariant_flip_zero` | Constraint on representation, not a priced event. | Such a flip must vanish. This does not apply to colour in a separate payload register. | Zero for that restricted representation; it selects no physical massive sector. |
| Quarter root pulse: mean changed label 1/4, mean flag 1/8 | `RootPulseEvents.actual_mean_change`, `actual_mean_flag`, `actual_quarter_events` | Toll readout; changed state and comparison flag differ. | Uniform means agree across all carrier classes; individual carriers may be fixed. | Rotation angle gap(p)*t/2; quarter pulse pi/4. The period phase needs the pulse duration in ticks. |
| Interference flag (1-cos(x))/2 | `InterferenceReadout.phase_probability`, `DiagonalReadout` | Weighted flag cost for a retained comparison. | Depends on input state/reference and supplied phase. | x/2 for the comparator flip branch, not x itself; no physical period selected. |
| Actual repair: selected basis price toll, coherent reference response zero | `ActualRootRepair.classical_event_price`, `reference_response` | Map correction and Toll flag. | Same operator, different preparation/reference. | Unlinked. A readout cost is not a Hamiltonian rate. |
| Certain transfer sin(t*tau)^2=1 | `CertainTransferRate.certain_min`, `principal_transfer_area`, `principal_through_area` | Transfer event, with supplied pulse duration. | No derived physical sector duration. | Least positive area pi/2; general area asin(sqrt(q)) for transfer, acos(sqrt(q)) for through weight. |
| Governor credit chi/Delta = 2/43 | `ImpedanceTerms.governor_uniform`; PMHadrons `TollGovernor.governorPerSlot` | Governor restricts transitions; uniform cycle-credit allocation. | No generation, charge, colour or wall law. Hadron use is a composite role. | Unlinked. The signed pillar price is -2/43, not a probability. |
| Toll fraction 334/(32^3*5*172) | `uniform_toll`, `TollFilters.toll_as_filters`; PMHadrons `emissionBoundary_weight` | Toll: uniform boundary-event fraction. | Depends on the specified three-leg event, not a derived elementary sector. | Unlinked. No theorem says a chirality flip samples this boundary once per tick. |
| Toll filters 1/32, 1/32, 2/32, 1/5, 167/172 | `TollFilters`, `ProtocolToll.toll_from_sampling` | Toll/Protocol sampling factors. | Chosen product sample space and arity. | Unlinked; factorization is not temporal independence of flips. |
| One reserved address 1/RM = 1/172; eta = 171/172 | `E8Values.RM_eq`, `overhead_eq`, `SpeciesFootprints.Quark` | Capacity/address occupancy. | eta is used in declared quark ledgers, not a derived walk law. | Unlinked. |
| Aliasing sigma/RM=5/172; nonaliasing 167/172 | `TollFilters.nonaliasing_prob`; PMHadrons `emission_self_aliasing` | Boundary/Protocol admissibility. | Composite emission context, not an elementary turn selection. | Unlinked. |
| Viability distance and disturbance bound W/k | `MinimumMargin.persists_of_margin`, `Pillars.margin_iff` | Margin distance to a nonviable state. | Supplied disturbance, response and viable set. | Unlinked; distance is not probability. |
| Margin price 1/(31*6*43^2) | `ImpedanceTerms.margin_volume`, `marginTerm` | Margin configuration-volume price. | No sector law. | Unlinked; neither the reciprocal volume nor viability distance is a tick probability. |
| Phase survival 41/43; pion margin 32/33 | `E8Margin.phaseMargin_eq`, `pionMargin_eq`, `maskedCorrected_particle` | Margin survival correction. | Explicit decay-channel mask; particle channel gets no phase correction. | Unlinked; not a particle turn law. |
| Capacity pi*Delta; Map chi; Protocol -1/167 | `Impedance`, `LineCapacity.cell_pillars` | Capacity, Map, Protocol prices. | Baseline common prices. | Only Capacity has the proved two-stream maximum-phase identity. The other prices are not flip probabilities. |
| Handoff alpha; coherent through weight alpha | `HandoffAdmittance.handoff_from_conductance`, `pulse_calibration_transfers` | Transfer/admittance and reference renewal. | Label-blind under the stated Closure/calibration hypotheses. | Through pulse angle acos(sqrt(alpha)) on the principal branch; no supplied pulse-to-native-tick equality. |
| Two-leg series admittance alpha/2 | `NodeAmplitude.node_series`, `node_amplitude_value` | Node transfer network. | No physical species law. | Unlinked; series conductance is not a generator coefficient. |
| Q*sqrt(alpha), weak and strong vertex slots; payload Y | `CarrierCouplings.amplitude`, `WeakVertex.vertex_eq`, `WallExchange.H2` | Interaction/Protocol amplitudes. | Explicit charge/colour dependence and supplied Y; no free-rest-turn law. | Unlinked without the admitted generator, state and duration. |
| Supplied carrier requests / firing mask | `ClockedRootTrials.fire`, `ClockControlledRoot.update`, `CarrierReferenceCycle.carrierEvents` | Node controller and scheduled transitions. | Supplied request, phase or mask; no native physical sector law. | Unlinked to free amplitude turning. |
| Multi-flavour wall-transfer factor (det M)^n | `WallTransfer.history_factor`, `FermionFlip.flip_amplitude` | Conserved transfer/history amplitude. | Supplied flavour matrix and transfer number. | Unlinked; a history weight is not a tick mixing angle. |
| Euclidean Gibbs weights exp(-b*S) | `LatticeGibbs.weight`, `gibbs_isProbability` | Action measure, not real-time flips. | Supplied action and inverse scale. | Unlinked; normalization gives no per-tick transition rule. |
| Stationary-wall delta cubed = -product(kappa) | `OtherWallStationary.selected_flip` | Conditional wall/reference stationarity. | Depends on supplied directed links and selected wall. | Selects an algebraic detuning only under its kernel hypotheses; no physical sector tick angle. |

By the PM definitions, a flip **spent as a causal transition** has a Toll
role (`Requirements.Pillar.requirement`, `Pillar.regulates`). Governor
restricts transitions. Protocol coordinates them. A corrective flip can
also implement Map. These roles do not prove that the flip probability is
the baseline Toll fraction, nor assign a unique numeric coefficient.

## Node processing, reversals and supplied interfaces

| Result | What it proves | What it does not select |
| --- | --- | --- |
| `ReversalEvents.registrations_eq_reversals`, `footprint_cost` | Registration is a direction reversal for arbitrary supplied request fields. The event footprint has that cost. | An autonomous request rule or particle identity. |
| `NoGo.one_site_not_closed` | A one-reversal window is not a full-state return. Closed native cycles have even turn count. | A ban on average one over a longer cycle. |
| `SpacetimeProgram.program_registration_bound` | The supplied two-ring program has at most 86 registrations in 43 ticks. | A bound of 86 on an autonomous cycle of arbitrary length. |
| `ProgramWitness` | Conditional ring pillar predicates and witnesses. | Native preparation, a complete particle cycle, or six separately priced charges. |
| `RecordEncoding`, `CapacityLedger`, `ImpedanceLedger` | Finite encoding, supplied-load bounds and converter identities. | Metadata maintenance work, higher particle levels, or physical mass. |
| `IsolatedExcitation`, `IsolatedReceiverTrace` | Stationary vacuum examples, independent bank occupancy and supplied receiver traces. | An admitted autonomous vacuum/packet interaction. |
| `RootCollisionCharge.routes_preserve_electric` | Both supplied fixed-payload routings preserve carried charge. | The physical root/channel/stream admission or a selected collision law. |

Supplied-request and wire APIs remain conditional tools. They are not the EP
construction program. `WireSchedule` and `PolarMeasure` keep working notes in
Lean docstrings. Resource restoration and `JointSuccessorConstraints` concern
decay and renewal, not the sector spectrum.

## Generation orbits

These results constrain any later identification. None selects a mass or tier.
The slice group and the full clock-root stabilizer are different groups.
The scalar reading uses a second clock vector, so fixing the clock root alone
does not prove invariance of that reading.

| Module | What it proves | Limit |
| --- | --- | --- |
| `FootprintNoGo` | Single generation- and label-preserving root steps are the same 24 spacetime roots for all generations. A functional of that reachable set is generation-blind. | It concerns the stated single-step construction. |
| `GluedExcursions` | Exact two-root excursion sets, label restoration and clock/displacement histograms. | Root sums are not a native stream operation or elapsed tick count. |
| `GenerationOrbits` | The slice generators have key zero, hence act trivially on generations; invariant-cost consequences for that group. | This is not the full Closure-group calculation. |
| `FullGenerationOrbits` | The full raw group swaps two glue keys. The existing class-specific channel placement rejects that swap; the class-respecting generation action is trivial. | Neither a generation mass split nor its parity origin is derived. |
| `PMKAutomaton.ClockSymmetry` | Intrinsic aligned stabilizers Gplus/Gpm, common glue action, raw key swap and its reading limit. | The clock root is not the full two-vector clock reading. |
| `ClockSymmetryNormalForm` | Normal form of an arbitrary stabilizer element. | A proof layer, not another proposed symmetry group. |
| `ClockSymmetryFrames` | Finite signed-frame and root-word certificates for that normal form. | A certificate layer, not a particle rule. |
| `ClockSymmetryGenerators` | Exhaustive E8 reflection generators for the two intrinsic groups. | No physical cost is selected. |
| `PMKAutomaton.ClassicalLimit.PhaseReading` | Descending phase actions and the limits on scalar phase invariance. | Full-root scalar invariance is stronger than the retained-reading subgroup. |

## Triality, flip blocks and generation sectors

`TrialityWalk` tests the vector-plus-pair hypothesis. The raw clock-root group
has that partition. The joint retained placement need not have it. Only a
vector has a glue class; root words, frames, operators and wall-incidence
rules need covariance tests instead of a vector-class label.

| Breaker or input | Existing data | Result for the proposed exchange |
| --- | --- | --- |
| Spacetime clock direction | `ClockSymmetry.clock_chart`, `ClockAlignment.cu_key` | Vector key (0,1); raw Gplus and Gpm fix it and can exchange the other two keys. |
| Internal part of the same clock | In the existing epsilon chart, doubled projection (1,-1,-1,-1), class 3 | It is conjugate spinor in the carrier chart, not the lepton reference's vector class (`clock_internal_coordinates`, `internal_classes`). |
| Lepton reference axis in that chart | Doubled weight (2,0,0,0), class 1; aligned internal key (1,0) | Retaining this ray as well as the clock removes every nontrivial generation action, for both Gplus and Gpm (`reference_ray_fixes_generations`). |
| Full scalar clock reading | Uses cu and cv, not just the cu stabilizer | Silent-root counts for generation indices 0,1,2 are 2,8,0 (`silent_root_counts`). The pair is distinguished even when time sign is ignored. This is not a turn law. |
| Fixed native root words | `CarrierWeyl.word`, beta pairing of axes 0 with 2 and 1 with 3 | A lepton-axis sign flip fails to commute with beta (`lepton_flip_beta_obstruction`). The raw root permutation has different spinor fixed-point counts. |
| Coherent phase and selected odd sector | `OddCarrierPhase.phaseI`, `CarrierParity.embedding` | These are existing admissions. The restricted beta and Clifford links are the same in every carrier class (`beta_odd_readout`, `link_odd_readout`). |
| Oriented wall/channel placement | `EPLabelGen.channelKeyGen_wallClass`, `FullGenerationOrbits.classGroup_generation_identity` | The class-respecting group fixes all generations. It does not retain the raw spinor exchange. |
| Ordered cubic split, on-site coin and confined region | `SplitUpdate.update`, `WilsonSplit.onsiteCoin`, `ConfinedWalk` | More operator and boundary data than two axes. Their joint aligned triality covariance has not been proved. |
| Supplied p, detunings, links and duration | `NativeFlavourWall`, `RootTransferPhase` | No theorem derives their physical generation dependence. A supplied asymmetric link is not a derived breaker. |

The internal clock and reference have distinct discriminant classes in one
common chart. A change of triality frame cannot make two distinct classes the
same class. `reference_class_fixes_generations` proves the stabilizer result
without selecting a swap representative or a spacetime determinant sign.
The reference may instead be a transforming family of frames. No theorem
identifies that family with the assembled walk yet. The raw conditional tie
(`FullGenerationOrbits.raw_invariant_tie`) still holds when its invariance
hypothesis holds. It is not established for the joint retained data above.
`ColourRegister.colour_not_on_axes` also keeps physical colour in a separate
payload factor. The fixed-ray test does not identify physical protocol axes
with Dirac component axes or assign a physical cost to their incidence.

| EP index | Aligned E8 key / name | Native classes in placed channels | Omitted native index | Candidate flavour row under this transport |
| --- | --- | --- | --- | --- |
| 0 | (0,1), vector clock coset | Vector and spinor | 2 | Row 2, tau, conditional on the flavour basis premise. |
| 1 | (1,0), conjugate spinor | Spinor and conjugate spinor | 0 | Row 0, electron, under the same premise. |
| 2 | (1,1), spinor | Vector and conjugate spinor | 1 | Row 1, muon, under the same premise. |

`key_index_table`, `placed_class_table` and `placed_omission_unique` certify the
finite geometry. In contrast, `PacketCarriers 0` contains native classes
{1,2}, `PacketCarriers 1` has {0,2}, and `PacketCarriers 2` has {0,1}, in
zero-based carrier indices (`packet_class_table`). Placed EP generation g
has the class content of `PacketCarriers (g-1)`, not `PacketCarriers g`.
This is a class-content transport, not a full packet or energy-basis map.

| Native carrier class c | Raw beta entry | Fixed labels out of eight | Odd-coordinate flip and links | Cross-class entries |
| --- | --- | --- | --- | --- |
| 0: vector | 1 exactly at the root-word permutation target | 0 | beta; Wilson flip -r*beta/2; link (beta+i*alpha_j)/2 | Zero. |
| 1: spinor | Same permutation-entry rule | 4 | Same four-mode matrices. | Zero, including to class 2. |
| 2: conjugate spinor | Same permutation-entry rule | 0 | Same four-mode matrices. | Zero, including to class 1. |

`beta_entry`, `beta_fixed_counts`, `wilson_same_class`,
`wilson_cross_class_zero` and `link_cross_class_zero` give the entries.
`link_same_class` gives each entry as half the beta permutation entry plus
i/2 times the native alpha entry. `alpha_real_entries` gives root-word
permutation entries in directions 0 and 2; `alpha_phase_entry` gives the
existing within-class phase sum in direction 1.
The two direct-sum displays package the existing class-indexed APIs; they
are not a new physical coupling prescription. Raw fixed-point differences
concern all eight labels. They do not split the selected four odd modes.
There is no native two-by-two spinor-generation flip block here.
The gamma chirality flipped by `CarrierFlip.flip_anticommutes` is not a D4
glue-class label. Here beta is a root-word endomorphism, not a class-changing
triality map.

| Orientation-dependent structure | Does it split the pair? | Source and limit |
| --- | --- | --- |
| Sign of time | No derived energy split. Full clock silence already distinguishes the keys without a sign. | `silent_root_counts`; `PMKAutomaton.ClassicalLimit.PhaseReading.swap_has_no_phase_action`. |
| Spacetime parity of a raw swap | Not a necessary pair-splitting sign. Both determinant signs realize the raw swap. | `ClockSymmetry.swap_orientations`. Neither retains the reference ray if its key action is nontrivial. |
| Carrier chirality and beta word | Raw permutations differ, but their odd readouts agree. | `beta_fixed_counts`, `beta_odd_readout`; no sector-dependent amplitude follows. |
| Wall chirality and wall parity | The observed operation is identical in every carrier class. Retaining a placed wall can remove the exchange symmetry. | `CarrierClassBundle.wallParity_same`, `wallParity_preserves_class`; `FullGenerationOrbits`. |
| Reference orientation and gamma-five sign | Selects a reference wall/convention, not different class flip coefficients. | `ChiralityConvention.exchange_chi`, `reference_proj`, `orientation_flips_gammaFive`, `axis_swap_flips_gammaFive`. |
| Weak doublet sign | Acts within the placed channel class and wall; no derived generation turn split. | `EPLabelGen.weak_wall_invariant`, `weak_preserves_wall_pairs`; `CarrierRepresentation`. |
| Reconstructed complex phase and the selected alpha-1 route | The same positive i phase on every odd carrier class; no derived pair splitting. | `OddCarrierPhase.phaseI_sector`, `alpha1_intertwining`; calibration/admission and duration remain inputs. |
| Complex/CP orientation | Selects the stated CP-sign convention, not a rest energy. | PMFlavor `PMNSGeometry.selectedCPBranch`, `ReferenceFlavour.column2_difference_conj`. |

The raw clock exchange is EP index 1 with 2. Under the derived omitted-class
map (2,0,1), it becomes native omitted index 0 with 1
(`clock_exchange_transport`). PMFlavor's reference uses omitted index 1
with 2; it pulls back to EP index 0 with 2 (`reference_exchange_transport`).
Thus these are different residual exchanges in a common carrier chart.
An identity of bare Fin 3 labels would hide this mismatch. The table's flavour
names are conditional row labels, not particle identifications. Under that
class-content transport the clock pair would be the e-mu rows, not mu-tau.
No theorem maps the aligned walk's energy eigensectors to physical flavour rows.

`reference_z2_balance` needs invariant cost and a unique minimizer;
`mu_tau_column` also needs the charged-lepton basis identification. Equal
reference components do not mean equal rest energies. Moreover,
`GenerationBreaking.pmns_no_shared_state` excludes a shared protected mass
state for the supplied PMNS matrix. A symmetry of one reference column is
not a symmetry of both mass generators. Flavour files remain unchanged.

| Rest-energy setting | What the tree permits | Free or missing input |
| --- | --- | --- |
| Existing common odd-carrier vacuum | The same H(k,delta) in all three carrier classes; hence the same eigenvalues at common inputs. | `ClassAdmission.observed_class_symmetric`, `CarrierClassBundle.common_eigenvalue`; physical generation identification remains open. |
| Conserved EP generation sectors | Separate blocks H0, H1, H2. A conserved generation has no inter-generation flip entry. | Their admitted generators, states, p, detunings, links, tick and vacuum reference. No ordering is forced. |
| Conserved sectors plus an admitted pair exchange | H1 and H2 have equivalent spectra if the exchange intertwines them; their lowest energies then agree. In a scalar three-state reading the form is diag(a,b,b). | The extra invariance is not proved for the retained placement (`conserved_symmetric_form`). |

A nonzero two-by-two coupling between generations would change the conserved
key. It needs an admitted interaction and cannot be inferred from the
within-class chirality flip. `GenerationWalls.exchange_not_generation_only`
also warns that wall exchange in its incidence encoding is not an independent
generation-preserving operation. That encoding has not been identified with
the conserved aligned stencil. No turn angle, ordering or mass value is chosen.

## Upstream generator selection

`GeneratorConstraintBoundary` certifies the aligned 24-root alphabet, its
6/6/12 partition and the clock/reference/neither readout for PMAction's
`GeneratorConstraints` template. Full glue-key conservation follows from
root support. Physical invariant features, symmetry/frame admission and a
native execution-to-action map remain open. `GeneratorSelection` proves
only scoped diagnostics: fixed supplied attenuation is phase blind; positive
classical turn cost selects zero unless required work excludes it. Neither
result selects a particle generator or sector ordering.

## Mass and comparison ledgers

The target is a conserved-sector rest energy. A local classical transfer has a
proved centered-phase cost link; its transport to that physical sector remains
open. The
canonical scalar footprint price is `OccupancyCost.cost`. The physical event
unit and tick-to-time conversion remain the named inputs in [SCOPE](../../SCOPE.md#named-premises).

`LeptonMasses`, `QuarkMasses` and `TierLedger` keep declared comparison values
used by current consumers. Their canonical formulas are in
`PMSubstrate.SpeciesFootprints`. They are not derived from the amplitude-sector spectrum. The [substrate footprint table](../PMSubstrate/OVERVIEW.md#occupancy-footprints)
records counts and residuals. Its module docstring keeps ledger-shape notes.
No promotion workload or level-1 charged-lepton existence is assumed by EP.

| Comparison data | Status |
| --- | --- |
| Electron entry | One event has unit price; a physical electron identification is separate. |
| Muon and tau entries | Declared lepton footprints; no held-child or parent-period derivation. |
| Quark entries | Declared quark footprints; isolated colour footprints are not persistence certificates. Composite colour work belongs to PMHadrons. |
| Tier lists | Supplied comparison labels, not derived generation depths. |
| `KoideSplit`, `KoideSelection` | Algebraic results for their supplied amplitudes or generation record; not a native footprint derivation. |

## Tried and retired

Each hash identifies the relevant pre-retirement tree or result. Git retains
the former constructions and notes. `NoGo` keeps counterexamples that constrain later work.
Retired approaches are not open tasks.

| Approach | Why retired | Closing result or limit | Git hash |
| --- | --- | --- | --- |
| Derive ledgers by nested fermion levels and a muon parent | Counts, parent periods and promotion workloads were not derived. Ledger identities did not construct persistent systems. | Former `Muon.conditional_cost` was n + unresolved; `NoGo.phase_measure_not_event_count`, `unit_is_not_declared_quark_footprint`. | `9fbdf9d` |
| Infer six elementary charges from six pillar names | Pillar predicates do not assign six prices. Equal values do not identify resource ownership. | `NoGo.ring_pillars_do_not_force_six_prices`, `price_support_not_determined_by_value`. | `9fbdf9d` |
| Price full-record maintenance by a chosen Hamming code | An equally short reversible code changes the distance. | `NoGo.encoding_changes_distance`. | `9fbdf9d` |
| Force a fresh generation contact from period-end readability | A retained request can preload the generation. Identical observations cannot decode different initial identities. | `NoGo.preloaded_strong_family`, `no_reader_equal_initial_states`. | `9fbdf9d` |
| Minimize supplied flat ring programs to obtain particle masses | Supplied requests permit unit witnesses in every generation; they do not select native firing. A one-reversal window is not a closed cycle. | `NoGo.quiet_program_cost`, `NoGo.one_site_not_closed`. | `9fbdf9d` |
| Require occupied-background renewal before defining mass | Gross restoration is a decay/resource question. Net occupancy does not determine it. | `JointSuccessorConstraints.positive_matched_flows`, `net_debit_independent`; `BoundaryErasure.cycleErased`. | `9fbdf9d` |
| Classical autonomous-rule particle census | The Boolean receiver does not select the substrate amplitude generator. Full-cycle parity also excludes one turn per return. | `PMKAutomaton.ClassicalLimit.closed_cycle_even`, `NoGo.one_site_not_closed`; PMAction `RestPhaseBridge.exact_energy_conserved`. | `9df4480` |
| Stored per-site particle clock | Supplied clock copies were not derived from the native walk. The conditional 86-tick cycle is a comparison result only. | `PMKAutomaton.NoGo.Reader.no_packet_reader`, `no_receiver_field_reader`; `ClassicalLimit.SingleGate.unit_cycle`. | `9df4480` |
| Serialized carrier schedule as particle dynamics | Sector directions do not select native root events or a fixed full-symmetry serial word. | `PMKAutomaton.NoGo.CarrierDirections.no_integral_direction`, `SerialFrame.no_fixed_equivariant_frame`. | `9df4480` |
| Triality vector plus an equivalent spinor pair | Keeping both clock and reference rays fixes all three generation keys. Equal native readouts still do not select sector inputs. | `TrialityWalk.reference_ray_fixes_generations`, `beta_odd_readout`, `link_odd_readout`. | `b2f73e0` |
| Flat generator cost minimization as a particle law | Selection requires the native workload and action. The classical turn account alone selects zero, or has no positive minimum. | PMAction `GeneratorSelection.unique_classical_minimum`, `positive_no_minimum`; scaling ties require an explicit invariant-cost hypothesis. | `9df4480` |

## Charges

The canonical rule is `PMConstants.Hypercharge.electric`: `blAxis / 2 + t3Sign`.
The axis and sign are the carrier premises in SCOPE. A numerical charge table is
not an extra species input. Antiparticle charges reverse the species sign.

| Encoding | Charge source | Agreement result |
| --- | --- | --- |
| Packet | `ColourRouting.electric` calls the canonical rule on the carried packet. | `CarrierChannels.electric_transport` |
| EP channel | `CarrierChannels.electric` calls the same rule on its axis and sign. | `CarrierChannels.packet_charge_eq` concerns hypercharge, not electric charge. |
| Base protocol | `ProtocolInventory.BaseProtocol.charge` supplies axis and sign. | `ProtocolInventory.base_charge_values` checks the four outputs. |
| Species | `CarrierSpecies.charge` reads its base protocol. | `channelSpecies_charge` |
| Final state | `FinalStateBridge.DecaySpecies.charge` reads species and sign. | Charge conservation in `FinalStateBridge` and `SubstrateFinalStates`. |
| Channel ledger | `ChannelParticleLedger.channelCharge` reads the EP channel. | `channelCharge_eq_Q` |
| Carrier amplitude | `CarrierCouplings.amplitude` uses rational charge times `sqrt alpha`. | `neutrino_em_zero` |
| Charged W | `TopTransition.Boson.charge` uses the doublet charge difference. | The exact rational difference is one. |
| Electromagnetic coupling | `ChainCouplings.electromagneticCouplingSquared` is a squared coupling. | It is not a charge. |

## Decay and widths

The shared survival and positive-rate mean-life API is `PersistenceMechanics.Rates`.
EP supplies physical adapters. Stable zero-rate configurations do not receive a
zero mean life from a reciprocal convention.

| Topic | Module or declaration | Checked result | Supplied input |
| --- | --- | --- | --- |
| Routing | `ProtocolDynamics`, `SubstrateFinalStates`, `FinalStateBridge` | Charge-conserving finite descent and final-state bridges. | Physical final-state choice. |
| Survival | `DecayLaw`, `Survival`, `MeanLife` | Finite-tick law and continuum relation; shared constant hazard. | Persistence premises and rate. |
| Finite channels | `RateModel`, `BetaLattice`, `LeptonLattice`, `LeptonLifetime` | Finite mode sums and positive-rate lifetimes. | Mode set, support and scale. |
| Weak vertex | `WExchangeRate`, `VATrace` | Contact limit and spin trace. | Physical current and flux identification. |
| Massless width | `MuonRate.muon_rate` | `G² m⁵ / (192 pi³)` from the contact amplitude and measure. | Contact interaction, external states and flux. |
| Massive width | `MassiveWidth.closed_width` | Exact daughter phase factor. | Physical daughter and parent assignment. |
| Measure | `PairSphere`, `PairTensor`, `PhaseSpace`, `PolarMeasure` | Angular, radial and energy-shell integrals. | Physical scale and support. |
| Muon tree | `MuonLifetime`, `PhysicalUnits` | Declared lepton comparison masses and the canonical Fermi coupling give the tree width. | Fermi/VEV premises and SI unit anchors. |
| Muon correction | `MuonLifetimeCorrected`, `MuonQEDLoops`, `MuonLifetimeHigherOrder` | Certified intervals for supplied QED formulas. | QED coefficients and leptonic running law. |
| Tau scaling | `TauLifetime.tau_lifetime_tree` | Transports supplied muon-time and branch intervals. | Muon time and electronic branch. |
| Tau E8 | `TauE8.tauLifetimeE8_bounds` | Branch-conditional lifetime from the declared-mass muon width. | Electronic branch. |
| Tau correction | `TauLifetimeCorrected.tau_lifetime_corrected` | Corrects the supplied tree interval by phase, W and QED factors. | Supplied correction formulas; E8 running at both scales. |
| Neutrino comparison | `NeutrinoContext` | Floor-scale enclosures and conditional exclusion tests. | Supplied comparison window; e8p instantiates it. |
| Tau branches | `TauBranching.phase_bounds`, `parton_level`, `supplied_needs` | Leptonic phase ratio and branch/hadronic-factor relation. | Inclusive hadronic factor. |

## Supplied inputs and premises

Measured values belong to `tools/e8p/E8PConstants/Experimental.lean`.
The reporter supplies the tau electronic branch and, for the scaled-muon row,
the measured muon time. The tau running coupling uses `MuonQEDLoops.runningAlpha`
at the declared tau comparison mass. It has no measured running-coupling anchor. This is the same
supplied leptonic running model used at the muon scale, not a complete threshold model.
The van Ritbergen–Stuart series is supplied theory, not a measurement or a PM derivation.

## Premises and ownership

[SCOPE](../../SCOPE.md#named-premises) owns the named inputs. Carrier axes/signs,
clock placement, Closure, units and supplied decay inputs remain explicit
there. No measured value is introduced here. PMAction owns the amplitude
operator and generator work. The machine owns registration and renewal.
EP owns particle identification, comparison and physical decay readouts.
Conditional interface premises apply only to clients of those retained APIs.
