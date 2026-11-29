# PMElementaryParticles — checked results

## How EP works now

Work proceeds from the PMAction amplitude walk. The target mass is the lowest
vacuum-relative rest energy in a sector of conserved quantities. EP must
identify those sectors, compare their spectra with data, and study decay.
`PMSubstrate.OccupancyCost` is the event-cost ledger. Its expected classical
turn count has a proved small-rate link to a centered lazy-transfer phase
(`RestPhaseBridge.frame_kac_error`). This is not an identity with the coherent
Born turn probability (`TwoStreamDispersion.born_ratio_zero`).

PMKAutomaton supplies aligned-root and clock geometry. Its receiver ring is
a node-processing, registration and decay model. The receiver clock/census
route is parked as a particle-construction program. The existing amplitude
step does not need a clock gate to decide when to turn. The
[machine roadmap](../PMKAutomaton/TODO.md#roadmap-the-contract-ep-consumes)
tracks the remaining operator and sector links. See the
[amplitude inventory](../PMAction/OVERVIEW.md#amplitude-walk-and-the-rest-phase-bridge).
No mass comparison uses the new bridge yet.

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
internal operations to spacetime roots. No theorem gives their matrix
covariance under the same clock-fixing group that acts on these roots.
The root sum reads spacetime addresses;
the unitary split evolves a spatial slice with internal components. Their
clock-slice reduction and tick identification remain open.
No assembled-walk dispersion is proved.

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
| `AutonomousCycleBoundary.one_site_not_closed` | A one-reversal window is not a full-state return. Closed native cycles have even turn count. | A ban on average one over a longer cycle. |
| `SpacetimeProgram.program_registration_bound` | The supplied two-ring program has at most 86 registrations in 43 ticks. | A bound of 86 on an autonomous cycle of arbitrary length. |
| `ProgramWitness` | Conditional ring pillar predicates and witnesses. | Native preparation, a complete particle cycle, or six separately priced charges. |
| `RecordEncoding`, `CapacityLedger`, `ImpedanceLedger` | Finite encoding, supplied-load bounds and converter identities. | Metadata maintenance work, higher particle levels, or physical mass. |
| `IsolatedExcitation`, `IsolatedReceiverTrace` | Stationary vacuum examples, independent bank occupancy and supplied receiver traces. | An admitted autonomous vacuum/packet interaction. |
| `RootCollisionCharge.routes_preserve_electric` | Both supplied fixed-payload routings preserve carried charge. | The physical root/channel/stream admission or a selected collision law. |

Supplied-request and wire APIs remain conditional tools. They are not the EP
construction program. `WireSchedule` and `PolarMeasure` keep working notes in
Lean docstrings. Resource restoration and `JointSuccessorConstraints` concern
decay and renewal, not the mass census.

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
| `ClockPhaseSymmetry` | Descending phase actions and the limits on invariant gate sets. | Full-root scalar invariance is stronger than the retained-reading subgroup. |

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

The hash points to the last tree before this housekeeping deletion. Git retains
the full proofs and notes. `NoGo` keeps counterexamples that constrain later work.
Retired approaches are not open tasks.

| Approach | Why retired | Closing result or limit | Git hash |
| --- | --- | --- | --- |
| Derive ledgers by nested fermion levels and a muon parent | Counts, parent periods and promotion workloads were not derived. Ledger identities did not construct persistent systems. | Former `Muon.conditional_cost` was n + unresolved; `NoGo.phase_measure_not_event_count`, `unit_is_not_declared_quark_footprint`. | `9fbdf9d` |
| Infer six elementary charges from six pillar names | Pillar predicates do not assign six prices. Equal values do not identify resource ownership. | `NoGo.ring_pillars_do_not_force_six_prices`, `price_support_not_determined_by_value`. | `9fbdf9d` |
| Price full-record maintenance by a chosen Hamming code | An equally short reversible code changes the distance. | `NoGo.encoding_changes_distance`. | `9fbdf9d` |
| Force a fresh generation contact from period-end readability | A retained request can preload the generation. Identical observations cannot decode different initial identities. | `NoGo.preloaded_strong_family`, `no_reader_equal_initial_states`. | `9fbdf9d` |
| Minimize supplied flat ring programs to obtain particle masses | Supplied requests permit unit witnesses in every generation; they do not select native firing. A one-reversal window is not a closed cycle. | `NoGo.quiet_program_cost`, `AutonomousCycleBoundary.one_site_not_closed`. | `9fbdf9d` |
| Require occupied-background renewal before defining mass | Gross restoration is a decay/resource question. Net occupancy does not determine it. | `JointSuccessorConstraints.positive_matched_flows`, `net_debit_independent`; `BoundaryErasure.cycleErased`. | `9fbdf9d` |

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
clock placement, Closure, units, stored-clock tests and supplied decay inputs
remain explicit there. No measured value is introduced here. The machine owns
K1--K5. EP owns particle identification, comparison and physical decay readouts.
Conditional interface premises apply only to clients of those retained APIs.
