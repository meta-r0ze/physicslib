# PMElementaryParticles — checked results

## How EP works now

Work proceeds from the bottom up. PMKAutomaton supplies an autonomous update
rule, its invariants, and a census of recurring localized patterns. EP uses
those results to identify particles. EP then compares the results with data
and studies decay. Mass is reversals per period, priced by
`PMSubstrate.OccupancyCost.cost`. A finite count identity is not a particle
identification. The [machine roadmap](../PMKAutomaton/TODO.md#roadmap-the-contract-ep-consumes)
sets the inputs EP needs. No ledger formula selects the rule.

## Current scorecard

| Target | Proved or computed result | Limit |
| --- | --- | --- |
| Photon-like moving pattern | Kind 1 has a recurring zero-turn moving pattern; `AutonomousRing.recurrent_passive`. | Electromagnetic identity and polarization remain open. |
| Electron-like at-rest pattern | `ScheduleGates.unit_cycle`: primitive return 86, two turns, zero drift and average 1 under the time-periodic schedule coupling, with no per-site phase field. The stored-copy tests remain checked. | Native active-slot visibility and packet/channel action are not derived. All 32 own-slot gates give the same unit average. |
| Proton | `CollisionBoundary.no_confined_collision_only` excludes binding by the tested collision-only occupation rule. | Blocked on a native collision rule (K2) and an aligned 1+1 lift (K4). No proton census is certified. |

The [serialized-schedule K1 test](../PMKAutomaton/OVERVIEW.md#k1-test-the-serialized-substrate-schedule)
has a two-event labelled reader. This is conditional on native event visibility;
`ClockPostulates.schedule` itself only reconstructs the indexed gap profile.
No copied clock is present in the new time-law model. No E8-native replacement
has yet been admitted, so the stored-clock comparison modules are retained.

The [carrier-slot follow-up](../PMKAutomaton/OVERVIEW.md#k1-carrier-slot-identification-and-the-first-k2-consequence)
certifies the 32-count as sector directions. They are norm-one projections,
not individual E8 root events. Central reversal preserves their glue classes.
A fixed serial word cannot have full clock-group equivariance. Thus no native
electron follows yet. Serial polling separates different carriers but does
not select pass versus exchange on a shared carrier. A bound of 32 is a
single-occupation bound; two-port routing permits 64 named turns per frame.

## Programs, reversals and supplied interfaces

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

A native candidate's mass account is its reversal average per period. The
canonical scalar footprint price is `OccupancyCost.cost`. The physical event
unit and tick-to-time conversion remain the named inputs in [SCOPE](../../SCOPE.md#named-premises).

`LeptonMasses`, `QuarkMasses` and `TierLedger` keep declared comparison values
used by current consumers. Their canonical formulas are in
`PMSubstrate.SpeciesFootprints`. They are not derived from the new autonomous
census. The [substrate footprint table](../PMSubstrate/OVERVIEW.md#occupancy-footprints)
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
