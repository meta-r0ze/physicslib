# SCOPE — the open physics frontier

The Lean tree is the ground truth for what is *checked*; each module's
`TODO.md` lists that module's residues. This file is the cross-cutting map
of the **open physics questions** — where the papers discuss them (cloned under the
sibling `PM/`, `PM-1-Arch/`, … repositories), what the tree covers, and whether the
item is a postulate, scoped out, a conditional relation, or a missing construction.
Update it when a frontier closes.

For the premises, inputs and open physics a reader should know about, see the
per-module `TODO.md` files; each folder's `TODO.md` has the working list.

## The model in one line
One finite E8 substrate + persistence (survival / hazard / selection). E8 values are
derived, then compared to SM values by `tools/e8p`.

## Coverage map

| Question | Papers | Tree status | Kind |
| --- | --- | --- | --- |
| Born rule (probability from amplitudes) | PM-2 `3_appendix_qm_fundamentals.tex` — "no Born-rule theorem … claimed"; `PMElementaryParticles.InclusiveMixing`, `PMKAutomaton.Machine.InterferenceReadout` | open | **postulate** |
| Measurement, basis selection, collapse | PM-2 `3_appendix_qm_fundamentals.tex` §Measurement; `PMAction.Measurement` | **built**: joint `⊗` space + controlled unitary interaction + pointer readout, and the **Born rule derived** (`born`); paper says the rule "can be stated once an observable, probability law and apparatus interaction are supplied" — now supplied | **construction done** (capacity-exhaustion / log2 preferred-basis still open) |
| Entanglement / Bell / no-signalling | PM-2 `3_appendix_qm_fundamentals.tex` §Correlations; `PMAction.Entanglement` | **partial**: two-system joint space, the Bell singlet, perfect correlation and entanglement (`singlet_not_product`) — the paper's "joint state space" need. **Built**: joint space, Bell singlet, perfect correlation, entanglement, and **no-signalling** (`no_signalling_singlet`: the singlet's marginal is `1/2` for a `Z` or `X` distant measurement). **Built**: joint space, Bell singlet, perfect correlation, entanglement, no-signalling, **and the CHSH inequality** (`chsh_eq`: the singlet's CHSH combination is `2√2`; `chsh_violates`: `2 < |CHSH|`, exceeding the local bound) | **constructed** |
| Lorentzian signature `(+,−,−,−)` | PM-1 `DerivedParameters.signature_witness`, `CliffordSignature` | postulated, not derived | **postulate** |
| Lorentz invariance / violation bounds | PM-1 `1_appendix_geometric_origins…`, PM-2 `2_entropic_action`; `PMElementaryParticles.PairIsotropy` ("Lorentz covariance … not asserted") | **partial**: `PMAction.D4Isotropy` proves the link directions (D4 roots / 24-cell) match a rotation-invariant distribution through **degree 4** (`quartic_isotropic`), so the leading *anisotropic* correction is degree 6 (O(a⁴)); the hypercubic alternative fails already at O(a²) (`hypercubic_not_isotropic`) and is excluded. **Open**: a full gauge-action correction formula and O(4) restoration in the continuum limit (the file flags both) | **partly built; continuum O(4) restoration open** |
| Quantum Yang–Mills | PM-2; PM-3 `4_D_temporal_allocation`, PM-5 `7_composites` | **mostly built**: finite-volume Euclidean Gibbs measure (`LatticeGibbs`), gauge invariance (`GeometricGauge.gibbs_preserving`), site-reflection positivity (`ReciprocalReflection.reflection_positive`), classical continuum limit (`LatticeSiteAction`), finite OS core (`Reconstruction`), volume-uniform gap of the diagonal PM cost with perturbative stability (`DefectGap`, `GapStability`), and a volume-uniform mass gap of the distinction substrate (`MassGap.SlabGap.slab_gap_explicit`, `CubicBox.box_transfer_gap`; flip-even sector). **Open**: the Osterwalder–Schrader reconstruction from reflection positivity (transfer matrix / Hilbert space), infinite volume, renormalized continuum, mass gap of the gauge layer (a separate continuous field, `NativePacketRouting.pure_permutation_refinement_trivial`; its gap is the general QYM problem) | **partly done; the general-QYM remainder out of scope** (AGENTS) |
| Cosmological constant / vacuum energy | PM-6 `5_dark_sector.tex`, PM-3 `6_geometric_depth`; `PMCosmology.Thermodynamics`, `Hypotheses` | conditional relations only | **model input** |
| Dark matter / dark energy (nature, dynamics) | PM-6 `5_dark_sector.tex`, PM-2 `7_tol_mar_spactime`; `PMCosmology.Scaling.darkRatio = 31/6` | count only, no dynamics | **model input** |
| Inflation / primordial spectrum / initial state | PM-6 `Modes` (`amplitude_free`, `power_free`), `Primordial` | open (source free) | **model input** |
| Full gravity (metric, Einstein eq., diffeomorphisms) | PM-2 `WeakField` (weak-field only), PM-6 `SubstrateLoad` | open | **missing construction** |
| Electroweak hierarchy / naturalness | PM-1/PM-3 (Higgs from `2λv²`) | not addressed (only the value) | **open** |
| Grand unification | PM-3 (a GUT-scale number only) | no group/dynamics | **open** |
| CPT | PM-2 `CPPhases` (T only) | not a theorem | **open** |
| Origin of the complex structure (why ℂ amplitudes) | PM-2 amplitudes | model choice | **postulate** |
| Electromagnetic matching `α⁻¹(0) = Z_geo` | PM-1 `7_correspondences.tex` §EM matching; `PMConstants.ResponseMatching` | **closed**: the constants layer *defines* `α` as the substrate's admittance (`PMSubstrate.causalCoupling := causalCoupling`), so `α⁻¹ = Z_geo` is a theorem and the impedance form is the rationalized-units normalization `g² = 4πα` (`matching_frontier_iff_admittance`); equivalently the electric calibration (`matching_frontier_iff_calibration`) at the electric ledger workload (`footprint_eq_electric_ledger`) | **closed**; content = the identification `α = κ`, tested in e8p |

## Named premises

These are unit definitions, identification or modelling premises, not theorem hypotheses hidden in
the text. Each appears once here; the owning TODO links back to this table.

| Premise | Where it enters in Lean | What depends on it | Free numbers / choices in the light-mass account |
| --- | --- | --- | --- |
| One event = one radian of rest phase per refresh (Δ ticks); m_e names this unit | `PMSubstrate.OccupancyCost.cost_oneEvent` | Phase-unit definition for the occupancy ledger, not a new particle-mass claim. It does not equate a clock tick or a classical reversal with one radian. | The event normalization is defined. Physical SI calibration is one positive scale, not a derived electron mass. |
| Chosen independent lines have real rest phases that add | `PMKAutomaton.LineCount.sector_needs_lines` (`hadd`) | Conditional ceiling lower bound. Root directions and channel counts do not supply the factorization or occupied line count. | Outside the light-spectrum account. |
| A physical root update takes a supplied positive duration kappa in electron time units; no theorem selects kappa | `PMSubstrate.ClockScale.TickDuration`; EP `PhysicalUnits.rootTickSeconds` / `rootPeriodSeconds`; `PMAtoms.physicalE8Period` (module `E8Tick`) | One canonical tick-to-time input. The unchanged atoms/e8p legacy candidate sets kappa = 1 and reports a whole 43-update block as an E8 tick. The context reversal-rate/mass relation is not an added PM premise. | One positive tick-duration scale kappa; no selected calibration. |
| One receiver tick is one root event | `PMKAutomaton.ClockSites.site`, `arrivals_are_lattice_steps`; `PMKAutomaton.RingReceiver.tick` | Conditional node line and ring traces, registration counts and supplied receiver routes | Outside the light-spectrum account. |
| Closure: a substrate-defined weight is invariant under the substrate symmetries that fix the clock | `PMKAutomaton.ClockTickWeights.forward_one_orbit`, `backward_one_orbit`; `PMKAutomaton.Machine.SliceHop.silent_words_eq_orbit`, `slice_uniform` | Equal weights of the six forward and six backward tick steps; tick-word costs. `ClockSymmetry.Gplus/Gpm` stabilize `cu`; their explicit swap does not stabilize the reading using `cv` (`swap_changes_clockReading`). Cost invariance for that larger action is conditional. | Outside the light-spectrum account. |
| The aligned spacetime `D4` has one clock-axis step equal to one E8 clock tick | `PMKAutomaton.ClockAlignment.a` … `beta`, `clockAxisRoots_counts`; explicit placement `PMKAutomaton.AlignedSectors.alignedSectorBasis`, `aligned_d4d4`, `alignedSectorBasis_eq`; `ClockEps.rootE8_clock`, `AxisHop.two_epsAxis_reads`, `SliceHop.clock_words_signs` | Replacing `sectorBasis`; clock-routed hop words; the aligned placement recheck | Outside the light-spectrum account. |
| Tier assignments `{0,2,3}` for up and `{0,1,2}` for down, electron and neutrino | `PMElementaryParticles.TierLedger.tiersFor`, `QuarkMasses`, `LeptonMasses` | Species mass ledgers, tier descent, decay channel tiers | Fixed legacy species/tier choices, independent of coherent light-spectrum data. |
| Legacy fermion ledgers and their baselines | `PMSubstrate.SpeciesFootprints.Grammar`; generic `PersistenceMechanics.LedgerSigns` | Values are comparison ledgers, not derived particle executions. The baseline-relative sign rule and finite inclusion-exclusion are proved. The 19 term magnitudes are nonnegative and all nine re-annotations preserve values exactly; physical roles, overlaps, baselines and pillar identifications remain open. Twelve implementation residual pieces are retained. A numerical comparison is not an exact fit or a derivation. | All 19 proposed physical term assignments remain readings; no light-spectrum free input is eliminated by a sign annotation. |
| Lorentzian signature `(+,−,−,−)` and complex amplitudes | `SCOPE` coverage; `PMAction` amplitude and continuum modules | Continuum limits, unitary amplitudes, comparison phases | Outside the light-spectrum account. |
| The EP protocol serial route and its admitted schedule | `PMElementaryParticles.WireSchedule.Premises` | Elapsed and paid route costs, writer traffic, scheduled readout | Outside the light-spectrum account. |
| The tau electronic branching fraction is a supplied input; the scaled-muon lifetime also takes the supplied muon lifetime | `PMElementaryParticles.TauLifetime`, `TauE8`, `TauLifetimeCorrected`; instantiated only in e8p from `Experimental.lean` | Tau lifetime rows; no measured branch or muon time is defined in src | Outside the light-spectrum account. |
| The heavy branch reads the supplied record and bank | `PMElementaryParticles.HeavyFlipControl`, `ElectricCompanionBank`, `ElectricChiralKick` | Heavy label branch, writer population, companion crossing | Outside the light-spectrum account. |
| The booked writer population and reset account | `PMElementaryParticles.WireReferenceCost`, `PMKAutomaton.Values` thresholds | Reference thresholds, erasure versus balanced-reset accounts | Outside the light-spectrum account. |
| The charged static offset and admitted matched ports | `PMElementaryParticles.ChargedInsertion.det_flip_at_resonance`, `ResonanceLift` | Conditional wall-operator lift and selector comparison counts | Supplied flip and incidence/occupied-port data. |
| The physical species association for decay and current readout | EP decay theorems, `ExternalStates`; `PMAction.NativeExternal` | Particle identification, decay channels and external-state readout | Outside the light-spectrum account. |
| The three persistence premises of `HazardForm` | `PersistenceMechanics.HazardForm`; `PersistenceMechanics.Rates` | Mean life, survival weights, lifetime comparisons | Outside the light-spectrum account. |
| Strong-CP and VEV structural premises | `PMConstants.VevPremises`, `StrongLedgerBounds`; `UnitTransferWitness` | Constant normalization, strong-CP selection, unit-transfer comparison | Outside the light-spectrum account. |
| The machine inputs `T,L,B,D,J,Q` and the tariff unit | `PMKAutomaton.Interface` conditional exports | Physical admission, booked work, detector support, supply and acceptance | Outside the light-spectrum account. |
| The cosmological load/response/continuity premises | `PMCosmology.Hypotheses.CosmoModel` | `H_late`, `S8_late`, background and composition comparisons | Outside the light-spectrum account. |
| The three carrier premises: both sectors carried to the vector class by triality, the sign as the doublet index, and the reserved (lepton) axis | `PMConstants.CarrierRepresentation` (`carrierStandard`, `charges_from_carriers`, `carrierCharges_eq_standard`) | The channel charge table, the channel types and multiplicities, every downstream charge; and, through `PMConstants.ReferenceAxis`, the colour subgroup and the hypercharge generator of the packet action | Outside the light-spectrum account. |
| Physical realization of typed sector pillar predicates | `PersistenceMechanics.PillarNecessity.six_necessary`; KA `SectorPillars.RealizesGeneric`, `GaugeMapAdmission`, `MarginAdmission`, `NodeLegPriceAdmission`, `VacuumProtocolAdmission`, `SpinBlindAdmission` | Generic necessity has explicit robust-disturbance/clock scope. Typed principal-line and Wilson-corner bounds and the gauge-Map screen are derived; physical full reference observability, viable set, coherence, leg prices and cycles are not selected. No confinement replacement is supplied. | Unselected physical predicates and executions; no unique full survivor count. The optional locked screen has 45 labels including 36 colour components before spin. No new mass input or pillar count is chosen. |
| An isolated persistent catalogue object is colour-singlet; this is not derived from ring Margin | `PMElementaryParticles.Catalogue.IsolatedColourPremise`, `persistent_subset` | Conditional isolated candidate filter only. KA `ColourMap` checks the proposed physical Map argument: a fixed reference does not make every readout colour-blind; the admitted typed colour-record drift and allowed correction algebra are still missing. Remove this input only after deriving exclusion from those dynamics. | Outside the light-spectrum account. |
| The representation content: one generation with a sterile singlet | `PMConstants.Hypercharge`, `RequirementTable` | The sixteen-channel inventory and its ledgers | Outside the light-spectrum account. |
| The weak `SU(2)` on the sign pair. Colour and the hypercharge direction are derived (`PMConstants.ReferenceAxis.axis_stabilizer`, `bl_unique`); the sign flip is the only move between the two carriers on an axis (`CarrierActions.same_axis_iff`), but that the action on the pair is the continuous `SU(2)` is not proved | `PMConstants.PacketGaugeActions` | Weak action on the packet, the weak ledger | Outside the light-spectrum account. |
| Refresh stiffness is counted per unit of conserved charge, not per unit of packet trace form | `PMConstants.GeneratorNormalization` | The generator normalization, the mixing value, `g` and `g′` | Outside the light-spectrum account. |
| The link transport form `θ = (g/2)W·σ + (g′/2)Y B`. The link charge `Y = 1` is derived (`LinkMass.link_charge_one`, `thetaY_one`); the transport form itself is not | `PMConstants.LinkMass` | W and Z masses from the inter-sector link | Outside the light-spectrum account. |
| The flavour comparison forms, aperture/forward composition, and reference-column, basis and CP-orientation readouts | `PMFlavor.CKM`, `PMNS`, `HalfTurnAperture`, `TransferAmplitude`, `ConductionRule`, `ReferenceFlavour.reference_omitted_pair_balance` | Conditional CKM/PMNS comparisons. Reference-cost invariance and uniqueness, the physical row/column map and the negative-sine branch are not selected by the native walk; the reference-only pair is not the raw clock pair. | Outside the light-spectrum account. |
| Substrate channel serialization with gap-only reconstruction and clock-discriminant selection | KA `SubstrateSchedule.execution_base`; substrate `ScheduleReconstruction`, `Selection`, `Channels` | Within these existing premises the base is 43 slots, 32 channel services, 11 idle, no adjacent idle. Each selected class has eight services per D4 sector. This does not identify a channel census with every physical primitive event. | No free global service-total integer: it is 32. Three omitted-class choices per D4 sector, input/output order and the labelled active pattern remain unselected. D4-sector/outer-wall identification is not assumed. |
| Physical sector/reference execution on that base | KA `SubstrateSchedule.Refresh`, `rate_conversion`, `remaining_card`, `class_residual`, `residual_does_not_fix_ratio`; `RestSchedule` retains the general event-count budget | Primitive execution needs one admitted joint labelled stochastic reference/sector execution. The active residual is 32 minus the reference booking; each selected class has eight minus its booked services. The eleven idle slots are not active opportunities. The general 22-to-43 window does not replace the fixed 32-service substrate base. | Reference-owned services, physical wall/class map, primitive attempt/read law and tick-to-slot conversion are open. The same booking permits every nonnegative scalar magnitude ratio and both positive reciprocal branches; physical admissibility is not proved. No per-type magnitude or branch input is eliminated. Timing tau is the same clock identification discussed below, not an extra independent mass parameter. |
| Reference ownership and compulsory maintenance on the forced refresh | KA `SubstrateSchedule.reference_labels`, `reference_stationary`, `reference_beta_zero`, `reference_fits`, `reference_class_eligibility`; PMAction `PersistentBackground`; PMConstants `ReferenceEconomy`, `ReferenceFrames` | Internal vector class, lepton axis and stationary reference-wall zero detuning are known. The specified lazy beta law then gives zero beta attempt. Reserved-read price and uniform-background minimization do not count maintenance/read work. | One unselected service booking and its physical admission, plus primitive read/repair execution. A supplied booking has 0 through 32 services; this is an accounting range, not a physical admissibility interval. No reference integer is selected and no carrier magnitude is removed. A nonempty same-class booking would exclude omitting class zero in its D4 sector, but that ownership contract is still open. |
| F1: single-line rest operator and a next-order electron unit distinct from one event | `MassCurrency.single_line_unit_obstruction`, `zero_and_line_capacity`; KA `LineCount.event_unit_fork`; `TypedModes.charged_lepton_currency_tension` | If a heavy/electron ratio exceeds pi*Delta, a single principal-phase line requires the electron to carry fewer than one event. Economy supplies zero first-order electron phase, so its physical nonzero unit must be a later correction. The phase-event definition remains unchanged. | Electron phase in events and its next-order dynamics remain free. Existing hadron/atom OccupancyCost ledgers are in events; reading them in electron units requires dividing by that electron phase and re-establishing their physical calibration. No ledger value is changed here. |
| F2: electron equals one event and heavy states use multiple independent lines | KA `LineCount.electron_unit_line_count`, `sector_needs_lines`; `MassCurrency.line_events_le` | With additive real line phases and the principal bound, n is at least ceil(m/(pi*Delta)); above capacity n is at least two. Economy's zero mode still needs the full next-order one-event correction. EP `MuonPillars` tests this working branch without deriving the muon: the static-wall width-one quantum fundamental mode has piDelta phase rather than the classical Delta turn count, a spatial spin turn has a half-angle phase, and Map provisioning does not supply the legacy -chi credit. Baseline-relative sharing/removal could subtract, but its physical muon mechanism is not derived. The feedback fixed point is algebraic; its leak schedule remains an input. | Occupied line counts and phase additivity require admission. The existing hadron/atom ledgers retain their electron-unit reading only under this calibration and their ledger-to-mode bridge. F1/F2 are two resolutions, not a theorem choosing either or excluding changes to the line model. |
| Alternative unsuppressed-link unit | PMConstants `VevDownstream.vev_downstream`, `ScaleConsistency.closure_exact`; link choice y=1 | Candidate scale v/sqrt(2), with masses read as dimensionless suppressions. The existing closure relates the supplied VEV scale and electron calibration; it does not independently select this unit or a physical unsuppressed mode. | One physical scale/mode identification and the suppression factors. Existing VEV and mass values stay unchanged; hadron/atom electron-unit comparisons still need conversion by the admitted electron suppression. |
| Physical calibration of the event to the observed electron, or to a derived next-order charged-lepton phase | `OccupancyCost.zero_phase_not_unit`, `unit_requires_correction`; KA `TypedModes.charged_lepton_currency_tension` | Substrate-unit reading fixes a unit without computing a particle. Electron-phase reading additionally needs the physical charged mode, a next-order correction and calibration: its zero first-order phase is not the priced event. Neither reading is selected. | One physical unit calibration and an undetermined next-order correction. If the total is one event and the first order is zero, the additive correction must supply one event. |
| One physical coherent rest tick and vacuum-relative phase reading | `PMAction.MassCurrency.energy_events`, `principal_energy_events`; `AlignedRestPhase.relative_eigenphase` | Exact currency is Delta times the per-tick principal phase. A Hamiltonian energy is equal to it divided by Delta only on its positive principal branch. Finite factor order and physical vacuum identification remain inputs. | Tick duration and vacuum energy/reference, plus a wrapping branch. These are conversion/identification inputs, not additional fitted carrier ratios. |
| The one-type closed-form light operator and equal small-carrier norms | KA `LightSpectrum.forward_event_invariants`, `reverse_event_invariants`; `CarrierRatio.economy_ratio` | Under the stated operator, Economy and norm premises, use the same canonical event conversion. This is not an exact identification of the effective singular spectrum with the full domain-wall gap. | Per type: magnitude coordinates k>0 and t>=0 (t>0 for a nondegenerate hierarchy) (equivalently a scale and magnitude ratio K/k=t^3). Carrier phases and cube-root branches do not change these singular spectra. Four right types are allowed; no species-blind reduction is derived. |
| Candidate loop-deficit correction to the first-generation mass | PMAction `CriticalLoop.critical_iff`, `critical_positive_margin`, `forward_deficit_det`, `conditional_ratio_error_bound`; EP `CriticalSpectrum` | Normalized gain is 1-eps_loop; raw signed gain is -(1-eps_loop). A supplied deficit lifts the determinant, but criticality does not imply a non-viable boundary or require eps_loop>0. First-generation mass as a Margin effect is a candidate identification. A physical perturbation, heavy-mode estimate and phase reading remain open. | eps_loop is a new unselected deficit coordinate on an admitted perturbation, not fixed by Margin weights, VEV shares, walk rates or node legs. Existing k,t, phases and orientation inputs remain. For F1 a derived deficit phase could supply the next-order electron unit; F2 still needs a one-event calibration and heavy-state line account. Neither fork is selected; this is distinct from TextureZero's off-diagonal perturbation. |
| First-generation texture and down-current GST readout | PMAction `TextureZero.epsilon_error`, `tangent_mass_ratio`, `arbitrary_basis_linear`; PMFlavor `TextureZeroReadout.DownSectorCarriesCabibbo` | Exact texture gives quadratic onset and exact tan-squared mass ratio; determinant zero alone does not select it. The comparison also treats the aperture as an angle, whereas existing CKM.s12 is its sine-entry reading. | One admitted physical texture/current frame, perturbation amplitude and third-state coupling law; the central readout sets the up angle to zero as a named hypothesis. A nonzero up angle needs a separately derived error bound. No existing carrier or unit input is eliminated. |
| Carrier identification with the reference-node process | KA `NodeCarriers.reference_class_direct`, `reference_wall_direct_zero`, `wall_asymmetry`, `one_leg_magnitude`, `two_leg_admittance`; PMAction `ReferenceRouting`, `ReferenceClassHop`, `NodeElimination`, `NodeAmplitude` | Reference-wall class incidence and direct-exchange suppression are proved. Conditional scalar network values are sqrt(alpha) and alpha/2, but the opposite-wall block is not constrained by reference stationarity. Direct-edge normalization, port boundary conditions, restoring process and common clock are not supplied. | No physical magnitude ratio has moved from free to derived. Per-type k and K/k, reciprocal tag and orientation remain inputs. Identifying scalar network attenuation with k/K on both walls would be an additional premise, not a consequence of routing or Closure. |
| Physical class-resolved carrier branch and per-type incidence orientation | KA `CarrierRatio.reciprocal_spectrum_ratio`, `resolved_ratio_distinguishes`; `GenerationIndex`, `FixedWalk` | The forward mass ratio cannot tag K/k versus k/K; reversing weighted arrows in the same order changes the hierarchy law. | A class-resolved reciprocal-branch tag and an orientation bit per type. The tag is a discrete ambiguity of ratio inversion, not another continuous parameter. |
| Primitive beta-flip attempt law and its physical execution | KA `SharedFlip.not_type_blind`; PMAction `OtherWallFlipEvent.attempt_probability` | Tensor placement permits type-conditioned rates. A lazy attempt fixes detuning only after its attempt probability and clock are supplied; Economy relates it to the carrier product. `RootTransferPhase.heat_matches` is an exact two-primitive-tick heat identity, not an opportunity-to-attempt-count law. | A type-dependent attempt law or the extra SpeciesBlindFlip premise, and its primitive-clock identification. Once supplied, gap(p) is derived, not another free number. Resonance couples the detuning magnitude to k,t; do not count it twice as an independent magnitude. |
| General crossing normalization beyond the unit-crossing closed-form subfamily | `ReferenceWallFactorization.reference_wall_factorization`, `WallSeesaw.seesaw`; KA `TypedModes.SameIncidence` | General physical crossings and their occupied-mode map are not selected by the restricted closed forms. | Three complex crossing entries per type in the general family; their magnitudes/phases and clock normalization need admission. These are not inputs to the unit-crossing restricted formula. |


Evidence for the phase-unit reading: Capacity is the proved principal-phase
aliasing limit πΔ per line and refresh (`PMAction.AlignedRestPhase.line_phase_bound`;
KA `WallRestPhase.capacity_comparison`). Thus `OccupancyCost.cost_oneCell_eq_inverse_coupling`,
read as cost(oneCell) = α⁻¹ events, is the cell-ledger claim “a cell carries
πΔ + the other pillar terms radians per refresh”. The phase bound supplies
that maximum line budget; it does not prove that a physical cell realizes
the full six-term ledger. A classical reversal is a separate count, with the
static-wall fundamental conversion given by `WallRestPhase.one_turn_to_phase`.

Three former rows are now narrower or derived. The link's unit hypercharge is a consequence of the
carriers (`CarrierRepresentation.carrierCharges_yukawa` with `carrierCharges_eq_standard`, read as
hops by `SectorLinks.standard_links`), and the subgroup selection of the packet action is a
consequence of the reserved axis (`ReferenceAxis.axis_stabilizer` for colour, `bl_unique` for the
hypercharge direction), leaving only the weak `SU(2)` on the sign pair.

Two former rows are fully derived. `PMElementaryParticles.ChannelPlacement.channelE8`
places the sixteen channels in the aligned internal D4. Its class table and
`referenceClass_eq_clock` identify library class `0` with the clock-carrying
vector coset, so the reference-class identification is a consequence of the
library conventions rather than a premise.

The amplitude links in `PMAction.TwoStreamDispersion` and `RestPhaseBridge`
use existing complex amplitudes and supplied operator parameters. Their
classical transfer rate, detuning, flavour link and energy reference are not
selected species laws. The scalar centering of an involution is not identified
with the physical vacuum energy. No new clock, particle or electron-unit premise
is added by these identities. Retired receiver-clock counterexamples are
conditional mathematical tests, not physical clock identifications.

## How each kind is closed
- **postulate** — state it once and stop calling it derived; the tree already flags
  Born rule / signature this way inside modules.
- **out of scope** — state once, as the Yang–Mills note does in `AGENTS.md`.
- **conditional relation** — derive the "if input X then output Y" (already done for
  the VEV, the interface correction, the cosmo rescaling; more is listed in the
  module `TODO` files).
- **missing construction** — build the object (joint state space, metric dynamics).

## Where the choices can be eliminated
`PersistenceMechanics/SelectionSymmetry.lean` gives the test: a model choice is
*derivable* iff the relevant symmetry is **discrete** and its cost forces a **unique
minimizer** (`unique_minimizer_fixed`). Discrete examples that close this way:
sector exchange (`SectorExchange`), the μ–τ balance
(`ReferenceFlavour.reference_omitted_pair_balance`), the uniform law (`LawSelection`).
Continuous symmetries (the CP-sign phase conjugation,
`ReferenceSelection.invariant_cost_tie`) provably tie and need a symmetry-breaking
input.

## Mass currency and downstream ledger dependence

`PMSubstrate.OccupancyCost.massEvents` is the canonical phase-to-event conversion.
It adds per-tick principal phase over a refresh; it does not take the principal
argument after all refresh ticks. `MassCurrency.domain_wall_events` uses the exact
full-wall gap. KA `LightSpectrum` uses its own effective singular energies in the
same units. The exact gap is not identically its leading seesaw approximation
(`MassCurrency.exact_gap_not_leading`). Their physical operator identification is open.

The resource `OccupancyCost.cost` is a separate additive ledger. Equating a
footprint to an occupied mode needs `ledger_mass_iff`'s equality, not a freely
chosen residual. Existing hadron/atom ledger aliases are resource accounts, not
competing coherent-phase definitions. In particular `Occupancy.occupancyMass`
already abbreviates `OccupancyCost.cost (cells ...)`.

Direct hadron users found by source grep are `MesonMasses`, `Occupancy` and
`NucleonBase`; `TollGovernor` and `StrangeCarrier` import `Occupancy`. `PMAtoms.SystemTower` consumes
the same cost algebra through `NucleonBase`/`Nucleon`. Their dimensionless cell,
residual and tower identities use the substrate event convention. The physical
mass interpretation additionally needs each ledger's footprint-to-phase bridge.
MeV conversions through EP `SharedUnits.me` / substrate `SIUnits.electronMassMeV`
(for example `MesonMasses` and downstream atomic conversions) use the electron
calibration reading. None derives an electron next-order phase from Economy.
The first-order typed charged zero is explicit; assigning the observed electron
unit to that zero is excluded. A next-order derivation and its normalization
remain a named premise, not a resolution by convention here.
