# E8Constants — overview of checked results

The module map for Paper III's constants, sectors, running and gauge factors. Build
instructions are in [`README.md`](README.md); the constant-by-constant open
dependencies are in [`TODO.md`](TODO.md).

The electron Yukawa is a comparison label, not a premise, and is not scored.

## E8 premise audit

Baseline SCOPE at `97c61b17`. Numbers identify original lines, including comparison
rows and the requested ParticleSubstrate bridges. No E8 source imports ParticleSubstrate.
The table follows uses in either direction without treating a downstream test as an
E8 premise. Purely downstream applications such as writer populations, colour-grid
placement, the Tier Ladder and flavour bookings are outside this census.

A = PM rule or definition, B = proved substrate result, C = duplicate to consolidate,
D = comparison convention, E = open choice. A mixed row gets E if an unresolved
choice affects a substrate conclusion. The last column specifies the boundary.

| SCOPE | Group and subject | Class | Evidence and remaining choice |
|---|---|---|---|
| 44 | Units · event radian | A | PM occupancy currency, `OccupancyCost.cost_oneEvent`. Naming the unit after an electron is D. |
| 45 | Units · independent lines | E | `LineCount.sector_needs_lines` assumes additive unwrapped phases. A product phase fixes a sum only modulo a turn. |
| 46 | Units · root duration | B | `ClockScale.mass_reading_iff`, `ModeRecord.tick_forced` already fix 1/Δ for a nonzero unwrapped mode. |
| 53 | Clock · receiver tick | E | `ClockRing.least_site_advance` selects one root for phase alone. It does not decide if a packet job needs more work. |
| 54 | Clock · weight symmetry | A | Closure on the actual clock stabilizer, `ClockTickWeights`. A symmetry moving the reading needs an extra invariance hypothesis. |
| 55 | Clock · aligned D4 step | B | `ClockAlignment.clockAxisRoots_counts`, `AxisHop.two_epsAxis_reads` for the displayed placement. |
| 58 | Units · signature and complex scalars | E | PM-1 G supplies one time direction. PM-2 works over ℂ. Signature alone does not choose a complex amplitude law. |
| 63 | Units · external particle names | D | `NativeExternal` supplies states. Identifying a detector species is downstream. |
| 65 | Normalization · strong CP and VEV | E | `UnitTransferWitness` needs the two inertia certificates and the history law of `SubstrateCharge`. `VevClosure` composes factors. `StrongLedgerBounds` tests colour coupling, not CP. |
| 66 | Execution · machine parameters | E | `ParticleSubstrate.Interface` takes a workload, detector and tariff. Distinct workloads on the same graph need not have equal price. |
| 68 | Inventory · carrier dictionary | E | `ChannelSymmetry.class_to_vector`, `CarrierActions.same_axis_iff`, `ReferenceAxis` supply possible coordinates. Choosing two banks, a distinguished axis and which operations preserve it defines the task. |
| 69 | Inventory · representation | B | `CarrierActions.enumeration` and `type_preserved` identify the entire typed table in the two-bank chart. The job inventory is grouped with 68. |
| 71 | Clock · serialization | E | `ScheduleReconstruction` selects 43 given one service per slot, gap-bit observations and discriminant candidates. A richer observer can read longer gaps. |
| 72 | Execution · table | E | `TableConsequences.assignment` requires one owner per job, complete clock correction and weak own-event reach. `alternative_same_total` tests cost alone. |
| 73 | Execution · sector period | E | `ClockSites.directed_frame` fixes successor. One restoring word per orbit and the attempt law do not follow from a phase projection. |
| 74 | Execution · controller | E | `ReservedRecord.closed_readout_zero`, `routed_response`. Choose live error, feedback limit and a fresh record stream. Closed reuse can undo a swap. |
| 75 | Execution · signed visits | E | `VectorChart.visits_of_fresh_errors` needs two distinguishable histories per key. Existing record inputs could carry the needed distinction. |
| 77 | Units · phase billing | E | Event counts need a phase-bearing operation and an occupied mode. SI conversion is D. |
| 78 | Units · unsuppressed link | D | `ScaleConsistency.closure_exact` changes units. Setting y=1 does not exhibit a populated mode. |
| 79 | Execution · robust margin | E | `MinimumMargin.minimum_iff` fixes W/R. `ReservedRecord.free_radius` leaves any common positive radius at exact reset. |
| 101 | Units · electron comparison | D | `TypedModes.charged_lepton_currency_tension` excludes a first-order unit phase. The observed anchor is separate from a correction theorem. |
| 102 | Units · coherent rest | E | `MassCurrency.principal_energy_events` needs a vacuum, ordered evolution and winding branch. |
| 103 | Transfer · light operator | E | `CarrierRatio.free_carrier_family` leaves scale and ratio in a specified equal-small-norm family. |
| 104 | Transfer · GST comparison | D | `TextureZero.arbitrary_basis_linear` limits the texture test. Reading a down angle as Cabibbo is downstream. |
| 105 | Transfer · node | E | `ReferenceRouting` and `NodeElimination` give incidence and a conditional network response. Port drive and carrier coupling are independent. |
| 106 | Transfer · orientation | E | `CarrierRatio.reciprocal_spectrum_ratio` leaves a reciprocal tag. Reversing arrows can also change the hierarchy. |
| 107 | Transfer · beta attempt | E | `OtherWallFlipEvent` maps a supplied probability to a gap. An idle attempt changes the probability without changing the service census. |
| 108 | Transfer · crossings | E | `ReferenceWallFactorization` allows three complex entries per type. Unit crossings restrict the operator. |

**Closeout on the same 28 baseline rows.** A 2, B 3, C 0, D 4, E 19. The two initial C rows (46 and 69) now point to derived B results. Counts track original questions, not the number of merged SCOPE entries. The four D rows are in [outside comparisons](../../SCOPE.md#outside-comparisons). Rows 72–75 concern the same execution, but fixing its phase clock alone cannot select error inputs or resource ownership.

The recurring question is which alternatives preserve the same local task. Compare
action only after fixing the work, information delivered, available records and
clock. A change of units cannot decide any of these.

**Inventory test.** `CarrierActions.index_bijective` and `type_preserved` match every carrier to the existing representation without fitting multiplicities. The axis and bank task matters. `WeakUniform.odd_counterexamples` permits a smaller support without the even Weyl action. `ReferenceEconomy.economy_unconstrained` prefers Q while `economy_selects_lepton` selects L given unbroken colour. `CarrierImplementation.step` supplies a stationary reversible implementation of the internal task.

## Carrier axes in the aligned typed model

The canonical placement is ParticleSubstrate `TypedModes`: spacetime spin and walls are separate from internal carrier type and charge. Generic observation, register-hop and tensor-readout results remain in E8Action. Their physical allocation, preparation, timing and prices remain inputs; the retired internal-axis realization supplies none of them.

`RepairBudget.ExactRepair` concerns the observed displacement after a prepared repair. `BudgetReadout.repair_derivative_id` fixes its derivative and `budget_readout` fixes its normalized additive, frame-independent price. The full reversible storage need not contract. Physical clipping is a separate identification in ParticleSubstrate.

`SectorObligations.refresh_exact_homogeneous` supplies repeated clean repair on a moving homogeneous lattice. `RecordSupply.disturbance_exported` locates the old signal and `ring_returns` shows why finite circulation is different. `ClockSites.phase_ring_not_supply` rules out indefinite clean supply on the 43 phase labels alone under retained swaps. A physical stream may project onto those labels while its full orbit remains open.

`WeakConfinement.least_transport` applies Selection at fixed output. The empty transport word wins against paid extra hops. If the job requires displacement or a hop is already paid for another task, this comparison is unavailable. The table still needs the local resource contract.

**Normalization and winding.** `VevHandoff.calibration_units` proves that summed doublet sampling doubles the calibrated action product of the single-event convention. That factor belongs to the sampling rule. It is independent of the common factor-repair count. `StrongLedgerBounds` encloses the colour coupling. Strong CP instead uses `ThetaBarSelection.selected_unique` with positive zero and unit winding weights. If the only histories have zero winding, every phase gives the same sum.

## Entry points

- Derive physical typed-sector admission, its reference/current contract and event price. Generic record and transport identities alone do not supply these inputs.

The weak clock cost in `ReferenceMaintenanceLedger.standard_prices` is a resource
weight. ParticleSubstrate `SubstrateSchedule.clock_account` relates it to channel
phases. `VevHandoff.reference_length` ties the electron anchor, lepton doublet, scalar and electroweak links to the same single factor repair. `one_repair_handoff` specializes the event calibration. It does not identify a toll with an elapsed duration. The summed reference convention in `ChainCouplings.chain_calibration` uses a different normalization for the product (twice the handoff value). The shared event count does not equate the two prices. Neither calibration supplies a disturbance amplitude.

## Nested rules and their applications

| Concept | Canonical source | E8Constants application |
| --- | --- | --- |
| Divisible service allocation | `PersistenceMechanics.CapacityPartitioning.Feasible` | General rule imports; no private feasibility definition. |
| Coarse description plus metadata | `PersistenceMechanics.ReversibleEncoding.encode` | `Interface.encode` applies it to quotient and remainder. |
| Reference and relative coordinates | `PersistenceMechanics.ReversibleEncoding.relativeEquiv`, `relative_restrict` | The nonself chart has the same information as the full relative chart. |
| Reflected-load budget | `PersistenceMechanics.ImpedanceMatching` | `SurfaceBudget` and `PersistentGain` use its reflection, transmission and admissibility. Values are unchanged. |
| Finite reference frame | `General.ReferenceCapacity` | Static payload bounds, equivariant periods, rotating words and the E8 grid. These are distinct specializations, not duplicate generic rules. |

Structure/conjunction feasibility, the two fibre cardinal presentations and the
relative charts have one copy each. Unique decoder, relabeling, idle-capacity and
interface consequences live with their upstream rule.
The generic rules constrain feasibility; applications still supply work, periods,
reference alphabets and reserve allocation. They do not infer higher-level work.

`Accounting`, `Hierarchy`, `Service`, `TransferPersistence` and `WorkSelection`
are now in PersistenceMechanics. `SteadyAllocation`, `PeriodicAllocation`,
`ColourRefreshCadence`, `BalancedAvailability` and `GaugePersistenceChoice` use
the upstream APIs. The nonnegative queue form and absolute-backlog form agree
(`CapacityPartitioning.bounded_queue_iff`); the zero-drift proof is not copied.

## Shared definitions

| Quantity | Definition | How E8Constants uses it |
| --- | --- | --- |
| Electric charge | `Hypercharge.electric` | Read B − L from the axis and isospin from the sign. Add half the axis value to the isospin. |
| Packet hypercharge | `RequirementTable.packetHypercharge` with `CarrierRepresentation.carrierStandard` | The left wall reads the axis. The right wall adds the signed link charge. `PacketGaugeActions.hyperchargeOperator` and `ChannelOccupancy.hyperchargeThirds` use the same table. |
| Conjugate hypercharge | `Hypercharge.conjugate` | Reverse the sign of the entries and exchange the labels in the right-wall pairs. |
| Wall gap | `LinkGapLaw.gapA`, `gapB` | Read a detuning gap in cutoff units (the wall/wire mechanism, mixing only; masses are ParticleConstants rows, `kappa = 1`, ParticleConstants `RowRecord.row_kappa`). |
| Running thresholds | `StrongRunning.three_flavors_inflate` | Thresholds enter as positive log intervals; colour counts have no absolute scale-free value (`ParticleConstants.ReadoutScale`). The `α_s^(3)(m_τ)` flow and the thresholds from the rows at `μ*` are in `HadronConstants.StrongDressing`. |
| Scalar stiffness cost | `E8Constants.scalarStiffnessCost` | The partition gives twice the scalar coupling. `ScalarLedger.twice_scalarGain_eq_stiffnessCost` relates it to the scalar gain. |
| Doublet repair chart | `ReferenceDirections.RepairDisplacement`, `ReferenceDirections.DoubletChart` | Use one reference doublet and one chart for the coherent and gauge repairs. |
| Fine-structure constant | `Values.alpha` | Read `E8Substrate.causalCoupling`. |
| Fermi constant | `Values.fermi` | `fermi_electronUnit` converts the GeV reading to inverse squared electron units. |

The experimental reference values are in
[e8p Experimental](../../tools/e8p/E8PConstants/Experimental.lean). The gauge and scalar
comparison proofs are in [ScaleComparisons](../../tools/e8p/E8PConstants/E8Constants/ScaleComparisons.lean).

## Next physical dependency for flavor

Three unordered distinct-class pairs are exactly three possible packet types.
`GenerationEncoding` proves that retaining all their independent generation/carrier
labels gives 48 modes, whereas the three minimal glue classes contain 24 native
labels. Every native carrier occurs in two packets. No injective native-only
encoding exists, including a linear encoding of coherent amplitudes. An explicit
encoding by native carrier × one binary tag preserves the complete complex pairing;
two tag values are necessary. This is a representation/storage theorem, not a free
physical gate or a selection of an extra memory factor.

Also, `Generations.same_class_loses` concerns the vector-only readout: keeping the
wall tag preserves distinctions in an equal-class packet. Conservation alone does
not exclude such packets. The three-pair classification therefore retains the
vector-faithful, unordered, distinct-class packet contract. Identifying the physical
generation states and their update, then deriving its breaking law, remains the
relevant prerequisite for Paper IV's parameter selection. Completion of gravity or
the thermal-floor example is not required for that work.

`GenerationHistory` gives a concrete retained-record route: a supplied reference
carrier in the companion occupied class encodes the missing binary distinction.
The map has an exact left inverse and its coherent embedding has E†E = I.
Its physical record preparation, location and renewal still need a model. Every
word in the tested native within-class simple-root gate set preserves the pair
type, including at the amplitude-matrix level. Thus this representation supplies
no generation mixing until a class-changing or relational update is identified.

The binary distinction need not be additional memory. `GenerationWalls` gives an
exact amplitude-preserving representation on wall × native carrier, using all
three classes on both walls and one class per wall in each packet. Precisely two
balanced incidence conventions work, related by wall-name exchange. However,
within either fixed convention, exchanging walls while keeping the carrier class
fixed changes the packet label in a class-dependent way. It cannot be treated as
an independent generation-preserving wall swap without a further identification.
This is a possible representation, not a proof of physical accessibility or of
the flavor current and full vacuum update on that representation.

## New shared route from Paper II

The generic coherent encoding proof, the unique-control maintenance theorem and
the two-frequency ray theorem live in Paper II (E8Action). This library cites
them by their E8Action names. Paper III keeps all packet/reference choices and
constant-specific arithmetic.

`CarrierPhaseComparison` now has an exact comparison construction for the
packet's involutive operations without an independent branch Z marker. It uses
Paper II's reconstructed root phases, and a spatial two-cell register is available
without borrowing the chirality wall. Admission, clean-cell preparation, clock
matching and the total primitive ledger remain inputs; nine forward spectral
calls are not priced as nine primitive events.

The abstract generation candidate is Paper II's direct bundle of supplied
common spacetime generators (`GenerationVacuumChoice`). It keeps a common wall action
independent of class and supplies exact generator/evolution observation. The
unbroken copies are degenerate and allow arbitrary class superpositions. Physical
generation/current identification and a breaking law are still required.

The canonical placement is ParticleSubstrate `TypedModes`: spacetime spin and walls are separate from internal carrier type and charge. Generic observation, register-hop and tensor-readout results remain in E8Action. Their physical allocation, preparation, timing and prices remain inputs; the retired internal-axis realization supplies none of them.

`CarrierRegisterChirality` rules out imposing naive packet/wall or packet/Dirac-
chirality matching as a reducing sector of the complete vacuum Hamiltonian:
gapped states cross both matchings already at zero momentum and detuning. The
two matching masks agree on the zero-mode kernel, including entangled payload
amplitudes. A zero-mode chiral-current identification therefore does not by itself
identify every ambient state.

## Certified model values

### Native constants reporter

Build and run the reporter from this directory:

```sh
lake build pm-constants
.lake/build/bin/pm-constants
.lake/build/bin/pm-constants --json --digits 18
```

Lean compiles this to a native executable through its C backend. Running it needs
neither Python nor a separate C driver. The JSON output is also a small interface
for comparison programs; numeric bounds are strings to preserve their exact digits.

The initial catalogue contains 14 entries: the impedance and admittance, partition
fractions, current colour-ledger coupling, current electron Yukawa, VEV ratio,
and the mass-scale quantities. `E8Constants.ConstantReport.catalog_sound` checks every
catalogue endpoint against its named real-valued model formula. Building
`pm-constants` requires this certificate module, while the executable links only
the lightweight runtime modules. No noncomputable real expression is evaluated.

Exact fractions are printed where available; other entries have certified closed
bounds. Decimal formatting rounds those bounds outward using rational arithmetic,
with a general Lean enclosure theorem and executable formatting checks.
`--digits N` accepts 0–50 and changes formatting only: extra digits do not narrow
the proved intervals. These intervals enclose the model formulas; they are not
experimental uncertainties or a proof that the formulas follow from bare persistence.
The supplied electron-mass benchmark is labelled as an external input, including
its use by the GeV-valued outputs. The reporter does not infer an absolute scale.

`./build.sh e8p` checks the compiled value reporter's Lean certificates,
formatting fixtures, and an independent Python test of the CLI and JSON.
The existing Python calculator remains available separately.

All interval endpoints are exact rationals in Lean.

| Quantity | Proved open interval |
| --- | --- |
| Geometric admittance α | (0.007297352562, 0.007297352563) |
| Current colour-ledger strong coupling | (0.11799520370, 0.11799520373) |
| Weak fraction | (0.2229053646, 0.2229053647) |
| Scalar self-coupling | (0.1294236602, 0.1294236603) |
| Current VEV-defined electron Yukawa | (0.00000293502845, 0.00000293502847) |

These are enclosures of the model formulas, not measurements. A mass input supplies the overall
unit; lattice dimensionless data do not supply an independent GeV scale.

## The controller and its assumptions

The physical controller behind the weak fraction, the VEV and the shared repair length:

- **Repair counts.** A root event acts in one gauge factor and the abelian phase rides on its
  amplitude, so Conservation and Economy give one event per displaced factor
  (`E8Action.Machine.FactorRepair`), and the repair must cover every displacement the factors can
  produce (`covering_least`). Hence the typed repairs `(2,1,1,1,1)` (`RootRepairRule.repairs_least`,
  `repairs_cover`), one event for the gauge links and the scalar (`SectorRepair.sector_least`), and
  one for the electron, a colour and weak singlet (`RootRepairRule.electron_one_event`, the VEV's
  repair factor). With them the event-priced chain gives equal weak and hypercharge indices and
  `clockRatio` (`rule_chain_mixing`).
- **Primitive events.** The comparison gate's coherent step is one root reflection at quarter
  period (`E8Action.Machine.CarrierRootGate`); refresh events are root reflections on two-carrier
  cells (`E8Action.Machine.RootMaintenance`); the comparison circuit's admission, preparation,
  clean record cell, gates and prices are each discharged (`E8Action.SpatialComparison`).
- **Weak assignment.** Given one electroweak owner per resource, require the clock
  owner to cover all doublet corrections. `WeakConfinement.clock_owner` then forces weak.
  Count a weak job only if its own site-fixed events can service it. With the uniform
  sign action, restoring the reference clears the weak component of every payload.
  `weakReach_iff` leaves the clock alone. Hypercharge owns the complement.
  `ReferenceMaintenanceLedger.alternative_unreachable` excludes the equal-cost alternative.
  `lift_with_shift` shows why a label action cannot by itself establish site locality.
- Not settled, and entering no constant: whether the nine-call comparison circuit
  (`CarrierPhaseComparison`) is the minimal schedule.

### Excluded controller routes

Stationary diagonal preparations with nonzero Q–u/Q–d hops miss the raw mixing; coherences fail
in the pairwise zero-onsite family; uniform or paired-reflection-invariant work does not recover
both raw-ledger readouts; a common repair length misses `clockRatio`
(`TypedRepairWork.common_repair_cannot_match`). Effective-stiffness ledgers, state-dependent
protocol work and more general dynamics remain open routes.

## Module index

Generated from `E8Constants.lean`'s imports (in import order) and each module's docstring heading.

| Module | Subject |
| --- | --- |
| `General` | Aggregator for the substrate-independent general rules (capacity, encoding, matching, nesting, service) |
| `Partition` | Conditional arithmetic of the paper's partition rules, with no empirical identification. |
| `Depth` | Positivity of the stipulated gravity formula; Planck normalization and impedance ordering |
| `PlanckReadout` | `planckMass = m_e/√α_G` with the CODATA `m_e` as unit input; `planckMass_bounds` (`1.22089354–1.22089358 × 10¹⁹` GeV), reported by `e8p` as `planck_mass` |
| `ReviewChecks` | Small review checks: tensor trace 8·3 = 24; idempotent projections have eigenvalues 0 and 1 |
| `Interface` | Exact versions of reversible remainder storage and a chosen real impedance |
| `Hypercharge` | Charge selection from specified conservation and coupling constraints |
| `Allocation` | What allocation equations select, and what finiteness does not select |
| `ElectroweakE8` | The proposed electroweak constants in E8 notation and their dependency graph |
| `Bulk` | Bulk propagation and the thermal floor |
| `Matching` | Exact interface matching is distinct from a small mismatch. Its unique |
| `CertifiedConstants` | Certified geometric values inherited from Paper I. Decimal endpoints are |
| `ReferenceFrames` | An internal reference and its resource cost |
| `SteadyAllocation` | Allocation from persistent finite queues |
| `RegulatoryBudget` | Clock credit and maximal uniform regulation |
| `ResourceSelection` | From specified resource processes to the allocation equations |
| `MatchedRegulation` | Exact matching selects a feasible gain with spare capacity |
| `FiniteService` | A finite scheduling witness and its quantization limit |
| `JointConstants` | Joint checks on the proposed electroweak constants |
| `GaugeSpectrum` | The neutral quadratic response and derived gauge mass relations |
| `ElectroweakBounds` | Certified consequences of the proposed formulas. `electronGeV` is the |
| `SurfaceBudget` | Apply the general reflected-load criterion to the stated Higgs/aperture |
| `WorkloadLedger` | Before selecting a coupling: what does the workload average count? |
| `TransitionLedger` | Primitive transition tolls versus composite operation costs |
| `AvailabilityAudit` | Availability measures and event semantics on the actual phase grid |
| `SelectedAvailability` | The availability mass is the selected law |
| `BalancedAvailability` | Collision semantics can give the aggregate payload count along each single |
| `ChannelDirectionLoad` | Quadratic direction loads of the actual minimal D4 glue-class vectors. |
| `PeriodicAllocation` | Allocation from cycle totals of the balanced collision model. |
| `ExclusionLawAudit` | Exact-update omission and conditional relational-load contracts |
| `LocalMaintenance` | A concrete local conservative transition and its measured cost |
| `RepairSpace` | Which changes could repair the joint electroweak residuals? |
| `ScaleConsistency` | One interface scale for all couplings? |
| `PersistentGain` | What persists at the scalar interface: maximal gain that pays for its own reflection |
| `ScaleResponse` | What a derived interface factor must contain |
| `StrongRunning` | The strong-coupling running test to the tau mass |
| `GaugeStiffness` | One rule for the gauge readouts: link stiffness proportional to refresh workload |
| `StiffnessIndices` | Per-sector normalization from the generation's channel content |
| `SectorLinks` | The inter-sector link is the scalar doublet; its hops carry `|ΔY| = 1`, which `LinkMass.link_charge_one` uses to derive the link's unit hypercharge |
| `ChiralAnomalies` | Gauge anomalies of the two-sector assignment |
| `BaryonNumber` | Baryon number from the axis ledger (`1/3` on colour, `0` on the lepton axis, matching `ReferenceAxis.bl`); native reversible gates preserve it, so a reversible update cannot create a baryon asymmetry (`no_asymmetry_from_reversible`) |
| `LinkMass` | W and Z masses from the inter-sector link |
| `WeakPair` | The weak action on the sign pair: its two moves (exchange, relative phase) close on the Pauli matrices, `su(2)` (`comm_is_third`); every Hermitian generator on the pair is `W·σ` plus a phase (`pair_generator`), so `LinkMass.thetaY`'s transport form is derived for any normalization (`transport_form`) |
| `LinkCustodial` | The opposite-sign interface term as custodial breaking of the link |
| `WMassTest` | The W mass as a parameter-free test of the clock ratio |
| `StrongLedgerTest` | Only one integer strong ledger survives |
| `RealUpdate` | A real update fixes θ ∈ πℤ; with `ParticleTransfer.CKM.jarlskog_real` it would also force J = 0 |
| `UnitTransferWitness` | The unit-winding witness from inertia certificates: a strictly row-dominant `B = Qᴴ H Q` with `N` negative diagonal entries gives `det H ≠ 0` and `negCount H = N` (`witness_of_certificate`), so `theta_zero_of_certificates` is `SubstrateCharge.theta_zero_substrate` with its count hypotheses replaced by two certificates. External premise: `tools/unit_transfer_certificate.py` checks the certificates for the `L = 3` trivial and unit-flux Wilson kernels (`162`, `163`) in ball arithmetic. Correspondence: spin matrices and Hermiticity (`E8Action.TorusWilson`) and the constant flux (`E8Action.TorusFlux`) are proved; that the script assembles `wilsonH` from those links is a reviewed code statement (in the module docstring), and the site order does not matter (a permutation leaves the certificate's `B` unchanged). |
| `HermitianMass` | Hermitian link masses: θ̄ = θ, with CP violation still allowed in mixing. Superseded for θ̄ by `ThetaBarSelection`; kept for `cp_with_hermitian` and its two remaining users |
| `VacuumWeight` | The vacuum weight `Z` of the winding sectors: `θ = 0` is the least-cost CP-conserving vacuum |
| `ColourCount` | What fixes the colour ledger: an exploration |
| `SectorExchange` | Sector exchange makes the link mass Hermitian; one doublet's phase cancels in θ̄ |
| `ColourChannels` | Colour refreshes the coloured channels: `L₃ = 12η` |
| `ResourceLedger` | Shared versus per-channel resources: one rule for the weak and colour ledgers |
| `GaugeLedgers` | One rule, one table: all three gauge ledgers |
| `RequirementTable` | The requirement table from the representation and the forced charges |
| `StrongLedgerBounds` | Certified enclosures for the colour-ledger strong coupling |
| `ContentWeight` | Conditional comparison of common stored-content weights |
| `EventStiffness` | Gauge stiffness from Paper II's event law |
| `GaugeGroupFactor` | Gauge group factors from the event-priced D₄ action |
| `ReferenceStiffness` | Reference stiffness from the event-priced D₄ continuum limit |
| `ChainCouplings` | All three gauge couplings from the event-priced D₄ chain |
| `CompactCouplings` | The coupling limits (`event_limit`, `lepton_weak_limit`, `colour_limit`) for transports of a compactly supported C² connection, with no separate cubic-consistency premise |
| `ScalarNormalization` | Scalar normalization from the event-priced D₄ chain |
| `RunningResponseLink` | Matter running coefficients from Paper II's spin and orbital response |
| `LatticeOrbital` | The orbital `−1/3` from the substrate's lattice polarization: the subtracted lattice integrand (`E8Action.PolarizationShellIntegral`) on the shell `lo < |k| < hi`, divided by `|q|²`, is the continuum orbital term up to `4K a² π²(hi²−lo²) + 16P(1)|q| π²(1/lo−1/hi)` (`lattice_coefficient`), and the `q²` coefficient along a unit direction tends to `−(1/3)(δ − uu)·2π² ln(hi/lo)` as `a, |q| → 0` jointly (`lattice_orbital_limit`). Scope: continuum shell, not the Brillouin-zone sum; the constants are crude and say nothing about the lattice correction at a given `a`. |
| `RunningDerived` | Paper III's running tests on derived coefficients |
| `WeakSpectrumLinks` | Paper II's W-exchange vertex and exact wall spectrum, applied to Paper III |
| `VevEntry` | How the VEV enters the wall masses: the inter-wall link is excluded |
| `SectorObligations` | Sector obligations from the record bound and the reference repair |
| `ReadScale` | One rule for both matching scales |
| `OnShell` | Why an executing mode is read at its mass |
| `LinkFromEvents` | The W/Z mass form is the leading event-law link response |
| `ScalarSector` | The scalar sector against data without the predicted VEV |
| `LinkGapLaw` | Link laws for the wall gap in cutoff units, with their Higgs coupling modifiers. |
| `VevAccounting` | Which subtraction the VEV formula can persist with |
| `VevHandoff` | The handoff under the event calibration: `α⁻¹ = 4π · N_sys · (toll·m)` |
| `DepthEvents` | The gravitational attenuation from the event law: why `α`, and why `α^{43/2}` |
| `CarrierRepresentation` | The channel representation from Paper I's carriers |
| `Generations` | Three unordered distinct-class pair types under the vector-faithful packet contract |
| `GenerationVacuumChoice` | Native class-sector vacuum as an alternative readout contract; no selected masses or generations |
| `CarrierPhaseComparison` | Exact comparison on packet involutions, with controlled phases and supplied spatial cells |
| `BetaUniversality` | The rank rule for the beta coefficient fails its own universality test |
| `GravityAccounting` | Which channel count the gravitational coupling can persist with |
| scalar accounting (measured G_F/m_H selection) | moved to the e8p comparison layer (`E8PConstants.E8Constants.ScalarAccounting`) |
| `ScalarLedger` | `scalarBudget = σ−χ = 3`, `scalarLabels = ν+σ+χ = 23`, `scalarGain`, `scalarGain_eq`, `twice_scalarGain_eq_stiffnessCost`, `scalarMassSq_eq`, `scalarBudget_eq_movedCount`; factorised scalar ledger. |
| `BoundaryStorage` | The gravity residual's boundary-storage term |
| `CarrierActions` | Actual finite carrier operations behind two representation columns. |
| `CarrierImplementation` | A finite register realization of the carrier actions. This is a local |
| `CarrierPhaseResponse` | Hypercharge-sensitive carrier readout. The existing charge/axis premises |
| `CarrierSwapSchedule` | Concrete reversible two-field implementations of the carrier gates. |
| `ColourRouting` | Paper V's internal-address interpretation, as a precise finite quotient. |
| `ColourRefreshCadence` | Capability, requests and refresh cadence are distinct operational contracts. |
| `ColourPhaseMaintenance` | Phase-response constraints on maintenance weights. Three balanced diagonal |
| `ColourGeometricLoad` | Actual carrier quadratic load restricted to colour, under the existing |
| `CurrentConstants` | Public snapshot of the current manuscript formulas. The old dressed Yukawa |
| `LinkSpectralResponse` | Discharge spectral data from the actual W/Z link response. The spectral |
| `LinkMassExponential` | The W/Z mass form under the ordinary matrix exponential. |
| `ColourWallCrossing` | Bare wall exchange preserves the physical axis permutations on the vector class and their extensions to all three classes. Weighted exchange requires orbit-constant coefficients. The packet colour blocks commute with a generation-only crossing on independent registers. A faithful encoding of the original on-site β and axis swap cannot make them commute. |
| `PacketGaugeActions` | Common unitary weak and colour actions on the actual packet, with the |
| `PacketTraceForm` | Exact quadratic trace form of the common packet representation. These |
| `MeanTraceResponse` | Controlled quadratic response of uniform comparison on a finite Hermitian |
| `GaugeTraceNormalization` | Consequences of the actual packet trace indices for the ledger reading. |
| `SelectedColourLoad` | Close the conditional selection-to-colour chain for an arbitrary positive |
| `GaugePersistenceChoice` | What persistence selects once work has an operational meaning. |
| `ReadoutAccounting` | The W mass decides how the gauge ledgers enter the coupling law |
| `GeneratorNormalization` | Which generator normalization the gauge ledgers price |
| `ReferenceCharge` | The common reference carrier fixes the charge-unit normalization |
| `SharedReference` | One reserved cell, one reference: the weak and hypercharge refreshes share it |
| `ColourReference` | Colour reads the payload: the ledger `12η` |
| `ReferenceAnchor` | What the lepton-doublet reference supplies elsewhere |
| `ReferenceStabilizer` | What the lepton-doublet reference leaves unbroken |
| `ReferenceDirections` | How many directions the electroweak actions can move the reference |
| `RegulatoryMaximin` | Equal regulatory gain from maximin, and the count 23 from the measured coupling |
| `ReferenceRestoration` | Three closures for the scalar ledger |
| `ReferenceLink` | The scalar link carries the reference's charge |
| `ReferenceMasses` | What the reference gives the gauge bosons |
| `ReferenceEconomy` | Economy places the references; unbroken colour picks the lepton doublet |
| `PersistenceClosures` | Closures by persistence |
| `ReferenceAxis` | The reference singles out the lepton axis |
| `RequirementRows` | Which frame rows the electroweak refreshes cover |
| `RequirementComplement` | The rest of the requirement table: complement and per-channel routing |
| `TableConsequences` | Canonical owner, coverage and reach contract (`Premises`), derived resource partition (`assignment`) and `end_to_end` |
| `SubstrateCharge` | The winding charge from the substrate's transfer count, continuous on invertible histories; `θ = 0` without Lüscher's construction; the unit-transfer history is certified outside Lean (`tools/unit_transfer_certificate.py`) |
| `WeakLocality` | Weak's events do not move: they reach the clock row only, miss the wires, and are restored with the reference |
| `WeakConfinement` | Clock-owner coverage and the weak reach test used by `TableConsequences.assignment` |
| `ReadoutScales` | Where each readout is matched |
| `RunningLinks` | Paper III's running coefficients come from Paper II |
| `MatterRunning` | Paper II's dynamics applied to Paper III's derived content |
| hypercharge scope (measured W-mass selection) | moved to the e8p comparison layer (`E8PConstants.E8Constants.HyperScope`) |
| `PreparationSelection` | The uniform preparation as an instance of law selection; `packet_preparation_uniform` is placement-free (any injective placement of the packet channels into the 32 substrate channels), with the placement supplied by ParticleAction (`ChannelPlacement.packetChannel`) |
| `StableReadout` | Why the colour formula pairs `α(0)` with `α_s(M_Z)` |
| `RegulatoryLabels` | The 23 regulatory labels are the coordinates of a link hop |
| `GenerationParity` | Within one convention the equal-class crossing sits at (wall-`true` generation, wall-`false` generation) `= (h + 1, h)` (`crossing_entry`), never at a transposed position (`transpose_disjoint`), so the link is Hermitian only if zero (`hermitian_only_if_zero`): the wall-parity exchange symmetry is broken by the vacuum's convention. |
| `ParticleTransfer.GenerationWeak` | Class index `0` is the vector class, the weak carriers' (`weak_carrier_is_vector`); a vector carrier makes exactly the change `1 ↔ 2` between the two light generations (`weak_edge_true`, `weak_edge_false`); every change at the heavy generation `0` needs a spinor carrier (`heavy_edges_spinor`), so it comes through the reference node. Only the relative orientation of convention and charged-current wall is physical (`relative_orientation`). |
| `ParticleAction.Transfer.GenerationCurrent` | Within one convention no single-wall shift changes the generation (`no_single_shift_changes`); a single-wall carrier plus an `E₈` glue move does (`shift_true_then_glue`, `shift_false_then_glue`, `glue_is_intermediate_label`): a directed 3-cycle per wall. The vector-class carrier edge joins the two non-`v` generations (`edge_carrier`). |
| `ParticleConstants.GenerationDiagonal` | Within one convention no single allowed move is a generation-diagonal mass (`diagonal_flip_changes_class`, `crossing_changes_generation`); an equal-class crossing plus a single-wall carrier is, in either order (`composite_cross_then_shift`, `composite_shift_then_cross`), and the carrier's class is the generation's own label (`composite_carrier_is_label`). Reading: one heavy generation (label `v`) and two light. |
| `GenerationOrientation` | `GenerationWalls`' generation `g` is the glue pair `(e (g + 1), e (g − 1))` with label `e g` (`type_label`), for every identification `e`; `side` picks one orientation per label (`orientation_split`); a whole-generation wall swap keeps the label and leaves the convention (`swap_keeps_label`, `swap_leaves_convention`); a single-component crossing changes the two walls by unequal amounts, not a move of `E8Action.GenerationSector` (`single_crossing_unequal`). |
| `VevLedger` | factorised VEV ledger `slotCount · α⁻¹ · (1+α/D_eff) · (1−Y/(σ−χ)) · m_e`, `vevLedger_eq_vev`, `noiseDenominator_eq_orthogonal`, `boundaryDenominator`; formal inputs of this ledger: channels as frame, wires carry no boundary area, one-repair anchor, noise on the `D−1` reference-orthogonal axes, and the `m_e` unit. Several are discharged later in the composition (`VevClosure`: `slotCount_closed`, `noiseAxes_closed`, `boundary_closed`, `oneRepair_closed`; `RootRepairRule.electron_one_event`); what stays open after composition is listed in `VevClosure`'s row. |
| `InterfaceResponseLaw` | `interfaceFactor = 1 + perMode·activeResponseModes`, `interfaceFactor_eq = 1+5·perMode`, `interfaceFactor_sigma`, `exact_repair_linear`; assembles the linear response from existing exact-repair/maximin facts. |
| `InterfaceGeometry` | uses `E8Substrate.Derived.configDim` for the five modes, `activeResponseModes_eq_sigma`, `uniform_five_weights` from `PersistenceMaximin`, `geometric_weight_in_window`; no duplicate spatial/boundary definitions. |
| `InterfaceWeightWindow` | `deltaRWeight`, `weight_window`: the Z-anchor window selects effective spectral weight `N=5`; `weight_four_low`, `weight_six_high`, `effective_weight_eq_sigma`. |
| `InterfaceSpectralCandidate` | simplest isotropic D₄ root sum `Σ=24/(q²+2)`, `Ksub=1+αΣ`, `deltaRsub`; `simple_root_sum_excluded` shows `Δr(0)>0.08`, outside the Z-anchor window. |
| `InterfaceCorrection` | Defines the W/Z correction `deltaR = 1 − 1/k` and proves its decomposition. |
| `ScalarVevLink` | `zPhiCalibrated`, `vsubOfVev`, `canonicalVev_vsubOfVev`, `w_mass_from_vev`, `z_mass_from_vev`; the substrate amplitude is recovered from the VEV once the scalar normalization is calibrated. |
| `VevDownstream` | `vev_downstream`: positivity, `G_F=1/(√2v²)`, `m_H²=2λv²`, exact electron closure; `w_mass_from_canonical_vev` conditional on `vev = canonicalVev`. |
| `VevClosure` | `VevFactor`, `VevStatus`, `factorStatus`, `factorProduct`, `vev_closure`, `slotCount_closed`, `noiseAxes_closed`, `boundary_closed`, `oneRepair_closed`; composed VEV closure ledger. |
| `VevCorrections` | Substrate VEV forms with a variable noise divisor or effective dimension. Measured-window checks live in `E8PConstants.VevWindow` and `E8PConstants.VevFormPulls`. |
| `VevNoise` | The VEV's noise divisor is the three spatial axes |
| `VevBoundary` | The boundary admittance `χ/(Dπ)` as `χ` closures in parallel around a width-`D` boundary (Barbier, Descartes, Ohm) |
| `VevImpedance` | The VEV's topological factor as a series impedance: node `α⁻¹` then the `D` axes in parallel with the boundary admittance `χ/(Dπ)` |
| `NeutralCurrent` | The photon and Z couplings from the reference's mass form |
| `RepairBudget` | The scalar budget from one exact repair of the reference |
| `BudgetReadout` | What the scalar budget reads from a repair |
| `CoherentBudget` | The scalar budget with the coherent restorer as the repair |
| `TangentResponse` | The real drift family's response totals 3 |
| `WalkTrials` | The finite walk protocol read against the scalar ledger |
| `GaugeWalkBudget` | The scalar's repair with the weak doublet on its own payload index |
| `NoiseShare` | Exact repair clears the reference axis, and symmetry shares the residual equally across the three spatial axes. |
| `VacuumModulus` | θ = 0 is unique under the modulus too, once the trivial sector counts |
| `WindingWeights` | The winding-sector weights are positive: what `θ = 0` still needs |
| `ThetaBarSelection` | The selected vacuum has `θ̄ = 0` for any quark mass phase |
| `WallParityExchange` | θ̄ = θ from the wall exchange that is a symmetry |
| `ChannelOccupancy` | The sixteen channels are one observed generation, with no slot to spare |
| `ReflectionCharge` | The reflection charge rate `c` |
| `VevReadout` | The VEV corrections as one exact repair, read out once |
| `VevEvent` | The VEV is read from an event, and events happen only on spatial hops |
| `CarrierReadoutOrbits` | Classify basis-preparation weights invariant under the actual weak flip |
| `WeightedReadoutResponse` | The event/response map for supplied nonnegative preparation or work weights. |
| `GaugeReadoutWeights` | Response indices for every type-invariant incoherent basis preparation. |
| `LinkPreparation` | Stationary diagonal preparation under inter-type transfer. The generator, |
| `ControllerLedger` | `ControllerCandidate`, `controllerCost`, `BaselineAdmissible`, `TargetAdmissible`, `AllEqualAdmissible`; `baseline_controller_least`, `target_controller_least`, `allEqual_controller_least`; `physicalController = baseline least-cost`, `physicalController_cost=15`, `physicalController_components`; `gaugeController = target least-cost`, `gaugeController_cost=21`, `gaugeController_mixing` | final physical controller implementation |
| `TypedRepairWork` | Price supplied type-dependent integer repairs using the actual comparison |
| `PrimitiveReadoutSymmetry` | A paired carrier-reflection action tests the six-type preparation freedom. |
| `ReferenceMaintenanceLedger` | Executable conditional ledgers and a partition countermodel |
| `SectorCapabilities` | Capabilities of the actual carrier operations |
| `GenerationVacuumChoice` | Existing class-sector vacua and unbroken class degeneracy |
| `CarrierPhaseComparison` | Marker-free comparison on the actual packet permutations |
| `ColourNormalization` | The colour generators' trace normalization is not a separate choice |
| `ControllerIdentification` | Physical controller identification |
| `Provenance` | The degrees-of-freedom ledger: which headline constants are predictions |
| `RegisterWidth` | What `η = 171/172` needs from a cell when the reference is a stored value |
| `ResponseMatching` | The electromagnetic matching as a substrate response equation (S5) |
| `RootRepairRule` | The typed repair lengths from the gauge factors |
| `SectorRepair` | Whether the gauge, scalar and fermion sectors share one repair length |
| `WeakUniform` | Why the weak refresh acts uniformly on its sector |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | ParticleSubstrate `TypedModes.onSites`, `liftInternal`; E8Action `SectorObservation`, `RegisterHamiltonian`. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | ParticleSubstrate `TypedModes.onSites`, `liftInternal`; E8Action `SectorObservation`, `RegisterHamiltonian`. |
| `CarrierRegisterChirality` | Full-state matching obstructions and zero-kernel agreement |

The node handoff uses these constants in
[ParticleSubstrate.HandoffAdmittance](../ParticleSubstrate/HandoffAdmittance.lean).
The [transport overview](../ParticleSubstrate/OVERVIEW.md#node-registration-records-and-decay)
gives the reversible receiver model and the relation to conductance.

The generation-sector modules `GenerationEncoding`, `GenerationHistory` and `GenerationWalls`
are in [E8Action](../E8Action/OVERVIEW.md); `GenerationVacuumChoice` is here. The constants reporter is `tools/e8p`, which reads this library through
[`Values`](Values.lean) alone.

## Internal carrier-axis counts

`ExchangeAxis` is the canonical home of the six/two vector-axis counts and the
all-touch spinor counts. These are internal displacement
counts, not a placement of Dirac components or a physical carrier-amplitude law.
The reference-wall class routing is separately owned by E8Action `ReferenceRouting`.

## Canonical channel observability

`CarrierChannels` and `ProgramClasses` moved here from ParticleAction, without duplicate
sources. The sixteen-channel axis/sign readout and weak/colour/hypercharge
invisibility tests can now feed ParticleSubstrate without a reverse paper import. These
internal gauge tests leave fifteen labels; they do not exhaust the typed
spacetime/key observables or prove isolated-colour confinement.

## Six-pillar presence audit

The `RequirementTable`, `RequirementComplement`, `BalancedAvailability` modules do not yet instantiate
`PersistenceMechanics.PillarNecessity.Model` with their own dynamics. Named ledger terms,
rate factors and routing constraints do not establish the six lifetime
mechanisms. See [TODO](TODO.md#six-pillar-necessity-execution-bridges-still-open)
for the mechanism missing in each system. No numerical definition changes.

## Carrier direction register

`CarrierDirectionRegister` is the canonical finite geometry that HadronSubstrate
`StrangeCarrier` uses: directions=sigma, a point singleton and a whole
line register, with `directionRegister_card` and `line_register_card`.
Cardinality is derived from these definitions. Occupied independent lines,
a particle's tier and its per-refresh phase execution are not selected.


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Reference axis, carrier charges and colour-equivariant link constraints | GenerationKeys; E8Action.GenerationWalls and CyclicSeesaw | ParticleSubstrate typed geometry; ParticleAction catalogue; ParticleConstants carrier/mass readings | Check the carrier/reference contract. GenerationWeak now belongs to ParticleTransfer. |
