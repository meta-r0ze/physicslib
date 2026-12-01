# PMConstants — overview of checked results

The module map for Paper III's constants, sectors, running and gauge factors. Build
instructions are in [`README.md`](README.md); the constant-by-constant open
dependencies are in [`TODO.md`](TODO.md).

The electron Yukawa is a comparison label, not a premise, and is not scored.

## Carrier axes in the aligned typed model

`CarrierRepresentation` reads **internal D4** axes and signs. They are not
spacetime Dirac coordinates. KA `TypedModes` keeps the eight internal minimal
vectors as a separate tensor factor from the spinor/wall Sites space. EP
`TypedModesBridge` identifies its (2,0,0,0) reference with the existing aligned
internal reference and proves that its placement has zero spacetime Clifford
image. The charge table is unchanged. The old `CarrierVacuumSector` placement
on the same axes is incompatible with conserved nontrivial colour
(`ColourRegister.colour_not_on_axes`); migration remains open. Factor separation
does not derive carrier rates, physical sector admission or a common flip law.

## Entry points

- `Values`: single canonical façade for downstream papers — the current
  dimensionless constants plus the derived electroweak values, mirroring
  `PMSubstrate.E8Values`. Later papers should import this instead of reaching
  into `CertifiedConstants`, `CurrentConstants`, `ElectroweakE8` or
  `ElectroweakBounds` directly; `Values.current_snapshot` is the combined entry.
- `CurrentConstants.current_snapshot`: the current manuscript values.
- `Partition`: partition constants written directly from the E8 record.
- `ElectroweakE8`: canonical electroweak constants written from the E8 record.
- `FlavourDressing`: the reference deficit over the spatial outlets `1 − (1−η)/(D − 1) = 515/516`.
- `TableConsequences.end_to_end`: the weak fraction from the derived requirement table.
- `ChainCouplings.chain_couplings`: all three couplings from Paper II's D₄ gauge action.
- `SectorObligations`: the reference/update contract (exact refresh, weak ownership, colour reads).
- `ReadScale`, `OnShell`: the matching scales from persistence and frame independence.
- `VevEntry`: how the vacuum value enters the wall-gap law (law A).
- `GenerationEncoding`: exhaustive three-pair classification, the distinction between
  pair types and independent physical generations, and exact retained-label storage.
- `GenerationHistory`: an actual companion-carrier encoding, its coherent isometry,
  and the generation-preserving action of native within-class root words.
- `GenerationWalls`: a representation on two-wall carrier labels, its two balanced
  incidence conventions, and the nontrivial action of wall exchange.
- `GenerationVacuumChoice`: tests the pair contract against Paper II's actual
  class-sector vacuum and its unbroken class degeneracy.
- `CarrierPhaseComparison`: the exact marker-free root-phase circuit and supplied
  two-cell comparison register applied to the actual packet permutations.
- `CarrierRegisterModel`: separate occupied Boolean banks for actual vacuum and
  packet labels; exact coherent readout for the beta word and packet operations.
- `CarrierRegisterVacuum`: the full native vacuum generator lifted to those banks,
  with unitary evolution and exact all-state readout.
- `CarrierRegisterChirality`: tests of packet/wall/chirality matching against the
  full vacuum, and the agreement of the matching rules on its zero kernel.

## Nested rules and their applications

| Concept | Canonical source | PMConstants application |
| --- | --- | --- |
| Divisible service allocation | `PersistenceMechanics.CapacityPartitioning.Feasible` | General rule imports; no private feasibility definition. |
| Coarse description plus metadata | `PersistenceMechanics.ReversibleEncoding.encode` | `Interface.encode` applies it to quotient and remainder. |
| Reference and relative coordinates | `PersistenceMechanics.ReversibleEncoding.relativeEquiv`, `relative_restrict` | The nonself chart has the same information as the full relative chart. |
| Reflected-load budget | `PersistenceMechanics.ImpedanceMatching` | `SurfaceBudget` and `PersistentGain` use its reflection, transmission and admissibility. Values are unchanged. |
| Finite reference frame | `General.ReferenceCapacity` | Static payload bounds, equivariant periods, rotating words and the E8 grid. These are distinct specializations, not duplicate generic rules. |

Structure/conjunction feasibility, the two fibre cardinal presentations, and the
relative charts were checked equivalent before removing the copies. Unique decoder,
relabeling, idle-capacity and interface consequences now live with their upstream rule.
The generic rules constrain feasibility; applications still supply work, periods,
reference alphabets and reserve allocation. They do not infer higher-level work.

`Accounting`, `Hierarchy`, `Service`, `TransferPersistence` and `WorkSelection`
are now in PersistenceMechanics. `SteadyAllocation`, `PeriodicAllocation`,
`ColourRefreshCadence`, `BalancedAvailability` and `GaugePersistenceChoice` use
the upstream APIs. The nonnegative queue form and absolute-backlog form agree
(`CapacityPartitioning.bounded_queue_iff`); the zero-drift proof is not copied.

## Shared definitions

| Quantity | Definition | How PMConstants uses it |
| --- | --- | --- |
| Electric charge | `Hypercharge.electric` | Read B − L from the axis and isospin from the sign. Add half the axis value to the isospin. |
| Packet hypercharge | `RequirementTable.packetHypercharge` with `CarrierRepresentation.carrierStandard` | The left wall reads the axis. The right wall adds the signed link charge. `PacketGaugeActions.hyperchargeOperator` and `ChannelOccupancy.hyperchargeThirds` use the same table. |
| Conjugate hypercharge | `Hypercharge.conjugate` | Reverse the sign of the entries and exchange the labels in the right-wall pairs. |
| Wall gap | `LinkGapLaw.gapA`, `gapB` | Read a detuning gap in cutoff units. The occupancy-cost bridge is open. |
| Running thresholds | `PMSubstrate.SpeciesFootprints`, `StrongRunning.mZ` | Read the charm, tau and bottom occupancy costs. Read the uncorrected E8 Z spectrum in electron units. |
| Scalar stiffness cost | `PMConstants.scalarStiffnessCost` | The partition gives twice the scalar coupling. `ScalarLedger.twice_scalarGain_eq_stiffnessCost` relates it to the scalar gain. |
| Doublet repair chart | `ReferenceDirections.RepairDisplacement`, `ReferenceDirections.DoubletChart` | Use one reference doublet and one chart for the coherent and gauge repairs. |
| Fine-structure constant | `Values.alpha` | Read `PMSubstrate.causalCoupling`. |
| Fermi constant | `Values.fermi` | `fermi_electronUnit` converts the GeV reading to inverse squared electron units. |

The experimental reference values are in
[e8p Experimental](../../tools/e8p/E8PConstants/Experimental.lean). The gauge and scalar
comparison proofs are in [ScaleComparisons](../../tools/e8p/E8PConstants/PMConstants/ScaleComparisons.lean).

## Next physical dependency for flavour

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
the flavour current and full vacuum update on that representation.

## New shared route from Paper II

The generic coherent encoding proof, the unique-control maintenance theorem and
the two-frequency ray theorem now live canonically in Paper II. Their old Paper
III names remain available. Paper III retains all packet/reference choices and
constant-specific arithmetic.

`CarrierPhaseComparison` now has an exact comparison construction for the
packet's involutive operations without an independent branch Z marker. It uses
Paper II's reconstructed root phases, and a spatial two-cell register is available
without borrowing the chirality wall. Admission, clean-cell preparation, clock
matching and the total primitive ledger remain inputs; nine forward spectral
calls are not priced as nine primitive events.

The simpler generation candidate is Paper II's direct bundle of the actual
class-sector vacua (`GenerationVacuumChoice`). It keeps a common wall action
independent of class and supplies exact generator/evolution observation. The
unbroken copies are degenerate and allow arbitrary class superpositions. Physical
generation/current identification and a breaking law are still required.

`CarrierRegisterModel` now gives a configuration-space witness for independent
spinor and payload labels. Two supplied banks use 32 Boolean registers in total;
one occupied register in each gives 256 encoded label pairs. The vacuum coordinate
embedding supplies an isometric 128-mode spinor–payload readout. The existing
native beta word and all packet permutations (including weak and colour) act on
separate banks and have exact all-state readout. Paper II owns the general
encoding, occupation conservation and operator-expression/evolution proofs.
The banks' allocation and preparation, full vacuum/current schedule, physical
reference/comparison integration and prices are still required. This is an
explicit representation candidate, not a selected physical state space.

The extension `CarrierRegisterVacuum` now supplies the full generator for every
momentum and detuning. Paper II's `RegisterHamiltonian` implements its entries as
occupation-dependent register hops and Hermitian completion; evolution conserves
total occupation and each payload bit on all sectors. The higher-occupation
completion and coherent hopping admission are specified choices. The actual
real-space split schedule, reference/current attachment and prices remain open.

The generic vacuum/encoding proofs are now canonical in Paper II's
`RegisterVacuum`; the Paper III modules retain their packet specializations and
compatibility names. Paper II also supplies `RegisterSplit`, `RegisterInteraction`,
`ChiralRegisterCurrent`, `RegisterReference` and `RegisterControl`: a shared finite
spatial register/current/record construction, with explicit memory, exact readout,
unitary evolution and a clock. Choosing and preparing that construction as the
physical model, attaching the packet charges and pricing its admitted gates
remain application/physical obligations.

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

The initial catalog contains 14 entries: the impedance and admittance, partition
fractions, current colour-ledger coupling, current electron Yukawa, VEV ratio,
and the mass-scale quantities. `PMConstants.ConstantReport.catalog_sound` checks every
catalog endpoint against its named real-valued model formula. Building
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

## The controller (settled)

The physical controller behind the weak fraction, the VEV and the shared repair length:

- **Repair counts.** A root event acts in one gauge factor and the abelian phase rides on its
  amplitude, so Conservation and Economy give one event per displaced factor
  (`PMKAutomaton.Machine.FactorRepair`), and the repair must cover every displacement the factors can
  produce (`covering_least`). Hence the typed repairs `(2,1,1,1,1)` (`RootRepairRule.repairs_least`,
  `repairs_cover`), one event for the gauge links and the scalar (`SectorRepair.sector_least`), and
  one for the electron, a colour and weak singlet (`RootRepairRule.electron_one_event`, the VEV's
  repair factor). With them the event-priced chain gives equal weak and hypercharge indices and
  `clockRatio` (`rule_chain_mixing`).
- **Primitive events.** The comparison gate's coherent step is one root reflection at quarter
  period (`PMKAutomaton.Machine.CarrierRootGate`); refresh events are root reflections on two-carrier
  cells (`PMKAutomaton.Machine.RootMaintenance`); the comparison circuit's admission, preparation,
  clean record cell, gates and prices are each discharged (`PMAction.SpatialComparison`).
- **Weak confined to the clock.** Weak's events are internal and do not move, so they reach the
  time row only; wires are displaced along a root; the uniform weak action is restored with the
  reference (`WeakLocality`). So the requirement table's premises follow and the weak fraction is
  `1849/8295` end to end (`WeakConfinement.weak_fraction`).
- Not settled, and entering no constant: whether the nine-call comparison circuit
  (`CarrierPhaseComparison`) is the minimal schedule.

### Excluded controller routes

Stationary diagonal preparations with nonzero Q–u/Q–d hops miss the raw mixing; coherences fail
in the pairwise zero-onsite family; uniform or paired-reflection-invariant work does not recover
both raw-ledger readouts; a common repair length misses `clockRatio`
(`TypedRepairWork.common_repair_cannot_match`). Effective-stiffness ledgers, state-dependent
protocol work and more general dynamics remain open routes.

## Module index

Generated from `PMConstants.lean`'s imports (in import order) and each module's docstring heading.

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
| `LinkCustodial` | The opposite-sign interface term as custodial breaking of the link |
| `WMassTest` | The W mass as a parameter-free test of the clock ratio |
| `StrongLedgerTest` | Only one integer strong ledger survives |
| `CPPhases` | A real update fixes θ, and also forbids the measured CP violation |
| `UnitTransferWitness` | The unit-winding witness from inertia certificates: a strictly row-dominant `B = Qᴴ H Q` with `N` negative diagonal entries gives `det H ≠ 0` and `negCount H = N` (`witness_of_certificate`), so `theta_zero_of_certificates` is `SubstrateCharge.theta_zero_substrate` with its count hypotheses replaced by two certificates. External premise: `tools/unit_transfer_certificate.py` checks the certificates for the `L = 3` trivial and unit-flux Wilson kernels (`162`, `163`) in ball arithmetic. Correspondence: spin matrices and Hermiticity (`PMAction.TorusWilson`) and the constant flux (`PMAction.TorusFlux`) are proved; that the script assembles `wilsonH` from those links is a reviewed code statement (in the module docstring), and the site order does not matter (a permutation leaves the certificate's `B` unchanged). |
| `HermitianMass` | Hermitian link masses: θ̄ = θ, with CP violation still allowed in mixing. Superseded for θ̄ by `ThetaBarSelection`; kept for `cp_with_hermitian` and its two remaining users |
| `VacuumWeight` | The vacuum weight `Z` of the winding sectors: `θ = 0` is the least-cost CP-conserving vacuum |
| `ColourCount` | What fixes the colour ledger: an exploration |
| `SectorExchange` | Sector exchange makes the link mass Hermitian; one doublet's phase cancels in θ̄ |
| `ColourChannels` | Colour refreshes the coloured channels: `L₃ = 12η` |
| `ResourceLedger` | Shared versus per-channel resources: one rule for the weak and colour ledgers |
| `GaugeLedgers` | One rule, one table: all three gauge ledgers |
| `MinimalRefresh` | Compatibility names; generic schedule proofs now live in Paper II. |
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
| `LatticeOrbital` | The orbital `−1/3` from the substrate's lattice polarization: the subtracted lattice integrand (`PMAction.PolarizationShellIntegral`) on the shell `lo < |k| < hi`, divided by `|q|²`, is the continuum orbital term up to `(4K a² hi² + 8P(1)|q|/lo)·2π² ln(hi/lo)` (`lattice_coefficient`), and the `q²` coefficient along a unit direction tends to `−(1/3)(δ − uu)·2π² ln(hi/lo)` as `a, |q| → 0` jointly (`lattice_orbital_limit`). Scope: continuum shell, not the Brillouin-zone sum; the constants are crude and say nothing about the lattice correction at a given `a`. |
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
| `VevPremises` | The VEV's two structural premises, made sharp |
| `DepthEvents` | The gravitational attenuation from the event law: why `α`, and why `α^{43/2}` |
| `CarrierRepresentation` | The channel representation from Paper I's carriers |
| `Generations` | Three unordered distinct-class pair types under the vector-faithful packet contract |
| `GenerationVacuumChoice` | Native class-sector vacuum as an alternative readout contract; no selected masses or generations |
| `CarrierPhaseComparison` | Exact comparison on packet involutions, with controlled phases and supplied spatial cells |
| `FloorNeutrino` | Bare thermal tower and common-scale splitting obstruction |
| `BetaUniversality` | The rank rule for the beta coefficient fails its own universality test |
| `GravityAccounting` | Which channel count the gravitational coupling can persist with |
| scalar accounting (measured G_F/m_H selection) | moved to the e8p comparison layer (`E8PConstants.ScalarAccounting`) |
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
| `LinkEvolution` | Paper III compatibility names and the W/Z specialization. |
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
| `TableConsequences` | What the derived requirement table gives end to end |
| `SubstrateCharge` | The winding charge from the substrate's transfer count, continuous on invertible histories; `θ = 0` without Lüscher's construction; the unit-transfer history is certified outside Lean (`tools/unit_transfer_certificate.py`) |
| `WeakLocality` | Weak's events do not move: they reach the clock row only, miss the wires, and are restored with the reference |
| `WeakConfinement` | Weak confined to the clock from its reach; the weak fraction end to end |
| `ReadoutScales` | Where each readout is matched |
| `RunningLinks` | Paper III's running coefficients come from Paper II |
| `MatterRunning` | Paper II's dynamics applied to Paper III's derived content |
| hypercharge scope (measured W-mass selection) | moved to the e8p comparison layer (`E8PConstants.HyperScope`) |
| `PreparationSelection` | The uniform preparation as an instance of law selection; `packet_preparation_uniform` is placement-free (any injective placement of the packet channels into the 32 substrate channels), with the placement supplied by EP (`ChannelPlacement.packetChannel`) |
| `StableReadout` | Why the colour formula pairs `α(0)` with `α_s(M_Z)` |
| `RegulatoryLabels` | The 23 regulatory labels are the coordinates of a link hop |
| `GenerationParity` | Within one convention the equal-class crossing sits at (wall-`true` generation, wall-`false` generation) `= (h + 1, h)` (`crossing_entry`), never at a transposed position (`transpose_disjoint`), so the link is Hermitian only if zero (`hermitian_only_if_zero`): the wall-parity exchange symmetry is broken by the vacuum's convention. |
| `GenerationWeak` | Class index `0` is the vector class, the weak carriers' (`weak_carrier_is_vector`); a vector carrier makes exactly the change `1 ↔ 2` between the two light generations (`weak_edge_true`, `weak_edge_false`); every change at the heavy generation `0` needs a spinor carrier (`heavy_edges_spinor`), so it comes through the reference node. Only the relative orientation of convention and charged-current wall is physical (`relative_orientation`). |
| `GenerationCurrent` | Within one convention no single-wall shift changes the generation (`no_single_shift_changes`); a single-wall carrier plus an `E₈` glue move does (`shift_true_then_glue`, `shift_false_then_glue`, `glue_is_intermediate_label`): a directed 3-cycle per wall. The vector-class carrier edge joins the two non-`v` generations (`edge_carrier`). |
| `GenerationDiagonal` | Within one convention no single allowed move is a generation-diagonal mass (`diagonal_flip_changes_class`, `crossing_changes_generation`); an equal-class crossing plus a single-wall carrier is, in either order (`composite_cross_then_shift`, `composite_shift_then_cross`), and the carrier's class is the generation's own label (`composite_carrier_is_label`). Reading: one heavy generation (label `v`) and two light. |
| `GenerationOrientation` | `GenerationWalls`' generation `g` is the glue pair `(e (g + 1), e (g − 1))` with label `e g` (`type_label`), for every identification `e`; `side` picks one orientation per label (`orientation_split`); a whole-generation wall swap keeps the label and leaves the convention (`swap_keeps_label`, `swap_leaves_convention`); a single-component crossing changes the two walls by unequal amounts, not a move of `PMAction.GenerationSector` (`single_crossing_unequal`). |
| `VevLedger` | factorised VEV ledger `slotCount · α⁻¹ · (1+α/D_eff) · (1−Y/(σ−χ)) · m_e`, `vevLedger_eq_vev`, `noiseDenominator_eq_orthogonal`, `boundaryDenominator`; formal inputs of this ledger: channels as frame, wires carry no boundary area, one-repair anchor, noise on the `D−1` reference-orthogonal axes, and the `m_e` unit. Several are discharged later in the composition (`VevClosure`: `slotCount_closed`, `noiseAxes_closed`, `boundary_closed`, `oneRepair_closed`; `RootRepairRule.electron_one_event`); what stays open after composition is listed in `VevClosure`'s row. |
| `InterfaceResponseLaw` | `interfaceFactor = 1 + perMode·activeResponseModes`, `interfaceFactor_eq = 1+5·perMode`, `interfaceFactor_sigma`, `exact_repair_linear`; assembles the linear response from existing exact-repair/maximin facts. |
| `InterfaceGeometry` | uses `PMSubstrate.Derived.configDim` for the five modes, `activeResponseModes_eq_sigma`, `uniform_five_weights` from `PersistenceMaximin`, `geometric_weight_in_window`; no duplicate spatial/boundary definitions. |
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
| `ReferenceWalkParity` | Compatibility names: the general dynamics proofs now live in Paper II. |
| `CarrierReadoutOrbits` | Classify basis-preparation weights invariant under the actual weak flip |
| `WeightedReadoutResponse` | The event/response map for supplied nonnegative preparation or work weights. |
| `GaugeReadoutWeights` | Response indices for every type-invariant incoherent basis preparation. |
| `LinkPreparation` | Stationary diagonal preparation under inter-type transfer. The generator, |
| `ControllerLedger` | `ControllerCandidate`, `controllerCost`, `BaselineAdmissible`, `TargetAdmissible`, `AllEqualAdmissible`; `baseline_controller_least`, `target_controller_least`, `allEqual_controller_least`; `physicalController = baseline least-cost`, `physicalController_cost=15`, `physicalController_components`; `gaugeController = target least-cost`, `gaugeController_cost=21`, `gaugeController_mixing` | final physical controller implementation |
| `TypedRepairWork` | Price supplied type-dependent integer repairs using the actual comparison |
| `PrimitiveReadoutSymmetry` | A paired carrier-reflection action tests the six-type preparation freedom. |
| `CoherentComparisonRepair` | Compatibility names: the general dynamics proofs now live in Paper II. |
| `ControllerHamiltonian` | Compatibility names: the general dynamics proofs now live in Paper II. |
| `ReferenceMaintenance` | Compatibility names; generic reversible tasks now live in Paper II. |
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
| `CarrierRegisterModel` | Independent occupied banks for actual vacuum and packet labels |
| `CarrierRegisterVacuum` | Full native vacuum generator on those configuration banks |
| `CarrierRegisterChirality` | Full-state matching obstructions and zero-kernel agreement |

The node handoff uses these constants in
[PMKAutomaton.HandoffAdmittance](../PMKAutomaton/HandoffAdmittance.lean).
The [transport overview](../PMKAutomaton/OVERVIEW.md#node-registration-records-and-decay)
gives the reversible receiver model and the relation to conductance.

The generation-sector modules moved to [PMAction](../PMAction/OVERVIEW.md)
(`GenerationEncoding`, `GenerationHistory`, `GenerationWalls`); `GenerationVacuumChoice` stays
here. The constants reporter is `tools/e8p`, which reads this library through
[`Values`](Values.lean) alone.
