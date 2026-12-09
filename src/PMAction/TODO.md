# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Bridge (b): the bottom-up operator to the top-down record

A record's mass is FC's row (done). Its labels (charge, generation, address) come from the walk;
the internal labels (charge, species) are in place (KA `RecordLabels.record_labels`).
Shared with PMKAutomaton and PMElementaryParticles; the KA intertwiners are listed in the
[KA TODO](../PMKAutomaton/TODO.md#bridge-b-the-walks-labels-onto-a-record). PMAction owns no open
bridge item.

## Composites

Line additivity is KA `LineCount.independent_lines_add`. In place:
the muon and tau with their bindings and credits (FC `RowRecord`), `π⁺` and `K⁺` as full lines plus
one binding line and `π⁰` as two lines whose binding fits their slack (Hadrons `MesonLines`), one
cell as one minimal defect (`MesonLines.cell_is_minimal_defect`), the booking
(`ModeRecord.compositeBooking_eq`), the whole as the parent component of the joint update
(`Execution.HandoffUpdate`).

The nucleon's labels: colour read up to shift, charge and baryon number absolute
(Hadrons `NucleonInterface.nucleon_labels`), the proton's electric flux with no floor
(`proton_flux_no_floor`, from `FluxShells.persisting_source_no_floor`).

- **Remaining instances.** Atoms `System` (first case in place: Atoms `HydrogenInterface`; next cases in Atoms TODO). It owes its overhead, labels and transfer law from its
  own update. The nucleon's binding Protocol and capacity value are Hadrons items. For colour, the
  overhead's bound is `AreaLawInput`.

## The charged-fermion line (one line, the aligned-root one)

The decay needs one fermion line meeting Reisz's conditions (Decay TODO; `DecayPremises`). The
E8 line is PMKAutomaton `WilsonRoots.hamiltonian` at `FixedWalk.fixedRates` (all 24 aligned roots,
doublers gapped). PMAction's cubic sine model (`ConcreteFermion.hamiltonian`) is its cubic
restriction (`WilsonRoots.cubic_restriction`: silent roots off, forward and backward rates `1/4`,
reflected momentum). The naive Dirac operator on the D₄ roots without walls has 72 zero classes
per reciprocal cell (checked numerically, 2026-12-08), so the Wilson walls are needed; the zeros
do not match a 16-state generation.

In place (PMKAutomaton `RootFermion`): closed forms (`vector_fixed`, `scalar_fixed`), the wall block
as `Hd` at the root readings (`root_wall_block`), the exact Ward identity (`root_ward`), no
doublers on the whole zone (`fixed_no_doubler`): Reisz's conditions hold for the line; and the
fixed-mass energy reading (`detuneFor`, `lightGap_detuneFor`, `charged_energy_uniform`,
`etaBound_tendsto`).

1. `NativeExternal.wall_block` and `SpinorVertex` state the cubic restriction; the decay cites the
   root versions. Keep or retire them with step 2.
2. Retire the cubic sine model as a separate line: its ~30 consumers (`TickSplit`,
   `SignedSpectrum`, `ConcreteSpectrum`, `TypedModes`, `RestPhaseBridge`, ...) state results for
   `ConcreteFermion.hamiltonian`; re-point each to the root Hamiltonian at general rates, or keep it
   only as the named cubic restriction.

   Consumer audit of `ConcreteFermion.hamiltonian` (G = generic algebra of
   `lineHamiltonian v δ`; S = sine/kineticNorm/wilson/SpatialContinuum; T = cubic tick/split):

   | file | class | definitions/lemmas used | proposed action |
   |---|---|---|---|
   | `PMAction/ChiralLightBand` | G | `hamiltonian k 0`, `momentum alpha k`, `kinetic_relations`, `PZ`, `hop`, `back` | done (`_line`) |
   | `PMAction/ChiralityConvention` | G | `exchange_hamiltonian`, `background_kernel`, `momentum alpha` | done (`_line`) |
   | `PMAction/ClassAdmission` | G | `observedGenerator`, `blockDiagonal' hamiltonian` | done (`_line`) |
   | `PMAction/CompactSplitGap` | T | `VacuumIteration.generator`, `momentumUpdate`, `wilson` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/ConcreteSpectrum` | S | `square_blocks`, `square_charpoly`, `kineticNorm`, `momentum alpha` | move to root line with `|v|²` |
   | `PMAction/DomainWallSpectrum` | G | `H`, `hamiltonian_square`, `energy_branches`; sine wrappers `momentum`, `wilson`, `kineticNorm` | keep `H` generic; isolate sine wrappers |
   | `PMAction/EnergyCounts` | S | `light_energy_square`, `heavy_energy_square`, multiplicities, `kineticNorm` | move to root line with `|v|²` |
   | `PMAction/Execution/TickSplit` | T | `momentumUpdate`, `onsiteHamiltonian`, `modeUpdate`, `generator_identity` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/GlobalTickInterval` | T | `momentumUpdate`, `hamiltonian k (wilson k)`, `SplitGap` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/JointSpaceTime` | T | `curve`, `decomposition`, `wilson`, `VacuumSplit.update` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/MassCurrency` | G | `domain_wall_events`, `kernel_currency`, `line_events_le`, `hamiltonian 0 δ` | done (rest bridge) |
   | `PMAction/NormalizedSchur` | T | `generator`, `kinetic8`, `block_deriv_zero_tick`, `S_momentum_deriv` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/RealSpaceFourier` | T | `SplitUpdate.axisShift`, `cubicUpdate`, `update_acts`, `hat_update` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/RestPhaseBridge` | T | `exactStep`, `exact_generator_commutes`, `exact_energy_conserved`, `hamiltonian k (wilson k)` | blocked; generic conservation can be restated |
   | `PMAction/SignedSpectrum` | S | `pairing`, `signed_charpoly`, `signed_multiplicity`, `lightEnergy`, `heavyEnergy`, `kineticNorm` | move to root line with `|v|²` |
   | `PMAction/SoftRegion` | S | `SpatialContinuum.psq`, `photon_speed`, soft-share lemmas | keep: continuum/photon, no fermion-line dependency |
   | `PMAction/SpatialContinuum` | S | `branches`, `kineticNorm`, `wilson`, `momentum`, `light_continuum`, `light_tendsto` | move to root line; keep `psq` |
   | `PMAction/SplitClockBoundary` | T | `momentumUpdate`, `update_pi`, `no_hamiltonian_time`, `hamiltonian` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/SplitCovariance` | T | `P8`, `hamiltonian_conjugates`, `momentumUpdate_conjugates`, `directionSymbol` | blocked; spatial `v ↦ -v` part can be restated |
   | `PMAction/SplitGap` | T | `hamiltonian_isUnit`, `generator`, `safeRadius`, `momentumUpdate` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/SplitGenerator` | T | `momentumUpdate`, `momentumUpdate_deriv`, `onsiteCoin` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/VacuumErrorRate` | T | `splitPath`, `speedBound`, `generator_norm_bound`, `one_step_error` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/VacuumFixedSpace` | T | `eigenphase_bound`, `exact_fixed_iff`, `momentumUpdate`, `hamiltonian k (wilson k)` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/VacuumGenerator` | T | `onsite_decomposition`, `momentumUpdate_deriv`, `hamiltonian`, `wilson` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/VacuumIteration` | T | `generator`, `exactStep`, fixed-time convergence lemmas | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMAction/WallLatticeSpectrum` | S | `latticeMomentum`, `concrete_hamiltonian`, `lattice_branches`, `lightGapSq` | keep as named cubic restriction |
   | `PMAction/WilsonSplit` | T | `onsiteHamiltonian`, `directionSymbol`, `generator_identity`, `cubicUpdate` | tick closed above (`RootTick`); tower: restate in PMKAutomaton or delete |
   | `PMConstants/CarrierRegisterChirality` | G | `vacuum = hamiltonian 0 0 ⊗ 1`, `kernel_coordinates`, `matching_agrees_on_zero` | done (rest bridge) |
   | `PMConstants/GenerationVacuumChoice` | G | `hamiltonian k δ` linearity, `vector_readout_fails`, `unbroken_class_freedom` | done (`_line`) |
   | `PMElementaryParticles/ElectricChiralKick` | G | `hamiltonian 0 0`, `kernel_coordinates`, `clean_first_seed_at_rest` | done (rest bridge) |
   | `PMKAutomaton/Machine/NativeReferenceBackground` | G | `background_zero_mode`, `hamiltonian 0 0`, `kernel_coordinates` | done (rest bridge) |
   | `PMKAutomaton/OddReferenceSource` | G | `coordinate_stationary`, `wallCoordinate`, `hamiltonian 0 0` | done (rest bridge) |
   | `PMKAutomaton/RecordLabels` | S | `beta_spin`, `gamma_spin`, `Hw_spin`, `siteSpin`, `movingHamiltonian` uses fixed-axis `sin κ`; `rest_record_from_wilson`, `onsite_is_domain_link` | leave: fixed-axis sine, no generic `hamiltonian k δ` theorem |
   | `PMKAutomaton/SectorPillars` | G | `site`, `lock_is_kernel`, `hamiltonian 0 0`, `kernel_coordinates` | done (rest bridge) |
   | `PMKAutomaton/TypedModes` | T | `onSites`, `wilsonHamiltonian`, `wilsonWalk`, `coinLift` | keep root line and clock slice; not cubic |
3. The clock slice: the photon's Euclidean D₄ time axis and the fermion's tick.

### The clock slice (assessment, 2026-12-09)

What the existing modules establish about time:

| file | establishes about time |
|---|---|
| `PMAction/AlignedRestPhase` | Ordered root-word `tick` with rotation phases; rest compensation is exact at zero momentum. No physical time axis. |
| `PMAction/RootLinkSymbol` | Fourier symbols of periodic root links and their ordered rest product. No time axis. |
| `PMAction/AlignedWalk` | Generic normalized root hops and `tick` with a free real parameter `t`. No physical clock. |
| `PMAction/Execution/TickSplit` | Cubic `momentumUpdate` agrees with the record exponential to first order; `tick_second_order` gives a uniform `O(τ²)` bound. `τ` is the split parameter. |
| `PMAction/PathError` | Abstract first-order Taylor remainder from a bounded second derivative. No lattice time. |
| `PMAction/SplitUpdate` | Finite cubic `update` from an on-site unitary and three axis permutations. No time axis. |
| `PMAction/JointSpaceTime` | Joint spatial `a → 0` and elapsed-time `T` refinement of the cubic vacuum sector. `a` and `T` are independent. |
| `PMAction/D4Dispersion` | Photon energy is the D₄ symbol's pole with coordinate `0` continued `k₀ → i E`. No Hamiltonian tick. |
| `PMAction/D4MomentumMeasure` | Reciprocal 4D D₄ momentum step and cell volume. No choice of a 3+1 time axis. |
| `PMAction/FinitePolarization` | Finite 4D Euclidean D₄ grid propagator, wrapping and longitudinal cancellation. No tick. |
| `PMKAutomaton/AlignedRootWalk` | 24 spacetime roots ordered by `clockReading` as `+1`, `-1`, `0`. A root word carries an angle, not physical time. |
| `PMKAutomaton/ClockAlignment` | Aligned spacetime `D₄` and clock-plane cosets; forward/back/silent are relative to `clockReading`. No equality with D₄ coordinate `0`. |
| `PMKAutomaton/ClockTickWeights` | Clock-fixing reflections make the six forward and six backward roots one orbit each. Equal weights are conditional. |
| `PMKAutomaton/WilsonRoots` | Root Hamiltonian `H(vector, scalar − m0)` and its branches. It is explicitly not a logarithm of a finite ordered tick. |
| `PMKAutomaton/FixedWalk` | Fixed rates and Wilson point. No tick or time axis. |
| `PMSubstrate/DerivedParameters` | `one_time` derives exactly one time coordinate from Postulate G. It does not identify a D₄ axis. |
| `PMSubstrate/ClockScale` | `recordTick = 1/43` electron units, forced by the mass reading. No relation to spacing `a`. |

Findings:

- (a) Closed by `ClockAxis.clock_is_coordinate_zero` and `ClockAxis.roots_match`: `clockReading r = chart r 0 / 2`, and `chart r i / 2` maps the 24 walk roots bijectively to `D4Gauge.roots`; forward, backward and silent roots go to `vec 0 = 1`, `-1`, `0`. The photon's coordinate `0` is the walk's clock axis.
- (b) The chart scale is exactly `1`: one forward root is one lattice step along D₄ coordinate `0`, so the walk tick is `τ = a` in the 3+1 split. The physical record tick remains `ClockScale.recordTick = 1/43`; no theorem ties that duration to `a`, so that calibration stays **open**.
- (c) Closed by `RootTick.root_tick_exp`: the aligned-root tick (roots at half angle `-a_r τ/2`, on-site `exp(-iτ onsite)`, roots reversed) is `exp(-iτ WilsonRoots.hamiltonian a m0 k)` up to `C τ²` for `0 ≤ τ ≤ 1`, with `C` independent of `k`. The cubic split has the same result (`TickSplit.tick_second_order`).
- (d) No theorem writes the photon propagator as a 3+1 Hamiltonian with the same tick, and none writes the fermion line as a 4D Euclidean propagator. `D4Dispersion` gives only the pole/energy; `FinitePolarization` is 4D Euclidean. Both identifications are **open**.

Remaining closing statement:

```lean
-- New Euclidean-propagator statement.
theorem root_tick_propagator_reisz (a m0 : ℝ) (k : Fin 3 → ℝ) :
    ‖RootTick.euclideanPropagator a m0 k - continuumPropagator a m0 k‖ ≤ C * a ^ 2
-- new: sums the root tick and compares with the Reisz-form 4D propagator.
```

The T-class rows are no longer blocked on the tick, but they cannot import `RootTick`: it is in
PMKAutomaton, above PMAction. Each T result must be restated on the root line in PMKAutomaton or
deleted. First step: list which T results reach files outside the cubic split cluster.

### Cubic split cluster audit (2026-12-09)

Added to the cluster because they directly build on the seed split declarations:
`PropagationBounds` (`cubicUpdate` from `SplitUpdate.update`), `VacuumUniform` (`momentumUpdate`,
`update`), `VacuumSchur` (`VacuumSplit.momentumUpdate`), `VacuumPrincipal`
(`VacuumSplit.momentumUpdate`). Other importers are consumers, not cluster members.

### Table A: declarations with outside uses

| declaration | cluster file | outside users (file) | class | what it really needs | root-line counterpart |
|---|---|---|---|---|---|
| `beta8` | `VacuumSplit` | `PMAction/WallRest`, `AlignedRestPhase`, `NormalizedIncrement`; `PMKAutomaton/LinkCrossing`, `RestReversal`, `WilsonRoots`, `RecordLabels`, `TypedModes`; `PMElementaryParticles/TrialityWalk` | L | one-wall `beta` block | `ConcreteFermion.beta`; `WilsonRoots.link_rest` |
| `wall` | `VacuumSplit` | `PMAction/AlignedRestPhase`, `NormalizedIncrement` | L | on-site wall matrix | `ConcreteFermion.beta`; `RootFermion.root_rest` |
| `rotation` | `VacuumSplit` | `PMAction/NormalizedIncrement`, `AlignedRestPhase` | L | `LocalUnitary.rotation` | `LocalUnitary.rotation` |
| `wallCoin` | `VacuumSplit` | `PMAction/AlignedRestPhase`, `NormalizedIncrement` | K | on-site exponential of the wall | `RootTick.root_tick_exp` (on-site case) |
| `momentumUpdate` | `VacuumSplit` | `PMAction/NormalizedIncrement`, `VacuumRay`, `VacuumDifferential`, `VacuumLocalGap`; `PMCosmology/Modes` | K | cubic ordered tick | `RootTick.root_tick_exp` |
| `update` | `VacuumSplit` | `PMCosmology/Modes` | K | finite cubic split word | `RootTick.root_tick_exp` (full tick only) |
| `exp_unitary` | `VacuumSplit` | `PMAction/StateIdentification` | L | exponential of Hermitian matrix | none (generic) |
| `generator` | `VacuumIteration` | `PMAction/Execution/MovingRecord`; `PMKAutomaton/ClockedRootTrials`, `Machine/RegisterHamiltonian` | K | cubic Hamiltonian generator | `WilsonRoots.hamiltonian`; `RootFermion.root_is_line` |
| `split_value` | `VacuumErrorRate` | `PMAction/NormalizedIncrement` | K | split path value | `RootTick.root_tick_exp` |
| `reverse_eq` | `VacuumErrorRate` | `PMAction/NormalizedIncrement`, `GaugeTransport`, `LinkConsistency`; `PMKAutomaton/Machine/ReferenceSampling` | L | rotation adjoint | `LocalUnitary.rotation` adjoint |
| `alpha8` | `VacuumTangent` | `PMAction/NormalizedIncrement` | L | `alpha` block | `ConcreteFermion.alpha` |
| `direction_eq` | `VacuumTangent` | `PMAction/NormalizedIncrement`, `VacuumDifferential` | L | tangent direction | `WilsonRoots.vector_root` |
| `weights` | `VacuumTangent` | `PMKAutomaton/NoGo`, `LocalController`; `PMFlavor/LabelStationarity` | L | cubic axis weights | `WilsonRoots.velocity`; `WilsonRoots.axis_light_formula` |
| `principal` | `VacuumTangent` | `PMKAutomaton/RootClockCalibration`, `ClockedRootTrials`; `PMFermionConstants/Coefficients`, `CoefficientPremises` | L | cubic tangent symbol | `WilsonRoots.hamiltonian` derivative; no single named theorem |
| `defect` | `VacuumSchur` | `PMAction/VacuumRay`, `VacuumLocalGap`, `VacuumDifferential`; `PMFermionConstants/CoefficientPremises` | K | split update minus identity | none |
| `blockA`, `blockB`, `blockC`, `blockD`, `schur`, `blockD_isUnit`, `defect_isUnit_iff_schur`, `schur_zero`, `schur_deriv`, `continuous_blockD`, `gapped_neighborhood` | `VacuumSchur` | `PMAction/VacuumRay`, `VacuumLocalGap`, `VacuumDifferential` | K | Schur complement of the split defect | none |
| `energySq`, `minSpeedSq`, `minSpeedSq_pos` | `VacuumPrincipal` | `PMAction/VacuumLocalGap` | L | principal symbol algebra | `WilsonRoots.axis_light_formula` (partial) |
| `Near`, `Reach` | `SplitUpdate` | `PMAction/ResponseLaw`, `DiscreteCausal`, `SelectiveCarrierRouting` | L | finite three-direction stencil | none (root walk has its own word support) |
| `coefficient` | `SplitUpdate` | `PMKAutomaton/WilsonRoots`; `PMElementaryParticles/HeavyCrossingCost`, `ElectricCompanionSetupFlagCosts`; `PMAtoms/AlphaHindrance` | L | one-direction coefficient matrix | `WilsonRoots.coefficient`, `WilsonRoots.link` |
| `onsite` | `SplitUpdate` | `PMKAutomaton/RootTick`, `WilsonRoots` | L | on-site block | `WilsonRoots.onsite` |
| `Supported` | `SplitUpdate` | `PMKAutomaton/AlignedRootWalk` | L | support predicate | none |
| `update_unitary` | `SplitUpdate` | `PMAction/Execution/RestProtocol`, `AlignedWalk` | L | unitarity of finite split updates | none (generic) |
| `phase`, `chi`, `hat`, `kvec`, `cvec`, `hat_update` | `RealSpaceFourier` | `PMCosmology/Modes` (verified for `kvec`, `cvec`, `hat_update`; `phase`/`chi`/`hat` also in Fourier users) | F | torus Fourier characters and block update | none (no real-space root tick) |
| `update` | `WilsonSplit` | `PMAction/AlignedWalk`; `PMAction/Execution/RestProtocol`; `PMKAutomaton` split consumers | K | whole finite cubic word | `RootTick.root_tick_exp` |

### Table B: dead declarations

| cluster file | lines | D declarations | file fully dead? |
|---|---|---|---|
| `WilsonSplit` | 9,12,16,39,43,47,54,61 | `onsiteHamiltonian`, `onsiteCoin`, `onsiteCoin_unitary`, `update_unitary`, `update_population`, `update_local`, `directionSymbol`, `generator_identity` | no |
| `SplitGenerator` | 14,23,30,34,40,43 | `rotation_deriv`, `onsiteCoin_eq`, `onsiteCoin_deriv`, `momentumUpdate`, `momentumUpdate_zero`, `momentumUpdate_deriv` | yes |
| `SplitSymbol` | 8 | `directionSymbol_phase` | yes |
| `VacuumSplit` | 9,12,14,17,19,24,26,46,49,52,56,61,74,93,103,116,123,127,131 | `beta8`, `vacuumProjector`, `beta8_hermitian`, `beta8_square`, `direction_zero`, `rotation_unitary`, `wallCoin`, `wallCoin_unitary`, `onsiteCoin`, `onsiteCoin_unitary`, `momentumUpdate`, `origin_update`, `wall_projector`, `projector_fixes_kernel`, `wallCoin_projector`, `vacuum_preserved`, `update_unitary`, `update_population`, `update_local` | no |
| `VacuumGenerator` | 12,22,23,24,27,40,45,49,60,63 | `onsite_decomposition`, `wallCoin_zero`, `onsiteCoin_zero`, `rotation_deriv`, `backward_deriv`, `wallCoin_eq`, `wallCoin_deriv`, `onsiteCoin_deriv`, `momentumUpdate_zero`, `momentumUpdate_deriv` | no |
| `VacuumIteration` | 14,20,42,51,52,54,61,65,72,85,97,107,119,125 | `direction_hermitian`, `direction_square`, `momentum_unitary`, `exactStep`, `exact_zero`, `exact_unitary`, `exact_slope`, `split_slope`, `local_slope_defect`, `exact_power`, `accumulated_error_bound`, `fixed_time_norm_convergence`, `fixed_time_convergence`, `state_convergence` | no |
| `VacuumErrorRate` | 11,17,31,36,39,47,52,57,61,67,85,87,91,108,119,123,146 | `exp_deriv`, `rotation_deriv`, `rotationPath`, `reversePath`, `exponentialPath`, `norm_involution`, `rotation_speed`, `reverse_speed`, `reverse_eq`, `splitPath`, `speedBound`, `speedBound_nonneg`, `split_speed`, `split_velocity_zero`, `generator_norm_bound`, `one_step_error`, `fixed_time_error` | no |
| `VacuumFixedSpace` | 9,27,36,44,56 | `eigenphase_bound`, `exact_fixed_iff`, `exact_fixed_only_at_origin`, `origin_split_fixed_iff`, `origin_fixed_coordinates` | yes |
| `VacuumTangent` | 14,15,17,18,24,28,33,39,44,56,62,74,77,95,100,108,116,122,128,176,185,190,192 | `compress`, `compress_add`, `compress_smul`, `compress_alpha8`, `compress_alpha_beta`, `compress_alpha_rotation`, `beta_alpha`, `projector_hermitian`, `projector_wallCoin`, `compress_projector`, `compress_wallCoin`, `insertion`, `factor_deriv`, `rawTangent`, `momentum_deriv`, `onsite_eq`, `inserted_rotation`, `normalTangent`, `tangent_normal`, `compressed_tangent`, `compressLinear`, `compressCLM`, `compressed_deriv` | no |
| `ProjectedEvolution` | 10,12,18,22,26 | `evolution`, `unitary`, `deriv`, `generator_commutes`, `error` | yes |
| `SplitGap` | 11,24,29,34,46,72,81,84,88,95 | `hamiltonian_isUnit`, `generator_isUnit`, `linear_remainder`, `scaled_remainder`, `scaled_defect_isUnit`, `fixed_vector_eq_zero`, `safeRadius`, `safeRadius_pos`, `safeRadius_test`, `nonzero_momentum_fixed_eq_zero` | yes |
| `CompactSplitGap` | 11,20,31,44 | `continuous_generator`, `safeRadius_continuousAt`, `compact_radius`, `compact_fixed_exclusion` | yes |
| `JointVacuumGap` | 10,12,15,27,29,36,46,53 | `jointDerivative`, `momentumDerivative`, `momentumDerivative_formula`, `energySq`, `momentumDerivative_square`, `schur_uniform_isUnit`, `D_neighborhood`, `joint_local_defect_isUnit` | yes |
| `NormalizedSchur` | 10,12,13,14,15,24,29,48,56,64,74,84,89,93,95,101,104,109,115,118,126,135,147,152 | `A`, `B`, `C`, `D`, `analytic_block`, `block_of_ne`, `axis_zero_of_punctured`, `A_axis_zero`, `B_axis_zero`, `C_axis_zero`, `D_origin`, `D_origin_isUnit`, `analytic_D_inverse`, `S`, `analytic_S`, `S_axis_zero`, `block_decomposition`, `increment_isUnit_iff`, `kinetic8`, `direction_deriv`, `generator_deriv`, `block_deriv_zero_tick`, `compress_kinetic`, `S_momentum_deriv` | no (`kinetic` outside) |
| `GlobalTickInterval` | 10,12,17,23,57 | `InCell`, `norm_le_pi`, `cell_of_norm_le_pi`, `global_fixed_only_at_origin`, `global_fixed_iff` | yes |
| `RealSpaceFourier` | 16,19,38,42,45,51,54,61,68,71,80,84,88,90,94,98,105,123,131,140,184,191,204,209,238,244,252,256,274,293,335,358,372,383,386,389,409,412,442 | `kOf`, `phase_shift`, `phase_succ`, `Lat`, `chi`, `exp_kOf`, `chi_shift`, `chi_unshift`, `pw`, `kron_pw`, `ActsAs`, `actsAs_mul`, `actsAs_one`, `actsAs_add`, `actsAs_smul`, `onsite_acts`, `neighbor_acts`, `direction_acts`, `update_acts`, `root_sum`, `phase_mul_star`, `chi_orth`, `cen`, `cen_dvd_iff`, `cen_bound`, `cen_zero_iff`, `hat`, `hat_pw`, `dual_phase`, `chi_dual`, `inversion`, `kvec_cell`, `kvec_zero_iff`, `chi_zero`, `hat_smul`, `hat_sum`, `chi_ne_zero`, `eigen_iff`, `real_fixed_iff` | no (`phase`, `kvec`, `cvec`, `hat_update` outside) |
| `RestPhaseBridge` | 11,14,18,34,44,49,52,55,62,72,77,83,92,111,118,134,146,157,164,167,178 | all 21 declarations | yes |
| `SplitCovariance` | 11,14,18,24,31,36,42,50,55,60,64,68,81,87,91,96,103,111,124,131,135,146,153,162,170 | all 25 declarations | yes |
| `SplitClockBoundary` | 9,10,14,22,41,47,57 | all 7 declarations | yes |
| `JointSpaceTime` | 11,14,20,23,25,36,40,71,77,80,92,101,110,128,153,159,173,176,180 | all 19 declarations | yes |
| `Admission` | 11,16,21 | `Admitted`, `direction_admitted`, `coin_admitted` | yes |
| `SplitUpdate` | 13,23,28,30,45,55,59,69,83,95,101,112,123,136,144 | `coefficient_relations`, `neighbor`, `neighbor_hermitian`, `neighbor_square`, `direction_unitary`, `Compose`, `supported_mul`, `direction_supported`, `onsite_unitary`, `onsite_supported`, `update_unitary`, `update_supported`, `update_local`, `update_inner`, `update_population` | no |
| `Execution/TickSplit` | 18,32,40,47,49,60,77,96,158,215,217,221,232,244,253,509,512,515,518,522,526,532,538,546,559,569,607,617,639,668,689,694 | all 32 declarations | yes |
| `PropagationBounds` | 15,29,40,51,55,58,61,64 | `near_iff_choice`, `reach_iff_endpoint`, `reachable_card_le`, `axisShift`, `axisShift_own`, `axisShift_other`, `cubicUpdate`, `cubicUpdate_unitary` | no (`choice`, `endpoint` outside) |
| `VacuumUniform` | 9,11,17,21,29,35,39,45 | all 8 declarations | yes |
| `VacuumSchur` | 16,18,20,28,36,43,48,54,60,65,70,74,78,84,127,154 | `complementState`, `basisIndex`, `basisEquiv`, `block_decomposition`, `projector_row`, `projector_col`, `projector_vac_row`, `projector_vac_col`, `origin_vac_row`, `origin_vac_col`, `blockA_zero`, `blockB_zero`, `blockC_zero`, `complement_action`, `continuous_update`, `block_deriv` | no |
| `VacuumPrincipal` | 10,15,37,61,72,81,91,96,99,106,113 | `principal_square`, `weights_ne_zero`, `energySq_pos`, `energySq_lower`, `principal_isUnit`, `principal_kernel_iff`, `boundary_principal_zero`, `boundary_in_old_range`, `boundary_compressed_deriv`, `sin_cos_deriv_zero`, `normalized_weight_limit` | no |

### Table C: stale imports

| file | imports | uses nothing |
|---|---|---|
| `PMAction/AlignedWalk` | `SplitSymbol`; `RestPhaseBridge` | yes |
| `PMElementaryParticles/TrialityWalk` | `VacuumSplit` | no (`VacuumSplit.beta8` used) |
| `PMKAutomaton/TypedModes` | `VacuumSplit` | no (`VacuumSplit.beta8` used) |
| `PMKAutomaton/WilsonRoots` | `VacuumSplit` | no (`VacuumSplit.beta8` used) |
| `PMAction/LocalIsometricDynamics` | `VacuumSplit`; `PropagationBounds` | yes |
| `PMAction/StateIdentification` | `RealSpaceFourier` | yes |
| `PMAction/GeneratorSelection` | `RestPhaseBridge` | no (`centeredRate`) |
| `PMKAutomaton/SectorPillarsCPG` | `SplitUpdate` | yes |
| `PMKAutomaton/AlignedAmplitude` | `SplitUpdate` | yes |
| `PMAction/GeneratorConstraints` | `SplitUpdate` | no (`Supported`) |
| `PMAction/ConfinedWalk` | `SplitUpdate` | no (`coefficient`) |
| `PMAction/Execution/RestProtocol` | `SplitUpdate` | no (`update`, `update_unitary`) |
| `PMKAutomaton/Machine/NativeLocalityBoundary` | `SplitUpdate` | no (`Near`) |
| `PMKAutomaton/RootTick` | `Execution/TickSplit` | no (`tick_second_order`, `S`/bounds consulted) |
| `PMAction/DiscreteCausal` | `PropagationBounds` | no (`Reach`) |

### Summary

- Delete outright (no outside use and no surviving cluster consumer): `SplitSymbol`, `ProjectedEvolution`, `SplitGap`, `CompactSplitGap`, `JointVacuumGap`, `GlobalTickInterval`, `RestPhaseBridge`, `SplitCovariance`, `SplitClockBoundary`, `JointSpaceTime`, `Admission`, `Execution/TickSplit`, `VacuumUniform`.
- Move down first: generic `beta8`/`wall`/`rotation`/`exp_unitary`, `SplitUpdate.coefficient`/`onsite`/`Supported`/`Near`/`Reach`/`update_unitary`, `VacuumTangent.alpha8`/`direction_eq`/`weights`/`principal`, and `RealSpaceFourier.kvec`/`cvec`/`hat_update`.
- Restate on the root line in `PMKAutomaton`: `momentumUpdate`/`update`/`wallCoin`, `VacuumIteration.generator`, `VacuumErrorRate.split_value`, `VacuumSchur.defect`/Schur blocks, and the `update`/`update_unitary` consumers; counterparts are `RootTick.root_tick_exp`, `WilsonRoots.hamiltonian`, and `RootFermion.root_is_line`.

## Minor

- **Polarization continuum matching.** Compare the normalized primitive-period response tensor
  (`PrimitivePolarization`) with the continuum shell through its transverse large-volume and regulator
  limits. Sharpen the lattice remainder bound enough to compare it with
  `tools/lattice_polarization_check.py` at fixed spacing.
- **Further field limits.** Joint-limit and operator-domain control for the integrated gauge Hessian,
  mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.
- **Carrier spectrum and radius certificate.** Certify the lowest positive level of the full
  216-dimensional operator and the spin-up rms radius in Lean (`tools/carrier_mode_exact.py`,
  `tools/carrier_rms_certificate.py`).
