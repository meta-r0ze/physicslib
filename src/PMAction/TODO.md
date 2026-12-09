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
   | `PMAction/ChiralLightBand` | G | `hamiltonian k 0`, `momentum alpha k`, `kinetic_relations`, `PZ`, `hop`, `back` | restate for `lineHamiltonian v δ` |
   | `PMAction/ChiralityConvention` | G | `exchange_hamiltonian`, `background_kernel`, `momentum alpha` | restate exchange symmetry for `v ↦ -v` |
   | `PMAction/ClassAdmission` | G | `observedGenerator`, `blockDiagonal' hamiltonian` | restate for `lineHamiltonian v δ` |
   | `PMAction/CompactSplitGap` | T | `VacuumIteration.generator`, `momentumUpdate`, `wilson` | blocked on clock slice |
   | `PMAction/ConcreteSpectrum` | S | `square_blocks`, `square_charpoly`, `kineticNorm`, `momentum alpha` | move to root line with `|v|²` |
   | `PMAction/DomainWallSpectrum` | G | `H`, `hamiltonian_square`, `energy_branches`; sine wrappers `momentum`, `wilson`, `kineticNorm` | keep `H` generic; isolate sine wrappers |
   | `PMAction/EnergyCounts` | S | `light_energy_square`, `heavy_energy_square`, multiplicities, `kineticNorm` | move to root line with `|v|²` |
   | `PMAction/Execution/TickSplit` | T | `momentumUpdate`, `onsiteHamiltonian`, `modeUpdate`, `generator_identity` | blocked on clock slice |
   | `PMAction/GlobalTickInterval` | T | `momentumUpdate`, `hamiltonian k (wilson k)`, `SplitGap` | blocked on clock slice |
   | `PMAction/JointSpaceTime` | T | `curve`, `decomposition`, `wilson`, `VacuumSplit.update` | blocked on clock slice |
   | `PMAction/MassCurrency` | G | `domain_wall_events`, `kernel_currency`, `line_events_le`, `hamiltonian 0 δ` | restate line at `v = 0` |
   | `PMAction/NormalizedSchur` | T | `generator`, `kinetic8`, `block_deriv_zero_tick`, `S_momentum_deriv` | blocked on clock slice |
   | `PMAction/RealSpaceFourier` | T | `SplitUpdate.axisShift`, `cubicUpdate`, `update_acts`, `hat_update` | blocked on clock slice |
   | `PMAction/RestPhaseBridge` | T | `exactStep`, `exact_generator_commutes`, `exact_energy_conserved`, `hamiltonian k (wilson k)` | blocked; generic conservation can be restated |
   | `PMAction/SignedSpectrum` | S | `pairing`, `signed_charpoly`, `signed_multiplicity`, `lightEnergy`, `heavyEnergy`, `kineticNorm` | move to root line with `|v|²` |
   | `PMAction/SoftRegion` | S | `SpatialContinuum.psq`, `photon_speed`, soft-share lemmas | keep: continuum/photon, no fermion-line dependency |
   | `PMAction/SpatialContinuum` | S | `branches`, `kineticNorm`, `wilson`, `momentum`, `light_continuum`, `light_tendsto` | move to root line; keep `psq` |
   | `PMAction/SplitClockBoundary` | T | `momentumUpdate`, `update_pi`, `no_hamiltonian_time`, `hamiltonian` | blocked on clock slice |
   | `PMAction/SplitCovariance` | T | `P8`, `hamiltonian_conjugates`, `momentumUpdate_conjugates`, `directionSymbol` | blocked; spatial `v ↦ -v` part can be restated |
   | `PMAction/SplitGap` | T | `hamiltonian_isUnit`, `generator`, `safeRadius`, `momentumUpdate` | blocked on clock slice |
   | `PMAction/SplitGenerator` | T | `momentumUpdate`, `momentumUpdate_deriv`, `onsiteCoin` | blocked on clock slice |
   | `PMAction/VacuumErrorRate` | T | `splitPath`, `speedBound`, `generator_norm_bound`, `one_step_error` | blocked on clock slice |
   | `PMAction/VacuumFixedSpace` | T | `eigenphase_bound`, `exact_fixed_iff`, `momentumUpdate`, `hamiltonian k (wilson k)` | blocked on clock slice |
   | `PMAction/VacuumGenerator` | T | `onsite_decomposition`, `momentumUpdate_deriv`, `hamiltonian`, `wilson` | blocked on clock slice |
   | `PMAction/VacuumIteration` | T | `generator`, `exactStep`, fixed-time convergence lemmas | blocked on clock slice |
   | `PMAction/WallLatticeSpectrum` | S | `latticeMomentum`, `concrete_hamiltonian`, `lattice_branches`, `lightGapSq` | keep as named cubic restriction |
   | `PMAction/WilsonSplit` | T | `onsiteHamiltonian`, `directionSymbol`, `generator_identity`, `cubicUpdate` | blocked on clock slice |
   | `PMConstants/CarrierRegisterChirality` | G | `vacuum = hamiltonian 0 0 ⊗ 1`, `kernel_coordinates`, `matching_agrees_on_zero` | restate line at `v = 0`, `δ = 0` |
   | `PMConstants/GenerationVacuumChoice` | G | `hamiltonian k δ` linearity, `vector_readout_fails`, `unbroken_class_freedom` | restate for `lineHamiltonian v δ` |
   | `PMElementaryParticles/ElectricChiralKick` | G | `hamiltonian 0 0`, `kernel_coordinates`, `clean_first_seed_at_rest` | restate line at `v = 0` |
   | `PMKAutomaton/Machine/NativeReferenceBackground` | G | `background_zero_mode`, `hamiltonian 0 0`, `kernel_coordinates` | restate line at `v = 0` |
   | `PMKAutomaton/OddReferenceSource` | G | `coordinate_stationary`, `wallCoordinate`, `hamiltonian 0 0` | restate line at `v = 0` |
   | `PMKAutomaton/RecordLabels` | G | `beta_spin`, `gamma_spin`, `Hw_spin`, `siteSpin`, `rest_record_from_wilson`, `onsite_is_domain_link` | restate for `lineHamiltonian`; keep Wilson-root labels |
   | `PMKAutomaton/SectorPillars` | G | `site`, `lock_is_kernel`, `hamiltonian 0 0`, `kernel_coordinates` | restate line at `v = 0` |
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

- (a) The photon's time axis is coordinate `0` by construction in `D4Dispersion.contSymbol` / `poleCosh`. The walk's clock direction is `ClockRing.clockReading` from `ClockPlane.cu`, used by `AlignedRootWalk.order` and `ClockAlignment.clockAxisRoots`. Whether these are the same axis is **open**; no theorem identifies them.
- (b) The fermion tick is the independent split parameter `τ` in `SplitGenerator.momentumUpdate`; the physical record tick is `ClockScale.recordTick` by `mass_reading_iff`. The D₄ spacing enters separately as `k = a p` in `SpatialContinuum` and as `a E` in `D4Dispersion`. No theorem states `τ = a`; **open**.
- (c) For the cubic split, yes: `WilsonSplit.momentumUpdate_deriv`, `TickSplit.tick_second_order` (uniform explicit `C(τ) τ²`), and `VacuumIteration.fixed_time_convergence` for fixed-time powers. For the aligned-root walk or `WilsonRoots.hamiltonian`, no such finite-tick theorem exists; **open**.
- (d) No theorem writes the photon propagator as a 3+1 Hamiltonian with the same tick, and none writes the fermion line as a 4D Euclidean propagator. `D4Dispersion` gives only the pole/energy; `FinitePolarization` is 4D Euclidean. Both identifications are **open**.

Smallest candidate closing statements, cheapest first:

```lean
-- New interface definitions first: `D4Dispersion.timeAxis`, `ClockAlignment.clockAxis`.
theorem d4_timeAxis_eq_clockAxis :
    D4Dispersion.timeAxis = ClockAlignment.clockAxis
-- new: puts the photon's D4 coordinate and the root walk's clock on one axis.

-- Cubic analogue already follows from `TickSplit.tick_second_order`.
theorem cubic_tick_exp (k : Fin 3 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖WilsonSplit.momentumUpdate k τ - exp ((-Complex.I * τ) • hamiltonian k (DomainWallSpectrum.wilson k))‖
      ≤ (prodRem τ + facRem τ) * τ ^ 2
-- follows from existing results: rewrite the record update as an exponential.

-- New finite-tick statement for the aligned-root line.
theorem root_tick_exp (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖RootTick.tick a m0 k τ - exp ((-Complex.I * τ) • WilsonRoots.hamiltonian a m0 k)‖
      ≤ C * τ ^ 2
-- new: supplies `RootTick` from the ordered root word; identifies the root walk's time.

-- New Euclidean-propagator statement.
theorem root_tick_propagator_reisz (a m0 : ℝ) (k : Fin 3 → ℝ) :
    ‖RootTick.euclideanPropagator a m0 k - continuumPropagator a m0 k‖ ≤ C * a ^ 2
-- new: sums the root tick and compares with the Reisz-form 4D propagator.
```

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
