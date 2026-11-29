# PMAction — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

Checked results are in [OVERVIEW](OVERVIEW.md). The shared clock, record and
handoff tasks are in the [transport review](../PMKAutomaton/TODO.md).

**Extension** marks a stronger result beyond the present theorem scope. **Certificate** marks an
external calculation awaiting formal verification. Each current theorem states its hypotheses.

## Scope premises

- **Physical generator selection.** Derive an operational-action rate for each admitted native execution at fixed required workload per sector and tick calibration; the matrix envelope and classical zero-turn diagnostic do not select a physical generator (`GeneratorConstraints`, `GeneratorSelection.most_persistent_iff_zero`).

- **Native admission.** Instantiate the root-kernel envelope with physical invariant features, the clock/reference symmetry representation and a required occupied configuration (`GeneratorConstraints.Data`, `Admissible`; downstream `GeneratorConstraintBoundary`).

- **Wall and wire inputs.** Derive the detuning, carrier transfers and paid
  flag schedule that enter `DetunedWire.detunedWireOperator` and
  `TollAmplitude.weightedFlagCost` for a specific persistent configuration.

- **Spacetime and amplitude structure.** Derive the Lorentzian signature and complex amplitude from
  substrate persistence instead of entering them as modelling premises; the finite gauge measure has
  site-reflection positivity. Blocker: no selection principle fixes the signature or complex structure,
  and the MassGap branch covers only the distinction substrate, not a continuum relativistic gauge
  theory (see [MassGap/README.md](MassGap/README.md)).

## Amplitude spectrum links

- Construct a native carrier spin lift or root-link assignment that meets full clock-group covariance; the direct Clifford assignment fails the internal fixed-root stabilizer (`WalkCovariance.no_fixed_root_clifford`, downstream EP; `AlignedWalk.seed_stabilizer`).
- Derive a factorization whose full tick is Closure covariant, not only its ordered factors; a palindrome gives inverse-time symmetry but is not permutation invariant (`AlignedWalk.word_covariant`, `palindrome_not_permutation_invariant`).
- Identify the physical spatial slice, Fourier character and root-to-Clifford map; the conditional root symbol and rest formulas do not select this map (PMKAutomaton `AlignedRootWalk.hop_plane`; `AlignedRestPhase.rest_symbol_for_coin`).
- Identify the physical generator, vacuum-relative branch and tick duration; prove its selected eigenphase matches the centered half-gap (`AlignedRestPhase.relative_eigenphase`, `half_gap_error`; `RestPhaseBridge.exact_energy_conserved`).
- Derive the physical payload links and prove their charge selection rule; free identity-payload links commute, while a lone neutrino/electron entry does not (EP `WalkCharge.free_links`, `charged_entry_obstruction`).
- Connect the weak vertex and couplings to admitted multi-carrier amplitude states and prove joint charge conservation (`WeakVertex.vertex_eq`, `ChargedCurrent.vertex_coefficient`).
- Derive the sector dependence of p, delta and Y and select a positive reference sector (`RestPhaseBridge.arbitrarily_small_positive_gap`, `NativeFlavourWall.native_observed`).

## Extensions

- **Polarization continuum matching.** Compare the normalized primitive-period response tensor
  (`PrimitivePolarization`) with the continuum shell through its transverse large-volume and regulator
  limits. Sharpen the lattice remainder bound enough to compare it with
  `tools/lattice_polarization_check.py` at fixed spacing.
- **Further field limits.** Establish joint-limit and operator-domain control for the integrated gauge
  Hessian, mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.

## Certificates

- **Carrier spectrum and radius.** Certify the lowest positive level of the full 216-dimensional
  operator and the spin-up rms radius in Lean. The existing exact subspace and radius calculations are
  in `tools/carrier_mode_exact.py` and `tools/carrier_rms_certificate.py`.

## Occupied program accounting

`CommonResponse.bookedCapacity` adds capacity times registration weight over a supplied visit set. The physical resources, local valuations and visits still need to come from a complete recurring execution. The [EP occupancy-cost TODO](../PMElementaryParticles/TODO.md#identification) tracks that construction.

- **Single crossing at a fixed class.** Whether `GenerationOrientation.single_crossing_unequal`
  is a physical move.
