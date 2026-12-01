# PMAction — open work

- Derive what fixes t per type in the admitted light operator. The spectrum and its hierarchy laws do not select the carrier ratio.
- Determine whether up-type needs its own flip or orientation. `SectorLinks.links_iff_yukawa` permits the conjugate up-type link; its effect on the typed event law is open.
- Derive the first generation's next-order mass beyond the exactly singular first-order Economy operator.

- carriers kappa per (class, wall, type) from the reference background. Derive physical admission of the separate TypedModes factor, the common-incidence light-operator identification, carrier/crossing rates and the per-type pricing/flip law. Derive the actual internal-register read execution, same-spectrum replacement family and non-read bills (`FlipReadPricing.type_spectrum_selection` is conditional); determine whether these select a species-blind primitive attempt law: KA `SharedFlip.not_type_blind` permits unequal admissible rates while preserving charge and reference-wall stationarity. Shared flip compatibility requires equal cycle products; tensor placement and the conditional Economy theorem do not supply that premise.

- retire the internal-axis Dirac placement in favour of TypedModes. Migrate the complete grep inventory in [KA OVERVIEW](../PMKAutomaton/OVERVIEW.md#internal-axis-dirac-retirement-inventory), including the retained conflict record. Keep the old modules until their consumers and readout contracts have been replaced.



Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

Checked results are in [OVERVIEW](OVERVIEW.md). The shared clock, record and
handoff tasks are in the [transport review](../PMKAutomaton/TODO.md).

**Extension** marks a stronger result beyond the present theorem scope. **Certificate** marks an
external calculation awaiting formal verification. Each current theorem states its hypotheses.

## Scope premises

- **The disturbance a sector must answer (cKf necessary response).** Derive the threat, deadline, primitive response work and operational-action bill for each admitted sector. `PersistenceMechanics.OperationalClock.minimum_response` derives max(λ,1/d) in its explicit constant-fluid, next-tick model; no disturbance permits zero update rate. Downstream KA `SectorBudget` proves the conditional two-stream clock law and shows that a turn-only bill misses moving phase. The phase-to-cKf billing equality, maintained reflectors, occupied state and tick calibration remain open. The supplied classical account still has its zero-profile optimum (`GeneratorSelection.most_persistent_iff_zero`).

- **Native admission.** Instantiate the root-kernel envelope with physical invariant features, the clock/reference symmetry representation and a required occupied configuration (`GeneratorConstraints.Data`, `Admissible`; downstream `GeneratorConstraintBoundary`).

- **Wall and wire inputs.** Derive the detuning, carrier transfers and paid
  flag schedule that enter `DetunedWire.detunedWireOperator` and
  `TollAmplitude.weightedFlagCost` for a specific persistent configuration. Establish the physical generator/mode identification with `WallExchange.H2`: `WallRest.directed_generator` proves the conditional scaled Hamiltonian identity, but downstream KA `WallBridge.directed_not_root_seed` proves the existing odd root-seed obstruction. Derive the beta-event execution and calibration before reading its attempt probability as classical turn workload.

- **Spacetime and amplitude structure.** Derive the Lorentzian signature and complex amplitude from
  substrate persistence instead of entering them as modelling premises; the finite gauge measure has
  site-reflection positivity. Blocker: no selection principle fixes the signature or complex structure,
  and the MassGap branch covers only the distinction substrate, not a continuum relativistic gauge
  theory (see [MassGap/README.md](MassGap/README.md)).

## Amplitude spectrum links

- Relate the downstream Wilson-root additive Hamiltonian to an admitted finite ordered tick and occupied sector. Supply its Economy/flavour-to-wall/address intertwiner and downstream charge readout before using the cyclic zero mode as a physical reference or particle identification.

- Derive the physical seeds, on-site path and occupied workload in the complete spin-covariant family; the matrix parameterization selects none (PMKAutomaton `SpinRootFamily.Seeds`, `full_family`, `reversal_seed_classification`; `GeneratorSelection`).
- Derive a factorization whose full tick is Closure covariant, not only its ordered factors; a palindrome gives inverse-time symmetry but is not permutation invariant (`AlignedWalk.word_covariant`, `palindrome_not_permutation_invariant`).
- Identify the physical spatial slice, admitted native sector and vacuum in the spin-covariant family (`RootLinkSymbol.rest_formula`; PMKAutomaton `SpinRootFamily.rest_matrix`; EP `WalkSpinTransport.carrierLift_intertwining`).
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
  is a physical move. KA `GenerationIndex` separates root-only conservation from the on-site wall hop; its support constraints do not select a unique physical generation readout.
