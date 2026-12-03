# PMAction — open work

- Derive the physical viable/non-viable boundary and stochastic perturbation of the generation loop before selecting eps_loop as a Margin effect. Determinant criticality alone does not force zero metric Margin or a positive deficit.
- Derive the nonzero singular-mode denominator bound for the admitted deficit path (including complex carrier phases) before upgrading `CriticalLoop.conditional_ratio_error_bound` to a full operator spectrum expansion. Retain the correct raw/normalized gain sign and the non-unit fixed-t product coefficient; derive any large-t approximation separately.


- Derive the physical zero-mode texture frame and its next-order off-diagonal perturbation, including any third-state coupling. Prove an up-rotation error and the charged-current identification before applying `TextureZeroReadout.DownSectorCarriesCabibbo`; resolve whether the aperture is an angle or a sine entry for that readout.

- Resolve the mass-unit fork in SCOPE: admit either the next-order electron phase and single-line conversion, or the occupied independent lines and additive phase account with a one-event electron. Test the unsuppressed-link scale as an alternative physical calibration; preserve the existing ledgers until its conversion is proved.

- Derive whether e and u need an extra carrier factor relative to nu and d (candidates: charge-dependent dressing, wall asymmetry, conjugate link); derive, do not fit. First admit a wall-specific normalized, clocked node-restoring process: `NodeCarriers.wall_asymmetry` prevents inferring one common two-wall carrier law from reference stationarity. No node-law species spectrum is selected yet.

- Derive the charged-lepton and reference rest execution: complete primitive event counts, shared-resource ownership or parallelism, pulse durations, mandatory response and the amplitude-to-count map. The downstream `SubstrateSchedule` fixes the substrate service totals and fits a supplied reference booking; it does not derive compulsory reference work or identify a channel service with a primitive transfer. `RestSchedule` retains the conditional general event budget. Supply an admitted joint labelled stochastic execution and common primitive clock: `RootTransferPhase.heat_matches` matches two transfer ticks, not a service quota to an attempt count. The downstream residual scalar constraints still select no carrier ratio or branch.

- Derive the occupied footprint-to-phase identification and the physical unit calibration in [SCOPE](../../SCOPE.md#named-premises). The first-order charged Economy phase is zero; derive the next-order phase before using it as the electron unit. Keep the exact full-wall and effective singular operators distinct until their bridge is proved.

- derive K/k (approximately 64 or 1/64) for leptons. These are comparison targets, not selected Lean values. Admit the class/wall-resolved carrier event and clock map; determine the physical branch.
- Determine whether up-type needs its own flip or orientation. `SectorLinks.links_iff_yukawa` permits the conjugate up-type link; its effect on the typed event law is open.
- Derive the first generation's next-order mass beyond the exactly singular first-order Economy operator.

- carriers kappa per (class, wall, type) from the reference background. Derive physical admission of the separate TypedModes factor, the common-incidence light-operator identification, carrier/crossing rates and the per-type pricing/flip law. Derive the actual internal-register read execution, same-spectrum replacement family and non-read bills (`FlipReadPricing.type_spectrum_selection` is conditional); determine whether these select a species-blind primitive attempt law: KA `SharedFlip.not_type_blind` permits unequal admissible rates while preserving charge and reference-wall stationarity. Shared flip compatibility requires equal cycle products; tensor placement and the conditional Economy theorem do not supply that premise.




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

- Derive physical typed-sector admission, its reference/current contract and event price. Generic record and transport identities alone do not supply these inputs.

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
