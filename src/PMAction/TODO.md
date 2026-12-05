# PMAction — open work

## Scope premises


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

- Derive the recurring visits, physical resources and local valuations for `CommonResponse.bookedCapacity` from an admitted generic execution.
