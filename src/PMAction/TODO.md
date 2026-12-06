# PMAction — open work

## Major

- **Admission (shared with PMKAutomaton and PMElementaryParticles).** Four items ask the same thing:
  tie an abstract operator to an admitted, occupied, persisting configuration. Survey and a shared
  definition: see the admission note below.
  - Native admission: instantiate the root-kernel envelope with physical invariant features, the
    clock/reference symmetry representation and a required occupied configuration
    (`GeneratorConstraints.Data`, `Admissible`; downstream `GeneratorConstraintBoundary`).
  - Wall and wire inputs: derive the detuning, carrier transfers and paid flag schedule that enter
    `DetunedWire.detunedWireOperator` and `TollAmplitude.weightedFlagCost` for a specific persistent
    configuration. Establish the physical generator/mode identification with `WallExchange.H2`:
    `WallRest.directed_generator` proves the conditional scaled Hamiltonian identity, but downstream KA
    `WallBridge.directed_not_root_seed` proves the existing odd root-seed obstruction. Derive the
    beta-event execution and calibration before reading its attempt probability as classical turn
    workload.
  - Amplitude spectrum link: relate the downstream Wilson-root additive Hamiltonian to an admitted
    finite ordered tick and occupied sector. Supply its Economy/flavour-to-wall/address intertwiner and
    downstream charge readout before using the cyclic zero mode as a physical reference or particle
    identification.
  - Occupied program accounting: derive the recurring visits, physical resources and local valuations
    for `CommonResponse.bookedCapacity` from an admitted generic execution.
- **Complex amplitude.** Derive the complex amplitude structure from substrate persistence instead of
  entering it as a modelling premise; the finite gauge measure has site-reflection positivity. Blocker:
  no selection principle fixes the complex structure, and the MassGap branch covers only the
  distinction substrate, not a continuum relativistic gauge theory (see
  [MassGap/README.md](MassGap/README.md)). The Lorentzian signature is the Substrate premise
  `SignaturePostulate` (PMSubstrate TODO); Action inherits it.

## Minor

- **Cutoff remainder, outer zone.** `FiniteKernel.shell_finite` bounds the finite one-loop kernel in
  the ball `a^2|k|^2 <= 6`. Open: the continuum tail `|k| > M` (`pi^2 a^2/6` at the edge) and the
  lattice's outer zone `a^2|k|^2 > 6` (a lower bound on `LeadingLog.symbol` away from the origin: the
  photon kernel has no doublers; on the zone `Sum_r (1 - cos r.x) = 2 (12 + Sum c_i^2 - (Sum c_i)^2)`
  with `c_i = cos x_i`, zero only at the origin). Both are `O(a^2)`.
- **Polarization continuum matching.** Compare the normalized primitive-period response tensor
  (`PrimitivePolarization`) with the continuum shell through its transverse large-volume and regulator
  limits. Sharpen the lattice remainder bound enough to compare it with
  `tools/lattice_polarization_check.py` at fixed spacing.
- **Further field limits.** Establish joint-limit and operator-domain control for the integrated gauge
  Hessian, mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.
- **Carrier spectrum and radius certificate.** Certify the lowest positive level of the full
  216-dimensional operator and the spin-up rms radius in Lean. The existing exact subspace and radius
  calculations are in `tools/carrier_mode_exact.py` and `tools/carrier_rms_certificate.py`.
