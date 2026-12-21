# E8Action — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes) are in
[SCOPE](../../SCOPE.md#named-premises).

## Review items (2026-12-21)

- **Closed Coulomb kernel is uninhabitable.** `CoulombKernel.Kernel` asks `lap G(·,y) = δ_y`, but
  `ResponseLaw.lap_sum_zero` gives `Σₓ lap f x = 0`, so summing over x gives 0 = 1 on any nonempty
  finite substrate. Every theorem taking a `Kernel` is vacuous. Replace it with a neutral-source
  kernel (`lap G(·,y) = δ_y − 1/|X|`) or a Dirichlet kernel, prove `IsEmpty (Kernel e)` for the old
  form, and derive charge balance on the closed substrate (Gauss: an isolated charge needs a
  compensating record or boundary flux). Lead for the proton's −1 (HadronConstants TODO §1).
- **α by an experiment inside the substrate.** Two normalized charged records, separated; solve
  for the field their maintained distinction needs; compute its incremental action; read the
  long-distance coefficient; prove it equals the admittance `1/geometricIndex`.

## Open in the continuum, finite on the substrate

- **Area law at `β = 1/2`.** Not a premise of any result (retired as a named input). It would
  give a string tension, i.e. an upper bound on composite colour overheads beyond the flux floor.
  Plain surface counting fails (`u · 20 ≈ 1.9 > 1`, `tools/area_law_surface_count.py`); a proof
  needs correlation inequalities or a renormalization step.
- **Mass gap of the substrate gauge field.** The continuum Yang-Mills gap is open; the substrate's
  transfer matrix on each finite torus has a spectral gap. The PM question is a lower bound uniform
  in the volume at the fixed spacing.

## Phase and workload

- Establish which amplitude law follows from the persistence constraints. Identify the occupied branch and vacuum, then prove independent-line addition and the footprint equality for that update.

## Clock workload

- Determine when the one-root phase advance also completes delivery of the local packet and any retained record. Count registered work on histories with the same endpoint.

## Minor

- **Polarization continuum matching.** Replace the continuum shell by the Brillouin-zone sum,
  and take the `PrimitivePolarization` transverse large-volume and regulator limits. The `K`,
  `P(1)` constants still need the structural `Q_diff` rewrite before a fixed-spacing comparison
  at the numeric coefficient.
- **Further field limits.** Joint-limit and operator-domain control for the integrated gauge Hessian,
  mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.
- **Carrier spectrum and radius certificate.** Certify the lowest positive level of the full
  216-dimensional operator and the spin-up rms radius in Lean (`tools/carrier_mode_exact.py`,
  `tools/carrier_rms_certificate.py`). Both tools are exact already (sympy over `ℚ(i)`, mpmath
  intervals), and nothing downstream waits on this, so it stays minor. Scoped (2026-12-10): `2H` has
  entries in `ℤ[i]`, so `p(H)p(−H)s₀ = 0` is a kernel-checkable integer computation, and the sign
  change of `p(−x)` on `[0.84119, 0.84120]` is `norm_num`. But that shows only that some root of
  `p(±x)` is a level; naming `E₀` needs `p(−x)` irreducible over `ℚ(i)` (or the 28 Krylov vectors
  independent), "lowest positive" needs an inertia count of `H − t` (an exact `LDLᴴ`, Sylvester), and
  the operator must first be a concrete `Matrix` tied to `ConfinedWalk.truncHop`. Several steps, not
  grunt work.

## Open premises from the E8 audit

Each row is an unforced choice to eliminate (OVERVIEW, "Premise audit"; SCOPE lines at `97c61b17`).

- **Clock · receiver tick** (SCOPE 53). `ClockRing.least_site_advance` selects one root for phase alone. It does not decide if a packet job needs more work.
- **Units · phase billing** (SCOPE 77). Event counts need a phase-bearing operation and an occupied mode. SI conversion is D.
- **Units · coherent rest** (SCOPE 102). `MassCurrency.principal_energy_events` needs a vacuum, ordered evolution and winding branch.
