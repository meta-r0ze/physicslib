# E8Action — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Composites

- **Remaining instances.** The nucleus and the atom are composites (PMAtoms `NucleusInterface`,
  `AtomInterface`; hydrogen is `Z = 1`), with labels and boundary in place. Each still owes its
  overhead and capacity values from its own update (PMAtoms TODO, N1 and A1). The nucleon's
  binding Protocol and capacity value are Hadrons items. For colour, the overhead's bound is
  `AreaLawInput`.

- **The pair-flip occupation reading.** `PairSubRecord.held_on_all_colours` gives 3/9 held
  states under colour-blindness; injective encoding needs at least that many levels. Supply a
  joint candidate space and prove disjoint ownership before summing overlapping pair budgets.
  Determine whether the orientation is a whole-held record or a persistent pair subsystem;
  the same conditional StateIdentity result permits either supplied readout. Reading each
  level as a line reserves capacity, not full occupation (`CapacityPartitioning.capacity_of_levels`,
  `occupied_le_reserved`). Derive the held orientation's drift, demand and per-colour service from
  the admitted update, including a multi-line part, before selecting its occupation. The product
  in `flipPrice` remains a borrowed moment reading. Cheap ParticleConstants-row tests of demand ratios, inverse
  demand, integer line counts and unused capacity all fail across mesons and baryons
  (`tools/spin_level_occupancy.py`, report beside it). None is promoted to a new Lean price.
  A universal additive pair-only price also forces Σ*−Σ = Ξ*−Ξ with the existing spin weights;
  derive an environment-dependent execution or an additional spin-dependent whole term.
  The single-state encoding result leaves contact occupation unspecified.

## Open in the continuum, finite on the substrate

- **Area law at `β = 1/2`** (`AreaLawInput`, a named input). On the D4 triangle lattice at the
  derived `β` the Wilson-loop decay is a statement about a finite transfer matrix per torus, not the
  continuum confinement problem. Compute or bound it (strong-coupling character expansion, or a
  certified finite-volume evaluation); plain surface counting misses by about 2
  (`tools/area_law_surface_count.py`). Removes the named input and bounds the colour overheads.
- **Mass gap of the substrate gauge field.** The continuum Yang-Mills gap is open; the substrate's
  transfer matrix on each finite torus has a spectral gap. The PM question is a lower bound uniform
  in the volume at the fixed spacing. Same machinery as the area law; do after it.

## Minor

- **Polarization continuum matching.** In place: the sharp shell bound
  `PolarizationShellIntegral.shell_integral` with the `hi²−lo²` `q²` error and the
  `1/lo−1/hi` cubic error. Left: replace the continuum shell by the Brillouin-zone sum, and take the
  `PrimitivePolarization` transverse large-volume and regulator limits. The `K`, `P(1)` constants
  still need the structural `Q_diff` rewrite before a fixed-spacing comparison at the numeric
  coefficient.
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
