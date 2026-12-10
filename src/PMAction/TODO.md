# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Composites

- **Remaining instances.** The nucleus and the atom are composites (PMAtoms `NucleusInterface`,
  `AtomInterface`; hydrogen is `Z = 1`), with labels and boundary in place. Each still owes its
  overhead and capacity values from its own update (PMAtoms TODO, N1 and A1). The nucleon's
  binding Protocol and capacity value are Hadrons items. For colour, the overhead's bound is
  `AreaLawInput`.

- **The pair-flip readings (task 0).** `PairSubRecord` prices one spin flip of a pair as one line
  per colour state it holds its orientation on (3 for two quarks, 9 for a quark and an antiquark),
  with no fitted input; the hadron rows are within 0.1–7% (PMHadrons `SpinFlip`). Two readings to
  derive: (a) a hadron's binding lines are full, so each held state needs a line of its own (from
  `ModeRecord.single_line_iff` and PMHadrons `MesonLines`); (b) (tracked with FC's stream map in KA TODO, "Stream binding") the pair holds its orientation on
  every colour state exchange allows, because it holds no colour reading (`StateIdentity`, KA
  `ColourMap`). The switch between the regimes is one rule (PMHadrons `MesonLines.held_state_fits`,
  `held_state_new_line`): a held state inside the lines' slack is a contact share (PMAtoms
  `Hyperfine`), one past it takes one more line. Reading (a) is then: a hadron's held state exceeds
  its slack (π⁰'s is about 6 electron masses).
  Retired with this: the density route (three carriers with a colour field between them gave the
  pair quantities about 4× short; the string costs about 1.5 GeV, `tools/three_carrier_string_dirac.py`)
  and the identical-carrier distinction reading (it gives ρ = π).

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
