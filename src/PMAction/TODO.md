# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Composites

- **Remaining instances.** Atoms `System` (first case in place: Atoms `HydrogenInterface`; next cases
  in Atoms TODO). It owes its overhead, labels and transfer law from its own update. The nucleon's
  binding Protocol and capacity value are Hadrons items. For colour, the overhead's bound is
  `AreaLawInput`.

- **The carriers' interaction inside the cube (pair density; the density route to the price below).** The confined-carrier tools take the
  three carriers as independent in a free cube with a hard wall (the bag reading: the colour field
  is the wall). That gives the hadron's one-carrier quantities (`g_A`, radius, μ with inertia `M/3`)
  but pair quantities about 4× too small (`⟨δ⟩` for N–Δ, `⟨1/r⟩` for the isospin splittings;
  Hadrons TODO §3). PersistenceMechanics needs nothing new: the binding's content is owed by the
  substrate's update, as hydrogen's is by its Coulomb dynamics. Needed: the three-carrier state with
  the colour field between the carriers (the singlet's pairs attract, and one flux link costs
  `2.67 ħc/a`), not only at the wall. One-carrier densities can stay as they are while pairs sit
  closer, so `g_A`, the radius and μ need not move.
  Tested (2026-12-10, `tools/three_carrier_string_dirac.py`, Dirac carriers, no pair creation,
  0..6-link junction length (`SingletJunction.spread_le_six`)): at the derived `2.67/a` per link the carriers cluster
  (`⟨δ⟩` 28× at fixed size) but the energy rises about 1.5 GeV. The free carriers already give the
  binding (`3E₀ = 720` MeV against `M_N − 3` lines `= 732` MeV at the radius' `a`), so mass and radius
  allow an interior string of at most about `0.05/a`, where `⟨δ⟩` gains under 10%. So the bag
  reading stands, and the colour string between the carriers is not the missing pair density.
  Open: what else raises the pair quantities (or whether the gap is in the coupling, not the
  density). This is the same number as `κ` in the next item: the density route
  computes it, the distinction rule counts around it. One answer closes both.

- **The price of a colour distinction (task 0).** The distinction rule (`DistinctionEvents`: every
  coincidence of two identical carriers costs one distinction event, priced by the cheapest held
  label that tells them apart) now reads all four cases: electrons (`electronEvents_eq`, PMAtoms
  `HundRule`), nucleon links (`IsospinLedger.likePersistingStates_eq_antisymmetric`: 1 of 4), quarks
  in a singlet (`decuplet_minus_octet`), the orientation orbit (PMHadrons
  `HadronForm.closed_cover_returns`). With the price per costly pair scaled as `1/(mᵢmⱼ)` and Δ − N
  as one input, it carries the octet and decuplet spin pattern (Σ − Λ `70` against `77.5` MeV,
  Σ* − Σ `188` against `191`, Ξ* − Ξ `188` against `215`; `tools/baryon_distinction_count.py`).
  Open: the absolute price per costly ud pair, `κ = 2.6–3.1` cells (`195` MeV from Δ − N, whose
  pole and Breit–Wigner values differ by 10%; `216` MeV from the stable Σ − Λ), from what a colour
  distinction read through the singlet's reference (KA `ColourMap`, PMHadrons `SingletReference`)
  costs against a spin distinction.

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
