# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Composites

- **Remaining instances.** Atoms `System` (first case in place: Atoms `HydrogenInterface`; next cases
  in Atoms TODO). It owes its overhead, labels and transfer law from its own update. The nucleon's
  binding Protocol and capacity value are Hadrons items. For colour, the overhead's bound is
  `AreaLawInput`.

- **The carriers' interaction inside the cube (pair density; the density route, fallback to the held-readings item below).** The confined-carrier tools take the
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
  density).

- **Held readings of a composite of identical carriers (task 0, first).** PM prices pair effects
  by counting (PMAtoms `HundRule`: a coincidence of two electrons costs a distinction event, and
  same-spin pairs never coincide; `IsospinLedger`: persisting pair states, now
  `PersistenceMechanics.PairStates`). Write the general rule here, beside `CarrierStatistics`, and
  read it case by case: electrons (reproduce `HundRule`), nucleon links (reproduce `4` and `1`),
  quarks in a colour singlet, the orientation orbit (PMHadrons §2). First reading (2026-12-10, to
  check): **every coincidence of two identical carriers costs one distinction event, priced by the
  cheapest label the composite holds that tells them apart.** Electrons: spin-singlet pairs coincide
  and spin tells them apart; spin-triplet pairs never coincide (Hund). Quarks in a singlet: colour is
  antisymmetric, so every pair coincides; a spin-0 (flavour-antisymmetric) pair is told apart by spin
  and flavour, which the composite holds; a spin-1 (flavour-symmetric) pair only by colour, which a
  singlet reads only through its reference (KA `ColourMap`, PMHadrons `SingletReference`). If a
  colour distinction costs more than a spin distinction, every spin-1 pair costs extra: the Δ (three
  spin-1 pairs) lies above the N (`1.5` on average), and Σ above Λ (Λ's `ud` pair has spin 0). Both
  signs are right. The pair weights follow from `⟨σᵢ·σⱼ⟩` (spin-1 fraction `(s + 3)/4`): N `1.5`,
  Δ `3`, Λ (ud `0`, us and ds `0.75` each), Σ (ud `1`, us and ds `0.25`), Ξ (ss `1`, us `0.25` ×2).
  With each part read at its share of the whole (the price per costly pair scales as `1/(mᵢmⱼ)`, as
  the moments do) and one input, Δ − N (Breit–Wigner): Σ − Λ `70` MeV (data `77.5`, −10%), Σ* − Σ
  `188` (`191`, −2%), Ξ* − Ξ `188` (`215`, −13%) (`tools/baryon_distinction_count.py`). So the
  rule carries the whole spin pattern of the octet and decuplet. Open: the absolute price per costly
  ud pair, `κ = 195` MeV `= 382 mₑ` (2.8 lines `πΔ`), from what a colour distinction read through
  the reference costs against a spin distinction. In Lean: `DistinctionEvents` (the electron case as
  this rule, `electronEvents_eq`; the quark counts, `decuplet_minus_octet`). The Δ is a resonance, so
  Δ − N is uncertain by about 10% (pole `271`, Breit–Wigner `293` MeV); the stable Σ − Λ alone gives
  `κ = 216` MeV. So `κ` is `2.6–3.1` cells per costly ud pair; a candidate price should land there.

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
  `tools/carrier_rms_certificate.py`).
