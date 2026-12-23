# e8p — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

## Tier Ladder follow-up boundaries

- Preserve the registered source freeze and official output. Any later mechanism
  revision must be a separate pre-registered round, never a response that edits
  the frozen source values or premises behind this comparison.
- Follow EP's mechanism searches: a maintaining funder for nested lower tiers,
  possible full spin return in one refresh, first-generation next order, charm
  shift, family map and confinement. Do not infer these from residuals.
- Replace independent reference-error propagation by a published covariance
  model if one becomes available, keeping the original report intact.


## constants.txt parity — remaining values

Not yet in `e8p`, compared against `PM-1-Arch/calculations/constants.txt`:

- **Lean definition exists, needs numeric bounds**: the absolute W mass
  (`w_window` needs the measured `M_Z` as a supplied input).
- **No Lean enclosure yet**: `alpha_s` at the tau (three variants), `alpha⁻¹(m_Z)`,
  the electron-closure coefficient and mass ratio, the sigma/D Yukawa dressing,
  the uncorrected absolute W/Z masses, the interface factor `k`, the strong
  readout with `k`, the radiative correction `1−1/k`, the anti-screening term `X`,
  Higgs impedance, weak aperture, vacuum-energy scaling, and the physical
  wavelength `λ_min`.

## Harder: Python value exists, no Lean enclosure yet

These need new interval proofs (and sometimes a supplied input) before they can
enter the catalogue:

- Paper 1: running `alpha(m_Z)` (needs the measured hadronic `Δα` input), and
  `alpha_s` at the tau (needs the Paper V flavor thresholds).
- Paper 3: the scalar VEV step formulas.
- Paper 4: the CP invariant `ε_K`. `|V_td|²`, `|V_ts|²` (`QuarkPaths.vtd_sq_bounds`,
  `vts_sq_bounds`) and `sin2β` (`Values.sin2Beta_bounds`) are bounded and only need catalogue rows.


## Experimental comparison backlog

Common measurements worth adding as extra references (the model values already
exist unless noted):

- **On-shell vs MS-bar**: `sin2_theta_W(MS-bar) = 0.23122`, replacing the
  current on-shell `weak_fraction = 0.222905`.
- **CKM/PMNS**: `delta_CP` (NuFIT), the two neutrino mass splittings
  `Δm²21`, `|Δm²31|`, and `|V_td|`, `|V_ts|`, `ε_K`, and `sin2β` as a catalogue row
  (it is compared in `FlavorPulls` only). The PMNS δ angle is currently only bounded as `(π, 2π)`.

- **Precision/QCD**: `g-2` (muon anomaly), `Λ_QCD`, W/Z widths; none has a Lean enclosure yet.

## Decay comparison and export follow-ups

The physical kernels and channel normalization are owned by
[ParticleAction](../../src/ParticleAction/TODO.md) and
[HadronConstants](../../src/HadronConstants/TODO.md); do not patch catalogue numbers to match data.

- **Follow improved source calculations (upstream dependency).** Add the corrected tau partial-width ratio
  and kaon semileptonic rows as their source proofs become available. The kaon
  pion-charge and lepton-mass kinematics must be fixed upstream first. Update correction-order
  metadata and keep older stages as marked intermediates; do not turn approximate review
  diagnostics into certified catalogue intervals. Reference covariances may replace the current
  explicitly stated independent-input propagation when available.

## Scripts to retire, once fully covered

- `PM-1-Arch/calculations/constants.py`, `particles.py`
- `PM-3-Nested/calculations/e8_impedance_calculator.py`, `e8_capacity_conservation_gravity.py`
- `PM-4-Dynamics/calculations/flavor_geometry.py`
- `PM-6-Cosmo/calculations/cosmology.py`

Keep `check_load_consistency.py` as the independent exact-rational tag-freshness check
until the LaTeX pipeline is pointed at `e8p --latex`.


## Tool backlog

- Extend the dependency checks to new supplied calculations as they appear.
  Check the short mathematical readings against symbolic normal forms where
  feasible. The current build checks the full expressions.
- Revisit the geometric equality multiplier, geometric J versus the CKM
  invariant, the kaon emission count and the data-selected nucleon binding
  coefficients with independent derivations in their owning libraries.
  Keep the frozen comparison series separate.

- Emit `--audit` tiers (bosonic / spectrum / combined).

- `--nuclear` still prints the He-4 closure gap, the mirror link difference and the static
  charge energies as text citing their theorems; print them from `src/` values if a computable
  form is added there.
- Add `--particle <spec>`: accept `6 7` aka carbon 13 v.s. the more stable carbon 12, print `Z/N/A`, configuration, shell counts, `2S+1`, E8 nuclear mass (`certifiedMass`), tabulated isotopic mass and half-life/decay. This is a lookup/display feature over frozen isotope data, not a new model value.
- `AlphaClockComparison` now lives in `src/PMAtoms/`. `ledgerScatterME` is computed from the 26 stable-line residuals.
- **Candidate scalar rows from `src/`**: `K_ℓ3` at leading order (`HadronTransitions.KaonSemileptonic`),
  the shell spacing coefficient `χ·m_p/Δ`, the O-17 spin–orbit splitting. Each needs a theorem
  with numeric bounds.
- Add a `--cite` mode.
- Point the papers' `\CatchFileBetweenTags` at `e8p --latex` output.
- Rename the directory to the final package name if `e8p` is kept as the binary.

Tighten the broad natural-unit muon, tau and neutron lifetime rows and finite meson bounds when their source enclosures improve.

## Values boundary (an API guideline, not a hard rule)

e8p pulls together the library modules and the experimental data and prints the comparisons. A
user who builds on the physics should be able to import the modules directly. Each library's
`Values` module is the boundary we aim for: most users should need only `Values`. It holds firmly
for E8Substrate and E8Constants (done: e8p imports only their `Values`); beyond them, reading
internal modules is fine when `Values` would get messy (mechanism tests such as
`ScaleComparisons`, `VevWindow`, `ReadoutPulls` open internals on purpose). Rule that does hold:
e8p never declares inside a src namespace (`E8PConstants.*` only).

## V2 follow-up

- Preserve both reports and their locks. Derive a fresh A-side paid tau structure
  leaving the muon unchanged; empty labels do not prohibit a larger execution.
- Follow the EP TODO order: quark scheme matching, charm, first-generation mass,
  confinement. Derive interface cadence/price and path overlap before promoting
  conditional v2 readings to unconditional physics.
