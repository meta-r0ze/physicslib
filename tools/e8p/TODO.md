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
- Paper 4: the remaining CKM matrix entries `|V_td|`, `|V_ts|`, and the CP
  invariants `ε_K`, `sin2β`.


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
[PMElementaryParticles](../../src/PMElementaryParticles/TODO.md) and
[PMHadrons](../../src/PMHadrons/TODO.md); do not patch catalogue numbers to match data.

- **Follow improved source calculations (upstream dependency).** Add the corrected tau partial-width ratio, full-Fermi/outer-radiative
  neutron rows, and kaon semileptonic rows as their source proofs become available. The kaon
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

- Emit `--audit` tiers (bosonic / spectrum / combined).

- `--nuclear` still prints the He-4 closure gap, the mirror link difference and the static
  charge energies as text citing their theorems; print them from `src/` values if a computable
  form is added there.
- Add `--particle <spec>`: accept `6 7` aka carbon 13 v.s. the more stable carbon 12, print `Z/N/A`, configuration, shell counts, `2S+1`, E8 nuclear mass (`certifiedMass`), tabulated isotopic mass and half-life/decay. This is a lookup/display feature over frozen isotope data, not a new model value.
- `AlphaClockComparison` now lives in `src/PMAtoms/`. `ledgerScatterME` is computed from the 26 stable-line residuals.
- **Candidate scalar rows from `src/`**: `K_ℓ3` at leading order (`PMHadronsDecay.KaonSemileptonic`),
  the shell spacing coefficient `χ·m_p/Δ`, the O-17 spin–orbit splitting. Each needs a theorem
  with numeric bounds.
- Add a `--cite` mode.
- Point the papers' `\CatchFileBetweenTags` at `e8p --latex` output.
- Rename the directory to the final package name if `e8p` is kept as the binary.

Tighten the broad natural-unit muon, tau and neutron lifetime rows and finite meson bounds when their source enclosures improve.

## Read only each library's Values

EP is done: `E8PConstantsProof` and the EP pulls modules read `PMElementaryParticles.Values`.
PMSubstrate is done: e8p imports `PMSubstrate.Values`, and the record entries read the
`PMSubstrate.E8Values` names. Bare `PMSubstrate.baseline` remains only as the argument of the Toll
and Margin term functions in `CompositeMassPulls`, and in two `Catalog` formula strings whose
values come from `PMCosmology.Primordial.baryonRatio`, which still unfolds `baseline` fields.
PMConstants imports: e8p imports only `PMConstants.Values`. Not yet Values-only in use: five files
still `open` internal namespaces that reach through the facade's transitive imports
(`ScaleComparisons` about 60 `open` lines; `ReadoutPulls`, `VevWindow`, `ScalarAccounting`,
`HyperScope`). `ScaleComparisons` and `HyperScope`/`ScalarAccounting` test internal mechanisms
(repair budgets, labels, scalar accounting) against measured windows, so they need more than
values; decide whether they stay as e8p mechanism tests or move. Two names live in e8p namespaces: `E8PConstants.ConstantReport.value` and
`E8PConstants.ScaleComparisons.ContentWeight.extensive_w_mass`. `ScaleComparisons` still opens the
`ReferenceDirections.DoubletChart` namespace; the namespace itself is not exportable.
Still open: PMHadrons, PMCosmology and PMAtoms. `E8PConstantsProof` imports internal modules of
PMHadrons, PMCosmology and PMAtoms, and several proofs unfold internal definitions.
`LeptonMassPulls` still reads pion and kaon names from `PMHadrons.MesonMasses`. For each library,
export the bounds e8p needs from its Values module, then switch the import.


## V2 follow-up

- Preserve both reports and their locks. Derive a fresh A-side paid tau structure
  leaving the muon unchanged; empty labels do not prohibit a larger execution.
- Follow the EP TODO order: quark scheme matching, charm, first-generation mass,
  confinement. Derive interface cadence/price and path overlap before promoting
  conditional v2 readings to unconditional physics.
