# PMAtoms — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

- The nuclear spin term. A nucleon link holds its spin orientation on one colour state
  (PMAction `PairSubRecord.singletPairStates`) and its binding does not fill a line, so its spin flip
  is in the contact regime (`Hyperfine`), not whole lines: no line-scale spin term in nuclei, as the
  deuteron's MeV-scale spin splitting shows. Derive the nuclear contact term (the pn spin-1 link
  binds, the spin-0 one does not) and test it on the missing potential symmetry energy
  (`IsospinLedger`: `14–15` MeV against `23.7`).

- Derive whole Toll and Margin counts and the shared-link residual from the nucleus and atom configurations (`LevelBudget.footprint`).

**Open.** The bulk: with both isospin terms present the stable-line masses are `≈ 110 m_e`
heavy on average, because `certifiedMass`'s bulk terms (and the alpha-cluster binding) already
carry the average symmetry cost along the line. A full-chart ledger needs the bulk re-derived
with the isospin terms present; the occupancy ledger's symmetric filling energy has no E8 link
potential to pair with (`IsospinLedger` docstring). Until then the valley (which `(Z, N)` are
stable, `NuclearRegime`/`PersistenceSelection`) is a comparison, not a result.

- Derive the universal alpha width. The current E8 width is frontier-local: the `(43/8)Z/√Q−84`
  cost leaves U-235 as the outlier, and the `cKf` absolute scale is about `10¹⁵` too long. The
  missing input is a Q-dependent preformation or a regime-dependent barrier coefficient. Compare
  in `OVERVIEW.md` §Comparison.
- Derive the odd-A alpha hindrance scale. The two-level mixing `σχ/(χ·gap+1)` fixes U-235 and
  Pu-239, but the Nilsson level scheme and the scale are candidates.
- Derive the fragment overlap for α/fission hindrance, using the composite configuration required
  by `PMHadronsDecay.Emission`. Compare the odd-A α cases in `OVERVIEW.md` §Comparison.
- Derive the fragment-resolved fission barrier and collective inertia. The one-shot yield scale
  `Δ²/(D+σ)` is a candidate, not a universal law; the superheavy No/Rf entries need a nonlinear
  barrier.
- Derive `β·c0` for the finite spectral beta fraction. The fraction is not a lifetime.
- Derive a channel rule for the `41/43` phase margin, and test the E8 tick on a second
  clock-sensitive decay.
- Replace the amplitude ledger with species-specific spinors.
- Derive the charge coefficient from the uncalibrated lattice Green function. The mirror data
  give `k ≈ 1.30 m_e`; the present `c·3/5 = 0.754` is too small, and `c = πD/(2σ) = 1.257` is
  within 3.5%.
- Re-derive or remove the typed `σ/ν` asymmetry. The `A ≥ 11` mirror data do not support it; a
  two-parameter fit gives it a negative coefficient.
- Derive the residual offset left after whole alpha closures: `≈ −5 m_e` for `A < 70` and
  `≈ −12 m_e` for Sn–Pb. Candidates: the linear isospin suppression of alphas, and the
  identified weights. Derive, do not fit.
- Derive screening and the electron fill order used by the atomic configurations.
- Keep continuum comparisons until each E8 replacement has a numerical counterpart. Mark
  candidate modules experimental and keep the measured residuals in `OVERVIEW.md` §Comparison.
- The alpha attempt is the parallel-channel rule (`AlphaClockComparison.alphaAttempt_parallel`); the nested convention is serial gating. Open: derive that the `⌊min(Z,N)/2⌋` alpha channels share no gate.


## Six-pillar necessity: execution bridges still open

Each row closes in one of three layers (PMAction OVERVIEW, "Execution"): a record (the object's own execution as a six-pillar `PillarNecessity.Model`,
`PersistenceMechanics.Execution.AdmittedExecution`, `ModeRecord`), an interface between a composite and its
parts (Paper III's three nested rules: overhead within capacity, encoding relative to a reference,
transfer within reserve), or a transition (`PersistenceMechanics.Execution.TransitionExecution`). The audit
found no complete instance in the modules below. These are missing mechanisms to derive, not
additional premises or changes to numerical values.

Layers: `DecayInstantiation` is transitions (`TransitionExecution`; Decay `MuonTransition` is the first instance); `ShellSystem`, `System` and `SystemTower` are composites (interface: the nucleus–electron binding's overhead, encoding and transfer). The composites are in place (2026-12-10): `NucleusInterface.nucleus` (A nucleon records) and `AtomInterface.atom` (the nucleus record and Z electrons; hydrogen is Z = 1). OVERVIEW, "The nucleus and the atom as three nested systems", names their subsystems (N1–N3, A1–A3) and places the existing terms. Open, one at a time:

- **Nucleus overhead and capacity (N1), from the pillars (2026-12-11).** The binding is the
  composite's overhead, paid from the parts' slack (`CompositeExecution.Persists`: overhead ≤
  capacity + slack; each nucleon part holds one line). Data: the binding phase per nucleon
  (`B/(AΔ)`) is 0.05 (d), 0.13 (H-3), 0.32 (He-4), 0.35 (C-12), 0.39 (Ca-40), 0.400 rad (Fe-56,
  Ni-62), 0.35 (U-238): always far inside one line, so every nucleus is in the contact regime and no
  interface capacity is needed (`own_capacity_needed` is slack). "8–10 nucleons per line" is this
  per-nucleon share, not lines owned by the binding. Derive it pillar by pillar, PM first:
  1. Capacity: in the bulk no reading distinguishes nucleons, so each takes an equal share
     (`CapacityPartitioning.symmetric_share`).
  2. Margin: the share grows until it meets the part's margin radius; the cheapest admissible gain
     saturates there (`MinimumMargin.saturation`). This is why the binding per nucleon saturates.
  3. Derive the saturation value from the nucleon part's record. Data: 0.400 rad per tick per
     nucleon. What the records give (2026-12-11): a record's Capacity slack is `π − θ` per tick
     (`RestExecution.model`: intake `π`, demand `θ`); its Margin radius is `1/2` link (spatial, not a
     phase), so `MinimumMargin` does not by itself give a phase bound. The PM source of a contact
     share is the nucleon's unfilled line: the nucleon holds 14 whole lines against overhead `Δ`
     (`NucleonInterface.nucleon_binding_capacity`), so its spare is `14π − Δ − Σθ_quark` =
     `0.982 rad − Σθ_quark` per tick. Open: (a) the quark parts' demands `θ_quark` (FC u/d rows);
     (b) why bulk nucleons give `0.400` of it (`0.407` of `14π − Δ` before the quark demands).
     `χ/σ = 0.4` matches the data to 0.06% but no record reading gives it yet: do not set it.
  4. Map: below saturation, the deficit is the surface's unclosed links (`NuclearPacking3D`); above
     it, the decline is N3's charge cost.
  The old link weights and `3/5` sphere factor (`TwoLedger`) are not used here.
- **Nucleus boundary (N3).** Derive the charge coefficient as the field's cost through a matched boundary (`matched_admissible`, `FluxShells.persisting_source_no_floor`); see the charge-coefficient item above.
- **Helium's two electrons (A1, A3).** The shared shell: the second electron's binding with the first electron's screening, through `atom` at `Z = 2`.
- **The general `ShellSystem`** as `atom` with the shell subsystem (A1) instantiated.

| System | Existing object | Open mechanism |
| --- | --- | --- |
| `DecayInstantiation` | `betaDecayChannel`, `alphaDecayChannel`, `fissionDecayChannel`: rate-preserving template assignments. Toll holds the attempt flux `1/Delta` here; the canonical Toll is `c0` (`DecayChannel`), so the flux belongs with Capacity. | Map: overlap/hindrance factors are not a corrected drifting record. Margin: yield weights are not distance to a non-viable set. Capacity, Protocol, Toll and Governor also require execution mechanisms, not their named scalar slots. |
| `ShellSystem` | `orbital_capacity`, `protocol_deterministic`, shell/emission/background identities. | Margin: background coefficient is not a robust viable distance. Map: shell boundary is not reference-relative record correction. Ordered orbitals do not give Protocol reading; resource, duration-floor and feedback evolutions remain open. |
| `System` | Unified level, mass, charge and binding dispatch. | Map and Margin: no record/reference dynamics or admitted viable set. The static sum type supplies no reserve, replica, duration-floor or feedback execution. |
| `SystemTower` | `LevelBudget`, footprints and additive binding-budget identities. | Capacity: no reserve/intake/demand trajectory. Supplied binding amounts do not establish Margin, corrected-record Map, Protocol reading, duration-floor Toll or feedback Governor. |
