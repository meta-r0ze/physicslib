# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

## Align with EP and FC (this round)

- **One composite type on the EP catalogue.** Done (2026-12-08): `Composite` (catalogue objects,
  labels summed, `ColourNeutral`); `CompositeStates` deleted; `Nucleon`'s quark charge and baryon
  number read the catalogue (`Quark.object`, `labels_eq_composite`); `Particle`'s Q/B/L are its
  constituents' (`Species.constituents`). Left: `Nucleon` keeps its own `Quark`/`Colour` slot types
  over the same channels (`slotChannel`); fold them into `Composite` if a second user appears.
- **Stability on EP's threshold.** `Particle.ParticleDecay` now conserves the catalogue labels of the
  constituents, as EP's `Allowed` does; its finals are species, all colour singlets, as EP's
  `ThresholdStable` finals are. So `Particle.Stable` is the composite form of EP's threshold, and
  `proton_stable` its proton instance (baryon number), as `ElectronThreshold` is the electron's.
  Left: one statement that covers both (finals mixing catalogue objects and composites), and EP's
  fermion-parity condition, which `ParticleDecay` does not check.

## Masses

- **The general form** (OVERVIEW, "General form"). In place: `HadronForm` reads the line parts and
  the charge switch from the composite (meson hold `χ + σℓ`, `charged_switches`). Left: the closure
  switch (FC's covering rule, with conjugate covers), the baryon hold (why the cone, not cells), the
  charge-load coefficient (baryon `α(D+1/D)`, meson `α(σ-χ)/χ`), then a template `hold + switched
  terms` checked against each proposed ledger.
- **Two colour-neutrality definitions.** `Occupancy.ColourNeutral` (every colour net zero) holds only
  for mesons: a baryon `rgb` fails it. `Composite.ColourNeutral` (equal counts) holds for both. Keep
  `Composite`'s and restate `occupancy_ge_two_of_colourNeutral` on it (carriers that are quarks).

The masses in `CompositeMasses` and `MesonMasses` are the paper's proposed ledgers (status `M`):
their values match data, no term is derived from the composite. They are comparison records, not
tests of other results.

- **Derive the residuals, one composite at a time,** as part of each binding's overhead (one cell is
  one minimal defect, `MesonLines.cell_is_minimal_defect`):
  * pion: the placement that attains the `chi`-cell bound, then its neutral and charged residuals
    (`MesonMasses.pion0Footprint`, `pionPlusFootprint`);
  * kaon: why it holds `chi` cells plus the `sigma`-direction register, then its residuals
    (`kaon0Footprint`, `kaonPlusFootprint`);
  * proton and neutron: attach the proved cone (`NucleonBase`) and derive Map, Toll, Margin and the
    residual (`protonFootprint`, `neutronFootprint`).
- **Nucleon `-pi D`.** Linked: the nucleon saves the covering its `ud` pair runs (FC `LightPair`,
  `NucleonBase.residual_is_pair_run`). To prove: the nucleon's `CompositeExecution` satisfies
  `CorrectionsII.SplitPricing`. The `-1/D` is open.
- **Kaon test of FC's covering rule.** The rule (FC TODO, u and d rows) gives K+ (`u sbar`) no term
  and K0 (`d sbar`) `-pi D`; the proposed ledgers have `+D pi` and `-2 pi/(nu - chi)`. Decide it
  with the derived kaon residuals, not the proposed ones. Pion: no term, as the rule gives
  (`LightPair.conjugate_covers_cancel`).
- **Quark rows.** The ledgers count quarks as `eta` and integers; FC's rows (`RowTemplate`,
  ratios at one scale) are not used. Reconcile once the residuals are derived.

## Composite executions

- Mesons: the binding Protocol and labels (in place: `MesonLines.pionPlus_binding_holds`,
  `kaonPlus_binding_holds`, `pion0_binding_holds`). Nucleon: the binding Protocol and the capacity
  value (bracketed by `10 pi`, `NucleonInterface.nucleon_binding_capacity`; sufficient at `Delta`);
  the parts' light masses (PMAction TODO). The nucleon's whole is PMAction `Execution.HandoffUpdate`
  (proton `closed`, neutron `ofWidth`).
- Six-pillar necessity: `MesonMasses`, `CompositeMasses`, `Occupancy` and `TollGovernor` do not yet
  instantiate `PersistenceMechanics.PillarNecessity.Model` with their own dynamics. Composites close at
  the interface (overhead the colour flux, encoding the colour singlet, transfer colour reflected);
  `TollGovernor` is a record's Toll (boundary weight is not a duration floor) and Governor (cycle
  credit is not a bounded-feedback recurrence). `Occupancy`'s persistence predicate is supplied.
- `StrangeCarrier`: derive the line carrier's occupation of PMConstants `CarrierDirectionRegister`;
  the register's cardinality alone is not a mass or a refresh duty.

## Dressing (after the weak widths)

- Magnetic moments from the resolved, centre-of-mass-projected carrier, with recoil; the axial and
  pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`), its value
  needs the carrier's size (PMAction).
- The Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the
  colour coupling at cube scale.
