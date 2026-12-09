# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

The masses in `CompositeMasses` and `MesonMasses` are the paper's proposed ledgers (status `M`):
their values match data, no term is derived from the composite. They are comparison records, not
tests of other results.

## The hadron template (OVERVIEW, "General form")

- **Closure switch.** Read from the parts (`HadronForm.Closes`, 2026-12-08): exactly the nucleons
  close; pions and kaons do not (a moving part covers its whole line, a conjugate with `-1`). Left:
  the nucleon's `CompositeExecution` satisfies `CorrectionsII.SplitPricing` (the saving in the whole,
  the inclusion in the pair).
- **Closed hold.** FC's support rule gives the dimension (`HadronForm.closed_holds_area`: a boundary
  needs dimension 2; `open_holds_line`: configuration only, dimension 1). Left: that a closed
  composite regulates its boundary coordinate (it owns the sphere, `no_flux_admissible`) as a
  `SupportRule` instance, and that the dimension-2 region of one cycle is the causal cone
  (`causal_cone_card`).
- **Charge load.** One switch (`HadronForm.charged_switches`), two coefficients: baryon
  `alpha (D + 1/D)`, meson `alpha (sigma - chi)/chi`. Derive the coefficient.
- **The rests.** In place: `HadronForm.template` (hold + covering) and every proposed ledger as
  template + rest (`*_template`). Derive the rests, one composite at a time, as part of each binding's overhead (one cell is one minimal defect,
  `MesonLines.cell_is_minimal_defect`): the pions (`pion0Footprint`, `pionPlusFootprint`), the kaons
  (`kaon0Footprint`, `kaonPlusFootprint`), the nucleons (`protonFootprint`, `neutronFootprint`, and
  the base's `-1/D`).
- **K+'s `+D pi`.** With a moving part covering its line, the rule gives neither kaon a covering
  term, matching K0; K+'s proposed `+D pi` is the one left over. Decide it with the derived kaon
  residuals.

## Composites and stability

- `Nucleon` keeps its own `Quark`/`Colour` slot types over the same channels as `Composite`
  (`slotChannel`, `Quark.object`). Fold them into `Composite` if a second user appears.
- One threshold statement for finals that mix catalogue objects and composites (EP `ThresholdStable`
  covers catalogue objects, `Particle.Stable` species; both now check Q/B/L and fermion parity).

## Composite executions

- Mesons: the binding Protocol and labels (in place: `MesonLines.pionPlus_binding_holds`,
  `kaonPlus_binding_holds`, `pion0_binding_holds`). Nucleon: the binding Protocol and the capacity
  value (bracketed by `10 pi`, `NucleonInterface.nucleon_binding_capacity`; sufficient at `Delta`).
  The nucleon's whole is PMAction `Execution.HandoffUpdate` (proton `closed`, neutron `ofWidth`).
- Six-pillar necessity: `MesonMasses`, `CompositeMasses`, `Occupancy` and `TollGovernor` do not
  instantiate `PersistenceMechanics.PillarNecessity.Model` with their own dynamics. Composites close at
  the interface (overhead the colour flux, encoding the colour singlet, transfer colour reflected);
  `TollGovernor` is a record's Toll (boundary weight is not a duration floor) and Governor (cycle
  credit is not a bounded-feedback recurrence). `Occupancy`'s persistence predicate is supplied.
- `StrangeCarrier`: derive the line carrier's occupation of PMConstants `CarrierDirectionRegister`;
  the register's cardinality alone is not a mass or a refresh duty.

## Hadron spectral function (feeds three items downstream)

Physics takes `R(s)` from `e+e-` data (or lattice QCD). PM has the hadron spectrum, so the spectral
function of the vector current is a substrate quantity: a positive sum of poles on each torus
(`PMAction.SpectralForm.dispersive_rate`). It gives:
- hadronic `Delta alpha` (PMConstants W/Z, about `0.028`);
- the muon's hadronic two-loop term, `−0.042 (α/π)²` (Decay);
- the strong dressing `h` of a quark pair at the tau mass (Decay `tauHadronic`, about 1.213).

## Dressing (after the weak widths)

- Magnetic moments from the resolved, centre-of-mass-projected carrier, with recoil; the axial and
  pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`), its value
  needs the carrier's size (PMAction).
- The Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the
  colour coupling at cube scale.
