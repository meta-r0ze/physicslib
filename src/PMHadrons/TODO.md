# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

The masses in `CompositeMasses` and `MesonMasses` are the paper's proposed ledgers (status `M`):
their values match data, no term is derived from the composite. They are comparison records, not
tests of other results.

## The hadron template (OVERVIEW, "General form")

- **Closure switch.** Read FC's covering rule from the composite: an at-rest part that runs every
  boundary stream, with a quark and an antiquark covering in opposite orientation
  (`LightPair.conjugate_covers_cancel`). Settle the mixed case `u dbar` (u runs one stream, `dbar`
  both, reversed). Nucleon: the switch gives its `-pi D` (`NucleonBase.residual_is_pair_run`); to
  prove, its `CompositeExecution` satisfies `CorrectionsII.SplitPricing`.
- **Baryon hold.** Why a baryon holds the `Delta^2` cone (`NucleonBase`) and a meson `chi + sigma l`
  cells (`HadronForm`), when both own a sphere. Candidate: a baryon's colour total is readable only
  for the whole (`NucleonInterface.three_parts_total_readable`).
- **Charge load.** One switch (`HadronForm.charged_switches`), two coefficients: baryon
  `alpha (D + 1/D)`, meson `alpha (sigma - chi)/chi`. Derive the coefficient.
- **Template.** `hold + switched terms`, checked against each proposed ledger. Then derive what is
  left, one composite at a time, as part of each binding's overhead (one cell is one minimal defect,
  `MesonLines.cell_is_minimal_defect`): the pions (`pion0Footprint`, `pionPlusFootprint`), the kaons
  (`kaon0Footprint`, `kaonPlusFootprint`), the nucleons (`protonFootprint`, `neutronFootprint`, and
  the base's `-1/D`).
- **Kaon test of FC's covering rule.** The rule gives K+ (`u sbar`) no term and K0 (`d sbar`)
  `-pi D`; the proposed ledgers have `+D pi` and `-2 pi/(nu - chi)`. Decide it with the derived kaon
  residuals.
- **Quark rows.** Parts' masses do not enter a hadron's mass (colour rows are ratios only, FC
  `ReadoutScale`). Check that no hadron result uses a quark mass, and remove the `eta`-and-integer
  quark counts from the ledgers once the template replaces them.

## Composites and stability

- `Nucleon` keeps its own `Quark`/`Colour` slot types over the same channels as `Composite`
  (`slotChannel`, `Quark.object`). Fold them into `Composite` if a second user appears.
- One threshold statement for finals that mix catalogue objects and composites (EP `ThresholdStable`
  covers catalogue objects, `Particle.Stable` species), with EP's fermion-parity condition, which
  `Particle.ParticleDecay` does not check.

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

## Dressing (after the weak widths)

- Magnetic moments from the resolved, centre-of-mass-projected carrier, with recoil; the axial and
  pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`), its value
  needs the carrier's size (PMAction).
- The Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the
  colour coupling at cube scale.
