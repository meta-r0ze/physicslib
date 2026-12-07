# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

## Connect to the rest of the tower (first)

- **The cell budget.** The meson ledgers (`MesonMasses`, `CompositeMasses`) price `n` cells at
  `α⁻¹` each, reading the six-term `PMSubstrate.Impedance` as one cell's six-pillar budget
  (`cellBudget_pillars`). That reading is old and may be wrong (PMSubstrate TODO). Re-derive the
  meson masses on the footing the nucleon, muon and tau now use: a composite of lines at the
  physical tick (PMAction `Execution.CompositeExecution`; one line holds at most `pi Delta`, about
  135 electron masses, `ModeRecord.single_line_iff`). Cheap test done (`MesonLines`): `α⁻¹ = pi Delta
  + u` with upkeep `u` about `1.947` (`cellBudget_split`, `upkeep_bounds`), so a ledger cell reads as
  one full line plus its upkeep; lines `π⁰` 2, `π⁺` 3, `K⁺` 8, `p`/`n` 14 (`*_lines`). The charged
  mesons need one line more than their ledger cells: their overhead `n u + residual` is paid from
  the binding's own cells, as the nucleon's is; leptons' bindings fit their slack. Open: derive the
  upkeep terms from a line's own pillars (this is the `Impedance` question, PMSubstrate TODO) and
  build the composites. Hint (cheap check, 2026-12-06): the upkeep's Map term is `+chi` (`u = chi -
  1/167 - 2/43 + toll + margin`), while the lepton rows carry `-chi` (FC `RowTemplate`: the
  reference credit of an owned boundary, its two references shared with the vacuum parent,
  `BoundaryCredits`). A colour record has no owned boundary (FC TODO), so it pays its references
  itself: the sign of `chi` is the owned-boundary distinction. Term by term: the upkeep's Margin
  `marginTerm` is exactly FC's `margin P = Delta marginTerm / P` at provision `P = Delta`
  (`CorrectionsIIMargin.margin_formula`); its Toll `chi(RM - sigma)/(N^3 sigma RM)` (about
  `1.2e-5`) has no lepton counterpart (lepton legs are `a/(1 - a)` each, about `7.4e-3`); its
  Protocol `-1/167` and Governor `-chi/Delta` have none either. Open: what provision `Delta` and
  these three terms are for a line.
- **The quark rows.** FC's colour rows (`RowTemplate.row_s`, `row_c`, `row_b`; ratios at one scale,
  `ReadoutScale`) are not used here: the hadron ledgers count quarks as `η` and integers. Reconcile
  the two (the light quarks are FC TODO, d and u).
- **Composite instances.** The nucleon is a `CompositeExecution` (`NucleonInterface`) with its
  whole as an input. Build the pion and kaon the same way (parts, binding, overhead from their own
  update, labels, a record of the whole), and state the nucleon's whole (the proton's persists, the
  neutron's is viable only until its handoff).

## Occupancy counts

- Hadron ledgers are not built from elementary footprints (`MesonMasses`: not constituents minus a budget); in E8 hadrons are systems of elementary protocols; reconcile in the Hadrons sweep.

- Derive the persistent pion placement that attains the χ-cell lower bound and price its neutral and charged residuals (`MesonMasses.pion0Footprint`, `pionPlusFootprint`).
- Derive why the kaon holds χ cells plus the full σ-direction register and price its neutral and charged residuals (`MesonMasses.kaon0Footprint`, `kaonPlusFootprint`).
- Attach the proved cone to the occupied proton and derive its Map, Toll, Margin and residual charges (`NucleonBase.protonFootprint`). Interface step in place: `NucleonInterface.nucleon_binding_capacity` (the binding holds more than ten lines of its own). Labels and boundary in place: three parts' total triality is readable, one part's is not (`three_parts_total_readable`, `one_part_total_unreadable`); no flux out is admissible (`no_flux_admissible`). Assembled: `nucleon`, `nucleon_persists` (three light records, overhead the cone, labels `0, 1, 2`, no flux out). Open: the light masses of the parts (PMAction TODO, calibration chain), the binding Protocol, and the capacity value (bracketed below by `10 pi`, `nucleon_binding_capacity`; sufficient at `Delta`).
- Attach the proved cone to the occupied neutron and derive its Map, Toll, Margin and boundary charges (`NucleonBase.neutronFootprint`).

## Nucleon and pion dressing (after the weak widths)

- Recompute the cloud and intrinsic magnetic moments with the finely resolved, centre-of-mass-projected carrier as the source. Include recoil. The axial and pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`); its value needs the carrier's size (PMAction's carrier level and radius certificate).
- Determine the Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the nonperturbative colour coupling at cube scale. Compare the resulting pillar values with `CompositeMasses` and `MesonMasses`. Calculation history and competing premises are in git history (`PILLARS.md`).


## Six-pillar necessity: execution bridges still open

Each row closes in one of three layers (PMAction TODO, "Execution"): a record (the object's own execution as a six-pillar `PillarNecessity.Model`,
`PMAction.Execution.AdmittedExecution`, `ModeRecord`), an interface between a composite and its
parts (Paper III's three nested rules: overhead within capacity, encoding relative to a reference,
transfer within reserve), or a transition (`PMAction.Execution.TransitionExecution`, `CompositeTransition`). The audit
found no complete instance in the modules below. These are missing mechanisms to derive, not
additional premises or changes to numerical values.

Layers: `MesonMasses`, `CompositeMasses` and `Occupancy` are composites (interface: the binding's overhead is the colour flux; its relative encoding is the colour singlet, KA `ColourMap.pair_readout_invariant`; the boundary transfer is colour reflected); `TollGovernor` is a record's Toll and Governor.

| System | Existing object | Open mechanism |
| --- | --- | --- |
| `MesonMasses` | `cellBudget_pillars`, meson footprints and residual ledgers. | Capacity: no resource balance trajectory. A mass decomposition does not provide metric Margin, reference-repair Map, Protocol reading, duration-floor Toll or feedback Governor. |
| `TollGovernor` | `emissionWeight_eq_toll`, emission boundary and uniform cycle credit; `cellBudget_pillars`. | Toll: boundary probability/weight is not a uniform elapsed-time floor. Governor: cycle credit is not a bounded-feedback recurrence. Resource balance, metric Margin, corrected-record Map and Protocol reading remain to be identified. |
| `CompositeMasses` | Nucleon/meson scalar ledgers and certified enclosures. | Map: no corrected identity record; Margin: no robust viable boundary. Capacity, Protocol, Toll and Governor have no combined lifetime execution in this ledger. |
| `Occupancy` | `minOccupancy_le`: arbitrary supplied persistence predicate P; colour-neutral cohort lower bound. | Capacity: a placement cardinality is not an intake/demand evolution. Derive P from dynamics with Margin, reference-repair Map, Protocol reading, duration-floor Toll and feedback Governor before using six_necessary. |

- Derive the physical line-carrier occupation and execution underlying `StrangeCarrier`'s use of PMConstants `CarrierDirectionRegister`; the whole-register cardinality alone does not identify a mass or a refresh duty.
