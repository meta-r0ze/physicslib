# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

## Connect to the rest of the tower (first)

- **The cell budget's residuals.** One cell is one minimal defect (`MesonLines.cell_is_minimal_defect`:
  Capacity one line's largest booking per cycle, upkeep the defect's other five terms). The meson
  ledgers' residuals (`MesonMasses`, `CompositeMasses`) are not yet derived from the composite: derive
  each residual as part of its binding's overhead.
- **The quark rows.** FC's colour rows (`RowTemplate.row_s`, `row_c`, `row_b`, `row_u`; ratios at one
  scale, `ReadoutScale`) are not used here: the hadron ledgers count quarks as `η` and integers.
  Reconcile the two. First link found: FC `LightPair` (candidate u + d = `2 pi chi`, FLAG ms/mud to
  0.1 sigma) and the nucleon base's unexplained `-pi D` are the same `2 pi chi`; the pion ledger has
  no pi term and the kaons have `+D pi` (K+) and `-chi pi/(nu - chi)` (K0), so the meson ledgers do
  not yet show the same pattern. Nucleon: linked (`NucleonBase.base_residual_pair_covering`,
  `residual_is_pair_run`: the `ud` pair runs every boundary stream; FC rule: the runner includes, the
  owner saves). Pion: the `q qbar` covers have opposite orientation and cancel
  (FC `LightPair.conjugate_covers_cancel`), so no term, as its ledger has none. Kaons: the rule gives
  K+ no term and K0 `-pi D`; the ledgers have `+D pi` and `-chi pi/(nu - chi) = -pi/7`. They do not
  match: re-derive the kaon residuals, or find what the rule misses for a moving antiquark.
  Pattern (2026-12-08, a hint, not evidence): the `2 pi chi`-sized terms are N `-4 pi`, K0 `0`,
  K+ `+4 pi`, pion `0`. The rule's differences hold (K+ - K0 = `+4 pi`: u cannot close, d can), but
  both kaons sit `+4 pi` above it. One extra term, `+2 pi chi` per strange antiquark, fits all four;
  it has no mechanism, and it would put a part's inclusion in the composite's ledger, which the
  nucleon does not do. Two features for four numbers: do not adopt. The meson residuals are the
  paper's proposed ledgers (`CompositeMasses`, status `M`), so derive them from the composite first.
  K0's `-2 pi/(nu - chi)` is a separate term.
- **Composite instances.** In place: the nucleon (`NucleonInterface`), `π⁺` and `K⁺`
  (`MesonLines.pionPlus_binding_holds`, `kaonPlus_binding_holds`: full lines plus one binding line),
  `π⁰` (`pion0_binding_holds`: two lines not full, binding paid from their slack).
  Open: the mesons' binding Protocol and
  labels. The nucleon's whole is PMAction `Execution.HandoffUpdate`: the proton's is `closed`
  (`closed_persists`), the neutron's `ofWidth` with its beta width (`ofWidth_survival`).

## Occupancy counts

- Thresholds with coloured finals: stability of the composites (the proton) over colour-singlet
  finals, the hadronic part of EP's threshold (`CatalogueVertices.negative_threshold` covers
  colour-singlet finals of the elementary catalogue).

- Hadron ledgers are not built from elementary footprints (`MesonMasses`: not constituents minus a budget); in E8 hadrons are systems of elementary protocols; reconcile in the Hadrons sweep.

- Derive the persistent pion placement that attains the χ-cell lower bound and price its neutral and charged residuals (`MesonMasses.pion0Footprint`, `pionPlusFootprint`).
- Derive why the kaon holds χ cells plus the full σ-direction register and price its neutral and charged residuals (`MesonMasses.kaon0Footprint`, `kaonPlusFootprint`).
- Attach the proved cone to the occupied proton and derive its Map, Toll, Margin and residual charges (`NucleonBase.protonFootprint`). The base residual `-pi D` is `-2 pi chi` (`base_residual_pair_covering`): the nucleon saves its sphere's covering and its one `ud` pair, which runs every boundary stream, holds it (FC `LightPair.pair_runs_closure`, `NucleonBase.residual_is_pair_run`, `DynamicalPricing`). In place: `CorrectionsII.SplitPricing` and `LightPair.pair_split`, `two_spin_half_covers`. To prove: the nucleon's `CompositeExecution` satisfies `SplitPricing` (its interface owns the path, its light pair covers). The `-1/D` is still open. Interface step in place: `NucleonInterface.nucleon_binding_capacity` (the binding holds more than ten lines of its own). Labels and boundary in place: three parts' total triality is readable, one part's is not (`three_parts_total_readable`, `one_part_total_unreadable`); no flux out is admissible (`no_flux_admissible`). Assembled: `nucleon`, `nucleon_persists` (three light records, overhead the cone, labels `0, 1, 2`, no flux out). Open: the light masses of the parts (PMAction TODO, calibration chain), the binding Protocol, and the capacity value (bracketed below by `10 pi`, `nucleon_binding_capacity`; sufficient at `Delta`).
- Attach the proved cone to the occupied neutron and derive its Map, Toll, Margin and boundary charges (`NucleonBase.neutronFootprint`).

## Nucleon and pion dressing (after the weak widths)

- Recompute the cloud and intrinsic magnetic moments with the finely resolved, centre-of-mass-projected carrier as the source. Include recoil. The axial and pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`); its value needs the carrier's size (PMAction's carrier level and radius certificate).
- Determine the Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the nonperturbative colour coupling at cube scale. Compare the resulting pillar values with `CompositeMasses` and `MesonMasses`. Calculation history and competing premises are in git history (`PILLARS.md`).


## Six-pillar necessity: execution bridges still open

Each row closes in one of three layers (PMAction OVERVIEW, "Execution"): a record (the object's own execution as a six-pillar `PillarNecessity.Model`,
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
