# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

Results are in [OVERVIEW](OVERVIEW.md); the pillar calculations and their log are in
[PILLARS.md](PILLARS.md).

## Occupancy counts

- Hadron ledgers are not built from elementary footprints (`MesonMasses`: not constituents minus a budget); in E8 hadrons are systems of elementary protocols; reconcile in the Hadrons sweep.

- Derive the persistent pion placement that attains the χ-cell lower bound and price its neutral and charged residuals (`MesonMasses.pion0Footprint`, `pionPlusFootprint`).
- Derive why the kaon holds χ cells plus the full σ-direction register and price its neutral and charged residuals (`MesonMasses.kaon0Footprint`, `kaonPlusFootprint`).
- Attach the proved cone to the occupied proton and derive its Map, Toll, Margin and residual charges (`NucleonBase.protonFootprint`). Interface step in place: `NucleonInterface.nucleon_binding_capacity` (the binding holds more than ten lines of its own). Labels and boundary in place: three parts' total triality is readable, one part's is not (`three_parts_total_readable`, `one_part_total_unreadable`); no flux out is admissible (`no_flux_admissible`). Assembled: `nucleon`, `nucleon_persists` (three light records, overhead the cone, labels `0, 1, 2`, no flux out). Open: the light masses of the parts (PMAction TODO, calibration chain), the binding Protocol, and the capacity value (bracketed below by `10 pi`, `nucleon_binding_capacity`; sufficient at `Delta`).
- Attach the proved cone to the occupied neutron and derive its Map, Toll, Margin and boundary charges (`NucleonBase.neutronFootprint`).

## Weak widths and meson emission (first)

In order: the normalization decision comes first because every rate below uses it.

- **One charged-current normalization.** Remove `32/33`
  (`MesonFiniteChannels.pionLifetimeCorrectedSeconds`, `E8Margin.pionMargin` as
  a rate factor) and `DecayInstantiation.sharedFactor` once nothing reads them;
  put the neutron in the same convention; derive the residual emission counts
  for `f_π` and `f_K` (`1890` and `1593` targets). Do not count the dressing,
  running and `δ` twice.
- **Partial, inclusive and total rates.** Complete the physical channel sums
  before predicting total lifetimes. The pion electronic rate still needs
  inclusive radiative matching. Derive the pi-zero branch rates, including
  Dalitz and other open channels, rather than using the measured two-photon
  fraction as an E8 input. Keep the triangle-loop normalization in
  `NeutralPionWidth` identified as supplied until derived.
- **Kaon multibody kinematics and amplitudes.** Give the electron and muon modes
  distinct massive phase spaces in `ParticleChannels`. Derive the form-factor
  normalization and slope, radiative and isospin corrections, and bound-state
  amplitudes for the semileptonic and nonleptonic channels.
- **Neutron low-energy matching.** Derive the axial radiative shift, including the nucleon
  low-energy constants and counterterm. Specify whether the assigned `g_A = 5/4` is a core or a
  fully strong-dressed QCD coupling before adding strong pion-cloud and electromagnetic effects;
  those are distinct corrections. Formalize the full Fermi-factor and outer-radiative integrals
  already evaluated in `tools/neutron_rc_certificate.py`. The published 1.4–2.6% axial-shift
  estimate sets an unknown counterterm contribution to zero; its 871–889 s diagnostic band is not
  a parameter-free E8 lifetime prediction. Do not insert measured `g_A` as the derivation.
  Benchmark: [Cirigliano et al.](https://arxiv.org/pdf/2202.10439).
- **Meson emission and finite radiation.** Derive one emission-space rule for both mesons,
  reusing `EmissionSpace`'s pion cone-plus-survivors construction. Explain from line-carrier
  dynamics why kaon routing uses all nu channels and occupies the pion's surviving exits.
  Compute the charged/isospin and photon-inclusive matching in the same convention as the
  emission overlaps. Do not choose a nearby replacement for the count 1593 by matching data.
  Benchmark conventions: [PDG meson review](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-pseudoscalar-meson-decay-cons.pdf).
- **Tau inclusive hadronic factor.** Derive the inclusive quark-current spectral weight, including
  strong dressing, strange-channel masses, CKM/dressing and short-distance electroweak matching,
  so the tau total lifetime has no supplied branching fraction. The target inferred from `B_e`
  is a falsification test, not a fitted value of `h`.

## Lean organization (from the 2026-11-17 review)

- **Neutron routes.** After the normalization decision, decide whether e8p keeps
  the finite-cube rows as labelled intermediates.
- **Meson-width conventions.** The normalization item above decides which of the
  three overlapping normalizations survives; then keep one module for it.
  Keep the finite-cube instances that PMAtoms uses.

## Nucleon and pion dressing (after the weak widths)

- Recompute the cloud and intrinsic magnetic moments with the finely resolved, centre-of-mass-projected carrier as the source. Include recoil. The axial and pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`); its value needs the carrier's size (PMAction's carrier level and radius certificate).
- Determine the Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the nonperturbative colour coupling at cube scale. Compare the resulting pillar values with `CompositeMasses` and `MesonMasses`. Calculation history and competing premises are in [PILLARS.md](PILLARS.md).


## Six-pillar necessity: execution bridges still open

Each row closes in one of three layers (PMAction TODO, "Execution"): a record (the object's own execution as a six-pillar `PillarNecessity.Model`,
`PMAction.Execution.AdmittedExecution`, `ModeRecord`), an interface between a composite and its
parts (Paper III's three nested rules: overhead within capacity, encoding relative to a reference,
transfer within reserve), or a transition (`PMAction.Execution.TransitionExecution`). The audit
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

## Hadron decays

- Rebuild the pi, K and neutron decays on the same factor registry as the leptons (`PMElementaryParticlesDecay.DecayPremises`), in their own library (PMHadronDecay) after the Hadrons mass sweep.
