# PMHadrons — overview of checked results

The map of what the composite level of the E8 substrate proves: the hadrons as persisting
composites, their masses, occupancy and interfaces. Their decays are in
[`PMHadronsDecay`](../PMHadronsDecay/OVERVIEW.md). Open work is in [`TODO.md`](TODO.md); build
instructions are in [`README.md`](README.md).

Downstream code (`PMHadronsDecay`, `PMAtoms`, `e8p`) imports `PMHadrons.Values`: nucleon and
meson masses, the proton radius, the Toll/Governor emission names, and the Λ template and core
moments `lambdaCore`, `omegaCore`.

## Three ways to read a hadron (start here)

A hadron is a composite. It has parts that carry colour and a whole that carries none. One
coloured part alone does not persist (EP `ColourConfinement`); three parts `rgb`, or a part and its
conjugate, give a whole with zero colour weight, and that whole can persist. Read it three ways.
Each is correct; each shows different variables.

| Lens | What it says | What it gives | Where |
| --- | --- | --- | --- |
| **1. The parts combined** | A composite is a list of catalogue records (quarks). Labels (charge, baryon, lepton) add. Each part covers time orientations: a light quark at rest covers the orientations it closes, a conjugate covers with `−1`, a moving (strange) part covers both along its line. The parts' masses do **not** add: a colour count has no value of its own, only ratios persist (FC `ReadoutScale`). | The switches: `Closes` (baryons yes, mesons no), `Charged`, the line-part count `ℓ` | `Composite`, `HadronForm` |
| **2. A new system** | The whole has its own record, hold and interface (`CompositeExecution`). A closed composite owns a boundary, so it holds an area: the one-cycle causal cone, `Δ² = 1849` events. An open one holds lines: `χ` cells plus `σ` per line part, each cell a full six-pillar budget `α⁻¹`. A closed composite is the same state under orientation reversal, so a line part inside it costs `σ/2`. The whole pays all six pillars. | The mass template: hold plus covering (nucleon `Δ² − πD`, pion `χα⁻¹`, kaon `(χ+σ)α⁻¹`, Λ `Δ² + (σ/2)α⁻¹ − πD`) | `HadronForm`, `NucleonBase`, `MesonMasses` |
| **3. The same substrate** | Nothing new is added. The parts are the E8 domain-wall carrier confined to the smallest persisting cube (`3³`, hard wall by persistence). One ground mode sets its energy, size and spin fraction (`⟨Σ_z⟩ = 0.826`). The pion is the same field leaving through the axial current (the on-site spin). | The dynamics: `g_A` (carrier plus pion cloud, `1.2843`), the spin–spin terms, the radius | PMAction `ConfinedCarrier`, `ConfinedAxialCurrent`; `SpinFlavor`; PMHadronsDecay `PionCloud` |

**Mass = parts' share + the whole's six pillars.** The hold is what the parts occupy (for a meson,
literally `n` cells each paying the six-pillar budget). The rest (`HadronRest`) is the whole's own
pillar charges. Today the rests are the paper's proposed closed forms (status `M`); deriving them
means one pillar term per slot for the whole, each switched by a fact about the composite.

**Key variables.** Substrate `D, Δ, σ, χ, ν` and `α⁻¹`, Toll, Margin (derived). Switches `Closes`,
`Charged`, `ℓ` (read from the parts). Carrier: cube edge `3` (derived), `E₀`, `⟨Σ_z⟩`, rms
(numerical), spacing `a = 0.692` fm (from `r_p`, a stated reading). Cloud: `f_π = v/1890`, `m_π`.
Open: N–Δ (in the Δ's own core; colour and the pion cloud price at most about 120 MeV), the common colour read
scale `μ*` (about `2.5` GeV), and the six rests.

## Place in the tower

A composite is a cohort of elementary carriers (`PMElementaryParticles`) that persists together
as a new system on the substrate. Its **mass is the occupancy cost**: the mesons are a whole
number of substrate cells, each cell paying the six-pillar budget `α⁻¹`, plus a short residual
(`n·α⁻¹ + residual`); the nucleons are a `Δ²` base minus pillar costs. Its **decays are
rearrangements** of that cohort, priced by the same pillars. The nucleons are the template: the
nucleus ledger (`PMAtoms.LinkWeights`) reuses their `πD` and `σ/2` terms.

The mass is not "constituents minus a binding budget": the parts' masses do not enter (colour rows
are read only as ratios, FC `ReadoutScale`; a lone colour record is never read), so the mass is set
by the composite's own hold (`HadronForm.template`), not by the constituent list.

The **occupancy** is the least number of cells a *persistent* placement holds (`Occupancy`):
every persistent placement holds at least `n`, and a placement below `n` has nowhere to stand and
rearranges (`minOccupancy_le`, `not_persistent_of_card_lt`). A colour-neutral composite needs at
least two carriers, hence at least `χ = 2` cells (`occupancy_ge_two_of_colourNeutral`, on
`Composite.ColourNeutral`: equal colour counts, so baryons and mesons both qualify).

A meson holds `χ + σ·ℓ` whole cells. This is the Map base `χ` plus the Protocol direction
count `σ` per line-tier carrier (`StrangeCarrier`). A nucleon holds the `Δ²` clock events of
the causal cone at unit price (`NucleonBase`). The persistence predicate and the premise
"a line-tier carrier spans the `σ` directions" remain inputs.

Standard-Model names (proton, neutron, pion, kaon) are **comparison labels** throughout this
file; a measured value or a `σ` in a column is a comparison, not an input.

Shared units and couplings (`me`, `ħc`, `α`, `α⁻¹`, their bounds, `G_F` in `m_e⁻²`) live in
`PMElementaryParticles.SharedUnits` and are re-exported here by `CompositeMasses`.

## Mass-formula pillar audit

The charged leptons are no longer in this table: their masses are FC's Tier Ladder rows, each a sum
of pillar terms (`PMFermionConstants.RowTemplate`), and their records are FC `RowRecord` (the
electron one line, the muon and tau composites of lines).

| particle | formula terms | TOL/MAR counted? | all six pillars? |
| --- | --- | --- | --- |
| proton | `Δ², πD, 1/D, α(D+1/D), Toll, Margin` | yes | **yes** |
| neutron | same + `σ/2` | yes | **yes** |
| π⁰, π⁺ | `χ·α⁻¹` + residual `−σχ + 1/(ν−χ) (+ σ + D − α(σ−χ)/χ)` | yes, `χ` times via `α⁻¹` | **yes** (`pion0_cells`, `pionPlus_cells`) |
| K⁰, K⁺ | `(σ+χ)·α⁻¹` + residual `−σ + Dσ − 2π/(ν−χ)` / `−σ + Dπ − 1/√2 − α(σ−χ)/χ` | yes, `σ+χ` times via `α⁻¹` | **yes** (`kaon0_cells`, `kaonPlus_cells`) |

Status: every row above is a proposed ledger (`M`). The decomposition into cell budgets and the
pillar identities are proved; the residual terms are not derived (TODO §1).

The meson rows read one cell as one minimal defect: `α⁻¹ = Z_geo` is a minimal defect's cost per
cycle, derived in PMSubstrate (OVERVIEW, "Six terms"), its Capacity the saturated causal boundary
`pi Delta`, a full line at the physical tick (`MesonLines.cellBudget_split`).

`α⁻¹` is, by definition, one substrate cell's six-pillar budget
(`PMSubstrate.impedance`; `MesonMasses.geometricIndex_pillars`): a cell "has all six components"
because its cost is the sum of all six pillar terms. Its Toll and Margin terms are exactly the
nucleons' canonical Toll and Margin (`PMSubstrate.tollTerm baseline`,
`PMSubstrate.marginTerm baseline`). So **the nucleons and
the mesons all carry the six pillars including TOL/MAR**, in two forms: the nucleons as a `Δ²`
base minus pillar costs, the mesons as `n` whole cell budgets plus a residual. The **occupancy**
`n` is read from the parts (`HadronForm`: `χ + σℓ` for an open composite); the residuals are the
model inputs under study. Lepton and quark rows are FC's (`RowTemplate`).


## Occupancy footprints

See the [whole-count occupancy table](../PMSubstrate/OVERVIEW.md#occupancy-footprints) for the counts, residuals and their shares.

## General form (proposal, 2026-12-08)

The hadron masses should follow one template, as FC's rows do (`RowTemplate`): a hold plus terms
switched on by facts about the parts. The facts come from the composite (`Composite`), so the
template is checkable by `decide`.

**Parts' masses do not enter.** Colour rows are read only as ratios (FC `ReadoutScale`) and a lone
colour record is never read (EP `ColourConfinement`). So a composite's mass is its own hold, and its
parts enter only through structural facts. No hadron result uses a quark mass.

| composite | Closes | Charged | lineParts | `unit` | `tollLegs` | `marginShare` | `chargeLoad` | `other` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p | yes | yes | 0 | `−1/D` | `σ` | `−1/χ` | `−(D+1/D)` | 0 |
| n | yes | no | 0 | `−1/D` | `σ−χ` | `−1` | 0 | `σ/2` |
| π⁺ | no | yes | 0 | 0 | 0 | 0 | `−(σ−χ)/χ` | `−σχ + 1/(ν−χ) + σ + D` |
| π⁰ | no | no | 0 | 0 | 0 | 0 | 0 | `−σχ + 1/(ν−χ)` |
| K⁺ | no | yes | 1 | 0 | 0 | 0 | `−(σ−χ)/χ` | `−σ + Dπ − 1/√2` |
| K⁰ | no | no | 1 | 0 | 0 | 0 | 0 | `−σ + Dσ − 2π/(ν−χ)` |

The `Rest` fields are canonical: `Rest.value = unit + tollLegs·Toll + marginShare·Margin +
chargeLoad·α + other`, with the substrate's `tollTerm baseline` and `marginTerm baseline`
(`HadronRest`). No separate `Z_TOL`/`Z_MAR` definitions remain.

What holds across all six proposed ledgers:

* **closure decides the hold.** A part at rest covers its closing time orientations, a moving part
  its whole line, a conjugate with the opposite sign (`HadronForm.cover`). Exactly the baryons close
  (all parts one sign); exactly the baryons hold the `Δ²` cone and carry `-πD`; the mesons (a part
  and a conjugate) stay open and hold `χ + σℓ` cells;
* **the charge load** is present exactly when the composite is charged (its coefficient differs
  between baryon and meson).

In Lean: `HadronForm.template` (hold plus covering) with every proposed ledger written as
`template x + (rest x).value` (`*_template`), where `HadronRest` gives the six canonical rests in the
table. `HadronForm.neutron_minus_proton` is the first derived composite pair. The hold's dimension
comes from FC's support rule on the composite's own instance (`ClosedHold`): a closed composite holds
an area, the one-cycle cone of `Δ²` events (`closed_hold_card`); an open one holds lines (cells).

### Lambda: template versus rest

The exported Lambda value is a hold-plus-covering template. Common spin cancellation
in Lambda minus N does not set the reference, boundary and binding terms to zero.
`SpinFlip.lambda_template_rest` proves that the existing nucleon-referenced spin account
retains the mean nucleon rest; `lambda_rest_systems` separates those rows. The extra
contribution is between `0.50309` and `0.50312` MeV (`lambda_inherited_rest_mev`).
This inheritance is a comparison of supplied accounts, not a Lambda-specific interface
derivation. `tools/diagnostics/lambda_rest.py` compares the certified enclosures with
the external reference. The Lambda rest remains open; the public template is unchanged.

## Modules

### Composites, masses and interfaces

| Module | Checked result | Model inputs (E8 choices not yet derived) |
| --- | --- | --- |
| `Nucleon` | three colour-axis protocols (`slotChannel`); `ChargeProtocols.Q` on the actual channel equals the quark charge (`Q_slotChannel`, `charge_eq_channels`); three colour axes give `B=1` (`baryon_from_three_colours`); proton `uud` `Q=+1`, neutron `udd` `Q=0`, spin `2`, isospin gap `1` | spin-1/2, one protocol per colour axis |
| `Composite` | a composite is a list of EP catalogue objects (`Composite`); labels are sums of `Catalogue.labels` (`electric`, `baryon`, `lepton`); `ColourNeutral` (equal colour counts); `proton`, `neutron`, `pionPlus`, `pion0`, `kaonPlus`, `kaon0` with their labels and colour neutrality (`*_labels`, `*_neutral`, by `decide`). `Nucleon.toComposite`, `labels_eq_composite`; `Particle.Species.constituents` |  |
| `HadronForm` | the template's switches read from the composite: `lineParts`, `Charged` (`charged_switches`), `Closes` (`cover`, `netCover`; `proton_closes`, `neutron_closes`, `pion0_open`, `pionPlus_open`, `kaonPlus_open`, `kaon0_open`); `template` = `hold` (closed: `Δ²` cone + `σℓ/2` cells, open: `χ + σℓ/2` cells) + `covering` (closed: `-πD`); one line-part rule for both, `lineCost` = `σℓ/2` cells (`open_hold_eq`, `closed_hold_eq`); an open composite's holding of its orientation is its spin pattern, priced once by `SpinFlip`, so the kaons' other `σ/2` cells are the strange step `strangeStep` (`kaonPlus_template`, `kaon0_template`; the paper's orbit-one `σℓ` gave φ `+7%`, this gives `−0.14%`); `lambda0` (`uds`) closes, its template `Δ² + (σ/2)α⁻¹ − πD` is `1113.4788` MeV against `1115.683` (`lambda0_template_mev`, template only; Lambda rest open); every proposed ledger = template + `HadronRest` value (`*_template`), six canonical rests, and `neutron_minus_proton`; `coverReturns`, `coverReturns_card` (the orientation orbit is the number of valid returns under `StateIdentity`: 2 closed, 1 open); `coverBinding` (closed: one stream marker per cover, FC's covering rule; open: no marker), `coverBinding_coherent`, `heldReading`, `heldReading_held`, `heldReading_forced` (closed: every held reading is constant), `stream_cover_returns`, `closed_cover_returns` (the closed count 2 comes from the coherent binding, not from a chosen reading) | The rests are named. Boundary regulation remains open. |
| `MagneticShare` | the moments with each part read at its share of the whole: `magSigma` (`Q σ_z`), `magnetic_counts` (`⟨ΣQσ_z⟩` = `72`, `−48` on norm `72`: `1`, `−2/3`), `magnetic_ratio` (`−2/3`), `part_share` (`M/3`, from `PersistenceMechanics.CapacityPartitioning.symmetric_share`), `coreMoment_proton = 3`, `coreMoment_neutron = −2 m_p/m_n`; Ω⁻: `omegaCore = 3·lambdaCore`, `−1.9225`, measured `−2.02` | an external probe reads each part at the whole's share (Impedance row) |
| `NucleonLedger` | `hold` is the held cone (`hold_eq_held`, `hold_eq_sq`). `reference` is the singlet share (`reference_eq_share`). `covering` is the pair covering saved (`covering_eq_pair`). `pairEntry` includes it and `wholeEntry` saves it (`nucleon_split`, `covering_is_whole_saving`). `nucleon_split_booking` proves both nets and the merged split booking. The dynamical parts remain free. `ledger_proton` and `ledger_neutron` recover `CompositeMasses`. Only `boundary` and `binding` differ between them (`neutron_minus_proton_systems`). `nucleonBinding_eq` gives the binding overhead per tick. It is positive and below `1/100` (`nucleonBinding_pos`, `nucleonBinding_lt`). The eleven binding lines carry the cone phase, not this overhead. `deltaLedger` is the same ledger with spin occupation `9` lines (`deltaLedger_eq`, `deltaLedger_proton`, `deltaLedger_bounds`), so Δ⁺/Δ⁰ read the proton/neutron boundary rows; the boundary row as content and electromagnetism: `neutron_boundary_split` (`σ/2 = D − (σ−χ)/χ`), `boundary_split`, `pionSelfEnergyCount_eq` (`σ + D = 9`) | The boundary and binding mechanisms remain named. |
| `ClosedHold` | the composite's own support-rule instance: `regulates x` (boundary if `Closes x`, configuration if not) satisfies FC `SupportRule` and `MinimalHeld` (`regulates_support`, `regulates_minimal`), so a closed composite holds dimension 2 and an open one dimension 1 (`closes_holds_area`, `open_holds_line'`, `nucleons_hold_area`, `mesons_hold_line`); the dimension-2 region of one cycle is FC's tier-2 held area cone with `Δ²` events (`closed_hold_card`) | a closed composite regulates its boundary coordinates (reading of `no_flux_admissible`) |
| `EventPassages` | an event on a coloured constituent moves two records (its own and the composite that owns it; `coloured_not_alone`, `owner_is_other`, `coloured_two`), a colourless one moves one (`colourless_one`, `lepton_one`); `eventPassages_eq_passages` is PMFlavor's `ConductionRule.passages` ; `event_probability`, `coloured_event_probability` (Closure: one weight per crossing, independent crossings give `G^n`) | the top (no owner) as a test |
| `CompositeMasses` | the six proposed ledgers (p, n, π⁰, π⁺, K⁰, K⁺) with `m_e` and MeV enclosures, and the proton radius, compared with CODATA 2022 / PDG |  |
| `MesonMasses` | `α⁻¹` = one cell's six-pillar budget (`geometricIndex_pillars`; canonical Toll/Margin); every meson = `n·α⁻¹ + rest` (`*_cells`), with the rest from `HadronRest`; the masses (π⁺ included) are defined in `CompositeMasses` | cell counts `n = χ, σ+χ`; rest terms |
| `Occupancy` | minimum-room principle (`minOccupancy_le`, `not_persistent_of_card_lt`); colour neutrality ⇒ ≥ `χ = 2` carriers (`two_le_length_of_colourNeutral`, `occupancy_ge_two_of_colourNeutral`); derived-or-tied (`tied_minimal_of_moved`) | the persistence predicate; the kaon's extra `σ` |
| `StrangeCarrier` | the kaon's extra `σ` identified as the **Protocol** interaction-direction / embedding-address count: `lineFootprint_eq` (a line carrier holds `σ` addresses), `lineFootprint_compl` (`residual_card`), `occupied_add_residual` (`σ + (R_M−σ) = R_M`), `residual_eq` (`R_M−σ = 167`), the canonical PMConstants **direction register** (`CarrierDirectionRegister.directionRegister`, `directionRegister_card`, `line_register_card`), `mesonOccupancy` / `mesonOccupancy_eq_register` (`pion_occupancy = χ`, `kaon_occupancy = χ+σ`); the meson masses as template + rest are `HadronForm`'s (`open_hold_eq`) | — (dir register: a line carrier holds the whole `σ` direction register, as a boundary holds its orientations) |
| `NucleonBase` | the nucleon base `Δ²` charges the causal cone as whole events: `causalCone_eq_sq` (`causal_cone_card`), `causalCone_eq = 1849`, `base_eq_causalCone`, `proton_eq_causalCone`; the residual's `πD` is the covering its `ud` pair runs, `2πχ` (`base_residual_pair_covering`, `residual_is_pair_run`; FC `LightPair`) | — (a pillar count, derived) |
| `SingletReference` | the nucleon's `−1/D` is the Map share of its colour reference: an allocation no row permutation changes gives each of `N` rows `v/N` (`PersistenceMechanics.CapacityPartitioning.symmetric_share`); one reference cell costs one event (`cell_cost`); counted once over the `D` colour rows (FC `SectorMap.shared_once`) each row's share is `1/D`, and A's row carries `−1/D = HadronRest.inverseD` (`singlet_reference_share`, `base_eq_share`) | A's ledger books one row of B's grid (reading of FC `ColourLocalization`) |
| `NucleonInterface` | the nucleon as a `PersistenceMechanics.Execution.CompositeExecution`: its cone is a phase of `Delta` per tick (`nucleon_phase`); with one line per part, a persisting nucleon's binding has capacity above `10 pi` (`nucleon_binding_capacity`): the binding holds its own lines, so the occupancy, not the constituents, sets the mass; three parts' total colour triality is readable, one part's is not (`three_parts_total_readable`, `one_part_total_unreadable`); no flux out is admissible (`no_flux_admissible`); charge and baryon number are absolute labels, sums of the parts' channel eigenvalues (`nucleon_labels`); the persisting proton's electric flux has no floor (`proton_flux_no_floor`); assembled from three light records with `nucleon_persists` | readings: overhead = the cone; one line per part; labels in `ZMod 3` |
| `AxialCount` | `g_A` step 1, the nucleon's spin-flip count on the 64 three-carrier states: vector `1` (`vector_count`), axial `5/3` (`axial_count`, `axial_ratio`), `5/3 = σ/(σ−χ)` (`axial_ratio_eq_invariants`); the measured `1.2754` is `0.765` of it | step 2, the reduction from confined motion |
| `SpinFlavor` | the SU(6) spin-flavor algebra on three quarks with literal vectors: `sumG2` (`ΣG²`), `sumG2_proton = 57/16`, `sumG2_delta = 33/16`, `neutron_margin_pos`, `pion_margin_pos`; the double-commutator checks are in `tools/slow/SpinFlavorDC.lean` (outside the build) | — |
| `SpinFlip` | the light hadron spectrum from the pair spin price (PMAction `PairSubRecord.unitPrice`: one line `πΔ` per colour state over four per `σᵢ·σⱼ` unit, `3/4` in a baryon, `9/4` in a meson, signed: spin-0 pairs credited; each part scaled by `r = m_l/m_s`, `strangeRatio`; `strangeStep = (σ/2)α⁻¹`): baryons from the nucleon (`lambda_eq`, `sigma_eq`, `xi_eq`, `delta_eq`, `sigmaStar_eq`, `xiStar_eq`, `omega_eq`; `0.1–1.4%`), mesons from the pion (`rho_eq`, `kaon_eq`, `kstar_eq`, `phi_eq`; `0.1–3.1%`); `lambda_template_rest`, `lambda_rest_systems`, `lambda_from_nucleon_mev`,
  `lambda_inherited_rest_mev` compare the existing Lambda spin account with its template and retain
  the mean nucleon rest without deriving Lambda's own interface; steps `sigmaQ_minus_lambdaQ` 3 lines (`Σ_b − Λ_b` `+0.3%`), `delta_minus_nucleon` `9/2`, `sigma_minus_lambda`, `sigmaStar_minus_sigma`, `xiStar_minus_xi`, `kstar_minus_kaon` `9r` (`+0.1%`), `rho_minus_pion` 9 (`tools/pair_spin_flip.py`; no fitted input) | two readings: full lines give one line per held state; the pair holds its orientation on every colour state exchange allows. `PairSubRecord.held_states_need_levels` derives the line count from encoding (`meson_needs_nine`, `baryon_needs_three`), while `singlet_pair_contact` leaves one state as a contact share |
| `MesonLines` | hadrons as lines at the physical tick: `π⁰` 2, `π⁺` 3, `K⁺` 8, `p`/`n` 14 lines (`*_lines`); a cell budget is a full line plus its upkeep, `α⁻¹ = pi Delta + u`, `1.947 < u < 1.948` (`cellBudget_split`, `upkeep_bounds`); `π⁺`, `K⁺` are full lines plus one binding line, `π⁰` two lines whose binding fits their slack (`*_binding_holds`) | one ledger cell is one line |
| `TollGovernor` | the two transition pillars at the composite level: **Toll** is the emission boundary (`TollBoundaryWitness`/`tollBoundaryEvent`; `emissionBoundary_card = 334`, `emissionWeight = tollTerm` via `uniform_toll`, non-aliasing `167/172` `emission_nonaliasing`, self-aliasing `σ/R_M` `emission_self_aliasing`); **Governor** is cycle persistence (`governorPerSlot` = `χ/Δ = 2/43`, `governorCycleTotal` = `χ`, `governor_restricts`); both are in every cell's cost (`MesonMasses.geometricIndex_pillars`) | the composite configuration still needed for the absolute emission amplitude |
| `Particle` | `Species` with certified masses and `Q/B/L` from their catalogue constituents (`constituents`); `ParticleDecay` = conserved numbers + lighter products; **`proton_stable`** (baryon number forbids a lighter channel), `neutrino_stable`/`antineutrino_stable` (massless ledger; no lighter channel); allowed `neutron_beta`, `muon_decay`, `pionPlus_decay`, `tau_decay` | certified PM-5 mass enclosures; tree-level channels |
| `ColemanGlashow` | `coleman_glashow`: for any one-body terms and pair terms over a baryon's three quarks, `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` exactly; the relation tests only non-pairwise terms; `decuplet_third_difference`: `Δ⁻ − 3Δ⁰ + 3Δ⁺ − Δ⁺⁺ = 0` for the same rules | — |
| `ChannelClass` | a decay channel's class from labels: weak (a neutrino, or the net quark flavor changes, `flavorKept`), strong (flavor kept, all hadrons), electromagnetic (flavor kept, some product not a hadron); `pion0_ee_em`, `pionPlus_munu_weak`, `neutron_beta_weak`, `kaonPlus_pipi_weak` (each also `ParticleDecay`: `pion0_ee_allowed`, `kaonPlus_pipi_allowed`); fastest class: π⁰ electromagnetic (`pion0_fastest`), π⁺, K⁺, K⁰, n and μ weak (`pionPlus_fastest`, `kaonPlus_fastest`, `kaon0_fastest`, `neutron_fastest`, `muon_fastest`); a charged-lepton generation change is weak (`leptonGenKept`, `muon_egamma_weak`) | the Δ is not a `Species`; the photon is not a `Species` (π⁰ → γγ is read through π⁰ → e⁺e⁻) |
| `StrongDressing` | `h_bounds`: strong dressing of the massless quark-pair rate at the tau mass, `1.207 < h < 1.226`, from the E8 `α_s(M_Z)`, E8 tree `M_Z`, E8 `α`, the E8 colour rows and the FOPT four-loop series (`rtauCoeff`) | fifth-order coefficient `c5 ∈ [0, 566]` and common colour read scale `μ* ∈ [m_τ, bottomRow]` |

## The composite as three nested systems

A hadron is a `PersistenceMechanics.Execution.CompositeExecution` (`NucleonInterface.nucleon`): parts, an
interface, and a record of the whole. The interface obeys Paper III's three nested rules
(`PersistenceMechanics.CapacityPartitioning`, `ReversibleEncoding`, `ImpedanceMatching`), the same
rules FC's subsystems and the muon and hydrogen composites use. The whole is a persisting object, so
it pays six pillars of its own (`CompositeExecution.whole_pillars`). Each mass term belongs to one of
the three systems; the whole's record carries persistence, not mass. The binding is most of the
nucleon: its interface overhead (the cone's phase `Δ` per tick) needs 11 lines of the binding's own
besides the 3 part lines (KA `LineCount`: interaction is the binding, priced as the interface
overhead).

**Nucleon** (`m_p = Δ² − πD − 1/D + σ·Toll − Margin/χ − α(D + 1/D)`):

| System (interface field) | Pillar | Term | Status |
| --- | --- | --- | --- |
| 1. Capacity Partitioning (`overhead`, `capacity`) | Capacity | hold `Δ²`: the one-cycle area cone (closed composite): 3 part lines + 11 lines of the binding's own (`MesonLines.nucleon_binding_lines`) | derived (`ClosedHold`, `NucleonBase`) |
| | Toll, Margin | the binding's overhead: `σ·Toll` legs (neutron `(σ−χ)·Toll`), `−Margin/χ` (neutron `−Margin`), as the muon's binding overhead is its row's Toll and Margin (FC `RowRecord.muonBinding_eq`) | proposed |
| | Capacity | line parts `σℓ/2` cells (Λ: `+(σ/2)α⁻¹`) | rule in place (`HadronForm.lineCost`) |
| 2. Reversible Encoding (`label`, `ref`) | Map | reference `−1/D`: one colour reference cell over `D` rows | derived (`SingletReference`, one named reading) |
| | Protocol | covering `−πD = −2πχ`: the binding Protocol's saving, two covers of the owned boundary (the muon's binding saves one, `−πχ`, FC `RowRecord`) | derived (`NucleonBase.base_residual_pair_covering`) |
| 3. Impedance Matching (`incident`, `source`, `load`) | — | colour: no flux out, no term | derived (`no_flux_admissible`) |
| | — | electric: proton charge load `−α(D + 1/D)` | placed, coefficient open |
| | — | neutron `+σ/2` | probably the neutral case of the same row (open) |
| | — | external probe (magnetic moment): read at the whole's interface, each part's inertia `M/3` | core in Lean (`MagneticShare`, one named reading); cloud in the tool |
| The whole's record (`whole`) | all six | no mass term: persistence (the proton's `HandoffUpdate.closed`); Margin fails for every unstable composite (below); Governor per slot `χ/Δ` (`TollGovernor`), with no mass term because the nucleon's branches close (FC's template prices Governor only for a carried row) | — |

**Mesons** (open composites): Capacity is the hold, `χ + σℓ` whole cells (`HadronForm.open_hold_eq`);
Map is the pair's own singlet (inside the `χ` cells); Protocol is `σ` cells per line part
(`StrangeCarrier`); the electric Impedance row is the charged pion's self-energy `σ + D = 9 mₑ = 4.599` MeV (lattice `4.60(20)`) with `−α(σ − χ)/χ`. The rest terms (`−χσ`, `1/(ν−χ)`,
`σ`, `D`, `Dσ`, `Dπ`, `−1/√2`, `−2π/(ν−χ)`) are not placed yet (TODO §1).

**Colour at the hadron level.** There is no separate colour system with its own ledger. Colour lives
in each carrier's FC Subsystem B record; in a singlet the three records close
(`U⊗U⊗U ε = det U · ε = ε`), so they raise no flag on the whole and send no flux through the wall.
Colour leaves three constraints, each already in the table: the closure switch (`Closes`), the wall
(the hold; the bag), and the reference (`−1/D`). Tests (2026-12-10): the derived `β = 1/2` field with
`a = 0.692` fm gives a string tension `√σ ≈ 440–470` MeV (QCD about 440), consistent with the
field as the wall, free inside; colour fluctuations give N–Δ ≤ 32 MeV at any `β`
(`tools/colour_fluctuation.py`, `tools/colour_fluctuation_ceiling.py`: the needed fluctuation is 34×
the compact-group ceiling).

**The Δ.** Same parts, hold, reference and covering as the nucleon; spin–flavor fully symmetric
(`SpinFlavor`: `ΣG² = 33/16` vs `57/16`). One-carrier readouts are equal for N and Δ (same orbital);
the carrier's own pion vertex makes no N π resonance below GeV (`tools/delta_npi_resonance.py`), so
the Δ has its own core. That core is its spin pattern: three aligned pairs against the nucleon's
`3/2`, one line per colour state a flipped pair holds its orientation on (`SpinFlip`, PMAction
`PairSubRecord`): Δ − N `= 9/2` lines `= 310.6` MeV (Breit–Wigner `293.1`; the Δ's pion cloud and
Nπ shift are open, TODO §3).

**Which pillar fails first.** Every composite except the proton has a lighter cohort with the same
conserved labels, so it fails **Margin** against it; the lifetime class is the **Protocol** slot of
the first open channel (`PersistenceMechanics.DecayChannel`), and within a class **Capacity**
(phase space) and **Map** (`|V|²`, helicity) set the order:

| composite | lightest cohort | first open class | Protocol slot | lifetime |
| --- | --- | --- | --- | --- |
| p | none | — | — | stable |
| Δ | N π | strong | `O(1)` | `~5e-24` s |
| π⁰ | γγ | electromagnetic | `α²` | `8.5e-17` s |
| π⁺ | μ⁺ν | weak | `G_F²` | `2.6e-8` s |
| K | μν, ππ | weak (strangeness) | `G_F²|V_us|²` | `1e-8`–`5e-8` s |
| n | p e ν̄ | weak | `G_F²|V_ud|²` | `880` s |

**Carrier results used above** (comparison tools, inputs E8, one scale `a`):
- `g_A`: bare `(5/3)⟨Σ_z⟩ = 1.377`; with the static pion cloud and `a = 0.692` fm fixed by the
  dressed proton's charge radius, `1.2843` (measured `1.2754`), in Lean as
  `PMHadronsDecay.PionCloud.gA` (`tools/carrier_pion_cloud.py`). An on-site contact spin–spin term
  does not lower it (`tools/three_carrier_contact.py`).
- Magnetic moments (`tools/carrier_magnetic_moment.py`, cloud included): the native on-site current
  (`NativeExternal.native_current`) gives μ_p, μ_n = `1.83, −1.29` (the bag reading, 0.65 of data);
  with each part's inertia the whole's share `M_N/3`, `2.716, −1.877` (data `2.793, −1.913`).
- The light spectrum (`SpinFlip`, `tools/pair_spin_flip.py`): from the nucleon, `σ/2` cells per
  strange part and the pair spin price (`3/4` line per `σᵢ·σⱼ` unit in a baryon, no fitted input)
  give Λ, Σ, Ξ, Δ, Σ*, Ξ*, Ω within `0.1–1.4%`; from the pion (`9/4` line per unit), ρ, K, K*, φ within
  `0.1–3.1%` (the pion runs light).

Scope: this library is a study of what persists. Resonances (the Δ, the virtual pion) are hosted
transients; their masses and widths are not targets here.

## Six-pillar presence audit

The `MesonMasses`, `TollGovernor`, `CompositeMasses`, `Occupancy` modules do not yet instantiate
`PersistenceMechanics.PillarNecessity.Model` with their own dynamics. Named ledger terms,
rate factors and routing constraints do not establish the six lifetime
mechanisms. See [TODO](TODO.md#8-composite-executions)
for the mechanism missing in each system. No numerical definition changes.

The finite register used by `StrangeCarrier` is PMConstants
`CarrierDirectionRegister` (one canonical copy). Whole-register
occupation is still a line-carrier admission, not a derived phase budget.
