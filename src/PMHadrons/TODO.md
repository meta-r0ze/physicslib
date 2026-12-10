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
- **Closed hold.** Done as an instance (`ClosedHold`, 2026-12-10) with one named reading: a closed
  composite regulates its boundary coordinates. Left: derive that reading from `no_flux_admissible`
  (owning the sphere means regulating its two boundary references).
- **Charge load.** One switch (`HadronForm.charged_switches`), two coefficients: baryon
  `alpha (D + 1/D)`, meson `alpha (sigma - chi)/chi`. Derive the coefficient.
- **The rests.** In place: `HadronForm.template` (hold + covering) and every proposed ledger as
  template + rest (`*_template`), with the six `HadronRest` rows in the OVERVIEW "General form"
  table. Derive each rest term, one composite at a time, as part of its binding's overhead (one cell
  is one minimal defect, `MesonLines.cell_is_minimal_defect`). `neutron_minus_proton` is the first
  derived pair.
- **K+'s `+D pi`.** With a moving part covering its line, the rule gives neither kaon a covering
  term, matching K0; K+'s proposed `+D pi` is the one left over. Decide it with the derived kaon
  residuals.

## Strange baryons and the spin-spin term (2026-12-09)

- **Line-part rule (in place, `HadronForm.lineCost`).** A line part costs `σ` cells read up to the
  composite's orientation orbit: `σ` in an open composite, `σ/2` in a closed one (a closed composite
  owns its sphere; its state is the same under orientation reversal, `StateIdentity`). Λ's template
  is `1113.48` MeV against `1115.68` (−0.20%, no fitted term). Open: the reading "a part's cover is
  read up to the composite's state identity" as a theorem rather than a docstring reading.
- **Spin-spin term.** Σ, Ξ, Ω and the Δ need one spin-dependent term on top of the template. A
  constituent-form check (`σ/2` cells as the strange-light step, nucleon = closed hold) gives the six
  strange baryons within 1.3% when its strength is taken from N–Δ (`573.5 mₑ = 4.185` cells), and
  within 3.5% when it is taken from Σ–Λ alone. The step `σ/2` sits at the optimum of a free scan
  (rms 0.73% at 175.06 MeV, against 1.1% at 170 and 0.8% at 180).
- **Its source is the three-carrier interaction.** On the confined carrier the spin-spin shape is
  mode-fixed: (Δ−N)/E0 per unit colour coupling is `0.54 ± 0.02` on `n = 3…6` cubes (contact
  overlap `Σ|ψ|⁴`). Reproducing N–Δ needs a colour coupling near `1.5` at the cube scale (the MIT bag
  needed 2.2). The same missing piece is PMAction `ConfinedCarrier`'s `+8%` in `(5/3)⟨Σ_z⟩`
  (`MinimalCube` fixes `n = 3`; `4` would fit but is not selected).
- **Contact spin-spin is excluded as the `g_A` source** (`tools/three_carrier_contact.py`). An on-site
  `α·α` contact between the three carriers, fixed by N–Δ, does not lower `g_A` at first order: zero
  with positive-energy intermediate states, upward with pair states (`3³`: `1.377 → 1.43`).
- **The pion cloud sets `g_A`** (`tools/carrier_pion_cloud.py`). Static cloud on the `3³` carrier,
  coupled through its on-site spin density, all inputs E8 (`f_π = v/1890`, `m_π`, bare `1.377`,
  `SpinFlavour`'s `ΣG²` and double commutator), one scale: the cube spacing `a` from the proton radius.

  | intermediates | `a = 0.621` fm (`r_p` = carrier rms) | `a = 0.761` fm (`r_p` = rms about the centre of mass) |
  | --- | --- | --- |
  | N, Δ degenerate | `g_A = 1.289` | `1.325` |
  | Δ `293` MeV above N | `1.259` | `1.304` |

  Measured `1.2754`. **The observable fixes `a`:** `r_p` is the charge radius of the whole dressed
  proton about its centre of mass (core rms about the c.m. plus the charged cloud, total charge
  checked). `r_ch(a) = 0.841` fm gives `a = 0.692` fm, cloud probability `0.21`, **`g_A = 1.285`**
  (`+0.8%`), now in Lean as `PMHadronsDecay.PionCloud.gA` (integrals supplied from the tool) and used
  by the neutron (`879.8–880.1` s before the outer radiative correction; about `867` s with it). The
  radius reading is stated at `CompositeMasses.protonRadius_value`.
- **Contact strength (open).** The cloud's own N–Δ step is `0–20` MeV, so about `285` MeV is the
  contact (colour-magnetic) term. On the `3³` carrier at `a = 0.692` fm the current–current
  interaction with the full lattice Green's function gives `63` MeV per unit `α_s`
  (`tools/carrier_contact_strength.py`;
  `37` MeV on-site only): N–Δ needs `α_s ≈ 4.5` at the cube scale (`ħc/a ≈ 285` MeV). E8 has no
  value there: the running from `M_Z` leaves perturbation theory first. This is the "Governor
  constraint on the colour coupling at cube scale" item below; it also fixes Σ, Ξ, Ω.
- **Isospin family.** Test any rule for the rests on the Coleman–Glashow relation
  `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` (data: `6.85` against `6.79` MeV) before deriving single rests.

## The rests as the whole's six pillars (slot table, 2026-12-10)

Mass = the parts' share (the hold) + the whole's own six pillars (the rest). Each proposed term,
with the pillar the repo already gives it (source), or none:

| Pillar | Proton | Neutron | π⁰ | π⁺ | K⁰ | K⁺ | FC row template (derived rows) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Capacity (hold) | `Δ²` | `Δ²` | `χ` cells | `χ` cells | `χ+σ` cells | `χ+σ` cells | held provision `P − 1` |
| Map | `−1/D` (`SingletReference`) | `−1/D` (`SingletReference`) | (in the `χ` cells) | (same) | (same) | (same) | reference credit `−χ` (owned boundary) |
| Protocol | `−πD = −2πχ` (pair covering saved) | same | — | — | (`σ` cells) | (`σ` cells) | holonomy `−πχ`; return saving |
| Toll | `σ·tollTerm` | `(σ−χ)·tollTerm` | — | — | — | — | legs `·a/(1−a)` |
| Governor | — | — | — | — | — | — | carried suppression |
| Margin | `−marginTerm/χ` | `−marginTerm` | — | — | — | — | `margin P = Δ·marginTerm/P` |
| no pillar | `−α(D+1/D)` | `+σ/2` | `−χσ`, `+1/(ν−χ)` | + `σ`, `D`, `−α(σ−χ)/χ` | `−σ`, `Dσ`, `−2π/(ν−χ)` | `−σ`, `Dπ`, `−1/√2`, `−α(σ−χ)/χ` | — |

Findings:

1. **The nucleons have five or six terms; the mesons' rests have no pillar labels at all.** The meson
   terms carry names (topological, chiral leak, symmetry share, anchor, octet), none of them a
   pillar. Their wholes have no Toll, Governor or Margin term.
2. **Two labels for one term.** `NucleonBase` calls `Δ²` Margin's causal cone; FC's template and
   `TollGovernor` read the held region as Capacity. One reading must go.
3. **Two currencies for Toll and Margin.** The nucleon rests use the substrate cell terms
   (`tollTerm = 1.19e-5` per leg, `marginTerm`); FC's derived rows use the per-leg reflection series
   `a/(1−a) = 7.35e-3` and `margin P`. The same pillar is priced two ways at two levels.
4. **The unit differs.** FC keeps `−1` (tier ≥ 1); the nucleons keep `−1/D`.
5. **The n−p difference is a slot swap.** The proton's charge load and the neutron's `σ/2` stand
   in the same place, with no pillar named; the Toll legs differ by `χ`.

Next: decide (by constraint, not choice) whether a composite's whole uses FC's row template with
switches read from the composite. Under that template the nucleon is
`Δ² − 1 − χ − 2πχ + legs·a/(1−a) + Δ·marginTerm/Δ²`, `1833.43 + 0.007 legs` against `1836.15`: a
remainder near `2.7 mₑ`. The empty slots (Governor everywhere, Margin and Toll for mesons) are not
a missing colour system (see "Is there a colour system at the hadron level?").
**Done (2026-12-10):** the nucleon Map slot is `−1/D`, the singlet reference share
(`SingletReference.singlet_reference_share`; named premise: A's ledger books one row of B's grid).
FC's `−1 − χ` does not apply to a closed singlet: its reference is in-band and colour restores no
boundary reference (`BoundaryCredits.colour_requires_nothing`). The `2.7 mₑ` remainder is this term.

## The nucleon ledger by Paper III's three nested rules (review, 2026-12-10)

The hadrons are not the first composite. The muon (FC `RowRecord`), hydrogen (PMAtoms
`HydrogenInterface`) and FC's subsystems are built the same way, and the rules exist upstream:
`PersistenceMechanics.CapacityPartitioning`, `ReversibleEncoding`, `ImpedanceMatching`, packaged once
in PMAction `Execution.CompositeExecution` (interface: `overhead`/`capacity`, `label`/`ref`,
`incident`/`reserve`/`source`/`load`, plus the whole's own record with six pillars).
`NucleonInterface.nucleon` already instantiates it (overhead `Δ`, colour labels relative to part 0,
no colour flux out). **What is missing:** the mass ledger does not read its terms from that
interface, as FC's rows read theirs from the subsystem rules. Tonight's results fall into the rules:

| Nested rule | Interface field | Ledger term | Source |
| --- | --- | --- | --- |
| Capacity Partitioning | `overhead`, `capacity` | hold `Δ²` (closed), line parts `σℓ/2` cells | `ClosedHold`, `HadronForm.lineCost` |
| Reversible Encoding | `label`, `ref` | reference `−1/D` (colour read relative to one cell); covering `−πD` (orientation read relative to the pair) | `SingletReference`, `NucleonBase.base_residual_pair_covering` |
| Impedance Matching | `incident`, `source`, `load` | colour: none (`no_flux_admissible`); electric: the proton's charge load `−α(D+1/D)` (its flux crosses the boundary, `proton_flux_no_floor`); an external probe (μ) is read at the whole's interface | `NucleonInterface`; candidate |
| the whole's record | `whole` | `σ·Toll` legs, `Margin/χ` | `TollGovernor`, `HadronRest` |

Not placed yet: the neutron's `σ/2` (it stands where the proton's charge load stands, so it is
probably the neutral case of the same Impedance row). Next: a `NucleonLedger` module that defines
each term from the interface fields and proves the sum equals `CompositeMasses.proton` /
`neutron`. The magnetic-inertia item (the parts' magnetic inertia is the whole's share `M/3`) is
the Impedance row for an external probe together with Capacity Partitioning of the whole's mass
reading over its three parts.

## The colour system (tests, 2026-12-10)

Hypothesis: a hadron holds a third system besides its parts and its whole, the colour field that
reads the singlet. Its pillars would fill the empty slots above (Map and Governor of the nucleons,
most of the mesons' slots) and set three floating numbers: the cube-scale coupling, `μ*`, and the
small rest terms.

- **Test 1, string tension (no free parameter).** PMAction's colour field sits at the derived
  `β = 1/2` (`GaugePriceScale`); its leading strong-coupling string tension is `σ a² = −ln u = 2.37`
  per plaquette (`u = 0.093`). If the colour field lives on the carrier's cells, `a = 0.692` fm (from
  `r_p`) gives `√σ = 439` MeV (square plaquette `a²`), `472` MeV (D4 triangle, edge `√2 a`) or `668`
  MeV (triangle, edge `a`). The QCD string tension is about `440` MeV. Open: which plaquette area the
  carrier's spacing measures (the carrier hops along aligned roots; the cube is cubic).
- **The contact coupling is not a perturbative `α_s`.** At `β = 1/2` the lattice coupling is
  `g² = 4` (`α = 1/π`), deep in strong coupling, where the colour-magnetic term is not one-gluon
  exchange. The `α_s ≈ 4.5` of `tools/carrier_contact_strength.py` is a perturbative stand-in. Test 2:
  the N–Δ step of three carriers in the `3³` cube with the colour field at `β = 1/2`
  (strong-coupling expansion), no new input.
- **Two pictures, one cube (resolved as the bag reading).** At `g² = 4` one flux link costs
  `2.67 ħc/a ≈ 760` MeV, far above the carrier's hop (`~140` MeV); a colour field filling the cube
  would pull the three carriers onto one site. The free spread carrier (which gives `g_A` and the
  radius) and the strong field fit together only if the field is the wall: free inside, confining
  outside (PMAction `ConfinedCarrier`: colour is internal routing, no admissible state outside).
  Hamiltonian check of the wall: `σ = (g²/2)(4/3)/a²` gives `√σ = 466` MeV, the Euclidean triangle
  value `472`.
- **The wall puts nothing in the rests.** A singlet sends no flux through the wall, so the area law
  costs nothing; the wall's pillars do not fill the empty slots.
- **`μ*` is not where the running coupling meets the lattice one.** The E8 `α_s` reaches `1/π`
  (`g² = 4`) at `1.76` GeV, not at `μ* ≈ 2.4–2.6` GeV (where it is `0.27`).
- **Colour up and down the stack (zoom-out, 2026-12-10).** PMConstants: colour refreshes the
  coloured payload, `L₃ = 12η`, `α_s = αN_sys/L₃`. KA `ColourMap`: colour has no invariant readout off
  the singlet; it is read only through a reference. EP `ColourConfinement`: a lone source has flux on
  every shell (confinement as Capacity). FC: colour is **Subsystem B** (`ColourRecord`: one reference
  cell in its own `D×Δ = 172` grid, payload `171/172`; no owned boundary, so it regulates the whole
  held cone, `D` times; own cadence; read only as ratios), inside FC's tagged A/B/C ledger
  (`SectorCurrency`). PMAction: the singlet has no mean colour source (`ColourSinglet`), so the
  persistent links inside are flat (`FlatPersistence`) and **colour couples to spin only through
  fluctuations, which cost Toll**; one readout prices gauge flags and the carrier's Wilson hop at the
  same toll (`CommonResponse`). Hadrons: an event on a coloured part moves two records
  (`EventPassages`). Flavor: colour-carrier transitions carry `q² = 515/516`.
- **N–Δ is Toll, not Protocol.** By `ColourSinglet`/`FlatPersistence` the spin–colour coupling is
  the Toll of colour fluctuations. That fixes the sign (aligned spins raise more flags, so the Δ pays
  more), and by `CommonResponse` a flag is priced in the carrier's own hop unit, so N–Δ should be
  `O(1)·ħc/a`; it is `293 MeV = 1.03 ħc/a`. The open question is the interior's link state: flat
  links with small fluctuations (perturbative, `α = 1/π`, about `20` MeV) or the `β = 1/2` Gibbs
  ensemble (strong, `O(1)` correlations, `O(ħc/a)`). The wall test (string tension) says the vacuum
  outside is the strong ensemble; the free spread carrier says the inside is held near flat.
  Needed: what the composite holds inside its wall (its Capacity over the interior links) and what
  fluctuation it pays Toll for.
- **Colour fluctuations cannot price N–Δ (test, 2026-12-10, `tools/colour_fluctuation_ceiling.py`).**
  With the derived `g² = 4` (`α_s = 1/π`) the flat-link fluctuation exchange gives N–Δ = 32 MeV
  (`tools/colour_fluctuation.py`, BC=N); 293 MeV needs `α_s = 2.88`, 9× more. The fluctuation per
  link component at `g² = 4` is already 1.24, above the compact-group ceiling 1/3 (Haar links,
  `β → 0`). The needed value is 34× the ceiling, so no `β` reaches it. Total from colour (≤ 32 MeV)
  and the pion cloud (0–90 MeV) leaves at least about 170 MeV unpriced. The carrier's first excited
  mode is `0.614/a` (195 MeV at the carrier-radius `a`), also not the step. **Hard open item:** N–Δ
  is of order one hop (`1.03 ħc/a`) but is not an interaction among the three carriers in their
  ground mode. Candidates to test next: a whole-level (hold) difference between N and Δ, for example
  the Δ as an open or near-failure hold (strong `Nπ` decay); or a spin-dependent part of the
  carrier's own wall/hop readout (Wilson projector `(1 ∓ γ)` at the wall).
- **The Δ from scratch (2026-12-10).** Same three carriers, same closed hold, same colour singlet
  as the nucleon, so the same Capacity (Δ²), Map (singlet reference), Protocol (−πD covering) and
  line parts (none). Three differences only: spin–flavour fully symmetric (`S = I = 3/2`,
  `SpinFlavour`: `Σ G² = 33/16` vs `57/16`), and the Δ lies above N + π, so it **fails Margin**
  against strong decay. Three tests:
  * **One-body readouts cannot split N and Δ.** All three carriers sit in the same orbital in both,
    so any one-carrier price (wall, hop, Wilson flip, mass slot) is the same `3ε` for both. The step
    must be two-body or whole-level.
  * **The Δ is not N + π alone** (`tools/delta_npi_resonance.py`). With the carrier's own pion
    vertex (`f² = 0.0755`, form factor from the `Σ_z` density at `a = 0.692` fm) the static P33
    channel resonates at `ω_r = 5.8` GeV; 271–293 MeV needs `a` below 0.1 fm. So the Δ has a
    three-carrier core of its own, and N–Δ belongs to the core.
  * **Two-body channels found so far:** colour ≤ 32 MeV (ceiling test), pion exchange inside the
    core about 85 MeV (degenerate cloud). Together about 120 MeV of 270–293.
  **Candidate (untested): a whole-level rotor.** If spin is a rotation of the whole hold, N and Δ
  are `J = 1/2, 3/2` states of one rotor and Δ − N = `3/(2I)`. With `I = (2/3) M_N ⟨r²⟩_mass`
  this needs an rms mass radius of 0.56 fm (Breit–Wigner) or 0.59 fm (pole). Extractions of the
  proton's mass radius are 0.55–0.67 fm (model dependent); the carrier's charge-like density gives
  0.77 fm and about 160 MeV. Follow-up (same night):
  * **Scale-free form.** With the E8 charge radius `r_p = D ħ/(m_p c)` (`CompositeMasses`) and
    `r_mass = k·r_p`, the rotor gives `Δ − N = 9 M_N/(4 k² D²) = 132 MeV / k²`. Data need
    `k = 0.67–0.70`. Nothing in the tree fixes `k`.
  * **The hold has no spatial scale yet.** `NucleonBase`: `Δ²` counts the events of a one-cycle
    causal cone `{t < Δ, |x| ≤ t}` (unit price each). Read radially, its weight falls linearly
    (rms `0.41` of its edge), but nothing ties the cone's edge to the cube or to `r_p`. Deriving `I`
    needs that PM reading: where the held events sit in space.
  * **Strange check is against a rigid rotor.** A rigid SU(3) rotor gives equal steps
    Δ − N = Σ* − Σ = Ξ* − Ξ; data are 293, 191, 215 MeV. The rotor would need strangeness-dependent
    `I`, the same freedom the pair (`1/(m_i m_j)`) reading has. Neither pattern is clean in data.
  Status: candidate, blocked on the hold's spatial reading.
- **Measured N–Δ in `PionCloud` (open).** `PMHadronsDecay/PionCloud.lean` takes the Δ 293 MeV
  above N in its intermediate states (`jND`, `jDD`), a measured input in `src`. Replace it with the
  Δ's derived rest once the Δ has its own pillar assignment. If that rest is compared with data,
  use the Δ pole (about 1210 MeV, so about 270 MeV above N), not the Breit–Wigner 1232 MeV.
- **N–Δ as Protocol (superseded reading, kept for the record).** Inside the wall the colour
  coupling is perturbative (`α = 1/π` gives about `20` MeV of contact); the pion cloud gives `0–90`
  MeV. The rest, about `270` MeV, is what the OVERVIEW pillar table calls "N–Δ is a Protocol value":
  three carriers exchanging while they keep a symmetric spin–flavour state. `⟨Σσ_i·σ_j⟩` is `−3` on N
  and `+3` on Δ, so about `45–49` MeV per unit, about `0.16–0.17 ħc/a`. Needed: a PM rule that prices
  one carrier-pair exchange by its spin alignment inside a closed composite. Neither FC's Protocol
  (structural saving, return coordination) nor the substrate's `−1/(R_M − σ)` is it as written. Once
  derived, the same price fixes Σ, Ξ, Ω (the constituent-form check) and the Λ–Σ split.
- **Which pillar fails first (classification, 2026-12-10).** Every composite except the proton has a
  lighter cohort with the same conserved labels, so every one of them fails **Margin** (distance to
  the non-viable set, `PersistenceMechanics.Pillars`) against that cohort. What keeps it alive is the
  first open channel's **Protocol** slot (`PersistenceMechanics.DecayChannel`: the coupling that joins
  the sectors), and within one class its **Capacity** slot (phase space, about `Q⁵`):

  | composite | lightest cohort, same labels | first open class | Protocol slot | lifetime |
  | --- | --- | --- | --- | --- |
  | p | none | — | — | stable |
  | Δ | N π (`Q ≈ 150` MeV) | strong | `O(1)` | `~5e-24` s |
  | π⁰ | γγ (`Q = 135` MeV) | electromagnetic | `α²` | `8.5e-17` s |
  | π⁺ | μ⁺ν (`Q = 34` MeV) | weak | `G_F²` | `2.6e-8` s |
  | K⁺, K⁰ | μν, ππ (`Q` 220–390 MeV) | weak (strangeness) | `G_F²|V_us|²` | `1e-8`–`5e-8` s (K_S `9e-11`) |
  | n | p e ν̄ (`Q = 0.78` MeV) | weak | `G_F²|V_ud|²` | `880` s |

  So "near failure" is not a seventh state of a pillar: Margin has failed for all of them, and the
  lifetime class is the Protocol slot of the first open channel. The strong boundary is crossed only
  when a same-flavour hadronic cohort is lighter (the Δ), the electromagnetic one when only photons
  are lighter (π⁰), and the weak one when a flavour change is needed (π⁺, K, n). Within the weak
  class the order follows Capacity (`Q`) and the Map slot (`|V|²`, helicity). The rates themselves
  are PMHadronsDecay's (`PionWidth`, `KaonWidth`, `NeutralPionWidth`, `NeutronContinuum`). Open: a
  Lean statement of the first open class from the composite's labels (needs the flavour content of
  the lighter cohorts).

- **Is there a colour system at the hadron level? (conclusion, 2026-12-10).** No separate one with
  its own ledger. Colour lives in each carrier's Subsystem B record; in a singlet the three records
  close (`ε_abc`: `U⊗U⊗U ε = det U · ε = ε`), so they raise no flag on the whole, send no flux
  through the wall, and their fluctuations are capped near 30 MeV. What remains at the hadron level
  are constraints, not prices: the closure switch (`Closes`), the wall (Capacity, the bag), and
  the singlet reference (Map). Candidate for that Map term: the nucleon's `−1/D` (one reference
  cell shared by the `D` colour axes of the record, `ColourLocalization`). It is the term FC's row
  template would write as `−1 − χ`; the nucleon ledger with `−1/D` matches the proton to about
  `10⁻⁸`, the FC template misses by `2.7 mₑ`. So the empty slots in the table are not a missing
  colour system.

## Common colour read scale μ*

`ReadoutScale` reads the colour rows as MS-bar masses `m_q(μ*)` at one common scale. With the E8
`α_s` and PDG masses the rows sit at `μ ≈ 2.61 (s), 2.56 (c), 2.38 (b) GeV`; that is a check, not an
input. Derive `μ*` on E8. `StrongDressing.h_bounds` carries `μ* ∈ [m_τ, bottomRow]`; the
five-loop coefficient `c5 ∈ [0, 566]` is the other open model input.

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
- the strong dressing `h` of a quark pair at the tau mass is now derived on the FOPT/RGE side
  (`StrongDressing.h_bounds`); a spectral determination would test the model inputs `μ*` and `c5`.

## Dressing (after the weak widths)

- **Magnetic moments (test, 2026-12-10, `tools/carrier_magnetic_moment.py`).** Carrier core plus
  its pion cloud at `a = 0.692` fm (cloud `P = 0.21`, pion orbital `+0.20` on p): μ_p, μ_n =
  `1.83, −1.29` n.m. with the on-site current, `1.17, −0.85` with the link current; data `2.793,
  −1.913`. The ratio is right (`−0.70` against `−0.685`), the size is `0.65` (on-site) or `0.42`
  (link) of data, before any centre-of-mass correction (which lowers it). **Pattern:** the axial
  (spin-flip) quantity works (`g_A` +0.8%), the two magnetic ones do not (μ short by 1.5–2.4×,
  N–Δ short by about 170 MeV). Both magnetic quantities use the carrier's current (`ψ†αψ`), the axial
  one its spin density. So the common open item is the carrier's current at the hadron level (link
  vs on-site, its lower components), one item for μ and N–Δ together.
  **Follow-up (same night).** PM's native current is the on-site `αⱼ = ∂H/∂pⱼ` (PMAction
  `NativeExternal.native_current`), so the link-current numbers retire. The on-site carrier is the
  bag reading: each carrier's magnetic inertia is its own mode energy, and μ comes out at 0.65 of
  data (the MIT bag's known shortfall). The constrained alternative is the whole's reading: the parts'
  own masses do not enter a composite (OVERVIEW, lens 1; FC `ReadoutScale`), so a carrier's
  magnetic inertia is its share of the whole, `M_N/3`. With the same pion cloud, no fit:
  μ_p `2.716` (−2.7%), μ_n `−1.877` (−1.9%). Without the cloud the same reading gives p `3.00`,
  n `−2.00`, Λ `−0.641` (−0.613, +4.5%, strange share `M_N/3 + (σ/2)α⁻¹`), Ω `−1.92` (−2.02);
  Σ⁺ and Ξ are off by about 20% (they need their kaon clouds). This is the same reading as the
  strange-baryon constituent check above (`σ/2` cells as the strange step). Open: (1) state the
  reading as a theorem (the coupling's inertia is the composite's share, not the part's mode);
  (2) N–Δ under it: scaling the colour exchange by `(3.00/1.94)²` gives about 70 MeV at `α_s = 1/π`,
  still short, so N–Δ stays open.
- Magnetic moments from the resolved, centre-of-mass-projected carrier, with recoil; the axial and
  pion source is the on-site spin `Σⱼ` on both walls (`PMAction.ConfinedAxialCurrent`), its value
  needs the carrier's size (PMAction).
- The Toll rule for a virtual pion pair that leaves and returns, and the Governor constraint on the
  colour coupling at cube scale.
