# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

The masses in `CompositeMasses` and `MesonMasses` are the paper's proposed ledgers (status `M`):
their values match data; terms are being derived one at a time from the composite. They are
comparison records, not tests of other results.

## 0. Order of work (third zoom-out, 2026-12-10)

The spin steps are counted (`SpinFlip`, PMAction `PairSubRecord`: one pair flip is one line per
colour state the pair holds its orientation on, 3 in a baryon, 9 in a meson; no fitted input).
Open, in order:

1. **Check the pair-flip readings.** (a) "A hadron's lines are full, so each held state needs a
   line": the switch is proved (`MesonLines.held_state_fits`, `held_state_new_line`: inside the
   slack no line, past it one more line). Closed: the line regime is forced by encoding, not phase: N ≥ 2 held
   states need N levels (`PairSubRecord.held_states_need_levels`); one state (singlet pairs: atoms,
   nuclear links) stays a contact share. (b) "The pair holds its orientation on every colour state
   exchange allows": derive from `StateIdentity` and `ColourMap`. (c) Heavy parts: read `m_c`, `m_b` as
   parts and test D* − D, B* − B, Σ_c* − Σ_c (heavy–light, `9 r_Q` and `(9/2) r_Q` lines) and
   J/ψ − η_c (heavy–heavy: are its lines full, or is it in the contact regime, PMAtoms
   `Hyperfine`?). (d) The mass scaling `rᵢ rⱼ` is the weakest reading. Data: D_s* − D_s `143.8` ≈
   D* − D `142.0` and B_s* − B_s `48.5` ≈ B* − B `45.4`, where `rᵢ rⱼ` predicts the strange rows
   `0.64×`; and Ξ* − Ξ `215` > Σ* − Σ `191`, where it predicts them equal (`199`). A pair with a
   strange part pays more than `1/m_s` gives when its partner is heavy or strange. K* − K (`+0.1%`)
   and Σ − Λ fit, so the light–strange meson case is right; find the rule that also gives these.
   Tested (2026-12-10, `tools/spin_scaling_tests.py`): "the heavier part's ratio only" gives
   Ω_c* − Ω_c `71.0` against `70.7` and D_s* ≈ D* (data), but Ω `+2.8%`, φ `+3.4%`; the product keeps
   Ω, φ and misses the heavy rows. φ − η_s (lattice η_s `688.5`) needs `r^1.41` for an `s s̄` pair.
   So no single power of the parts' ratios: heavy–light and strange–strange are two cases, or the
   price depends on the whole as well (Ξ* − Ξ > Σ* − Σ is a three-body effect for any pair rule).
   Reframe (2026-12-11 audit): the shares are not per-part constants. `SpinFlip.lightPart = (p + n)/6`
   is the whole's mass reading split over its parts (`CapacityPartitioning.symmetric_share`; the
   CapacityPartitioning docstring lists `MagneticShare` as an instance), and `p`, `n` are the derived
   nucleon ledgers, not data. So a part's share is read from the whole it sits in, and the light and
   strange shares of the nucleon/kaon world need not hold inside a heavy meson. Charm and bottom have
   no share in Lean (the script uses data). First whole-dependent test (heavy share = meson − light
   share, the light or strange partner at r = 1): data over prediction D 1.14, D_s 1.22, B 1.16,
   B_s 1.26. Same order everywhere, but not uniform: not closed. Next: derive a part's share in a
   heavy whole from the symmetric-share reading with distinguishable parts.
2. **Meson hold and spin.** Placed: `lineCost` is `σℓ/2` in every composite; the
   kaons' other `σ/2` cells are the strange step (`Units.strangeStep`), decided by φ
   (`σℓ` gives `+7%`, `σℓ/2` and the spin price `−0.14%`). Left: (a) the kaon ledgers (`HadronForm.kaonPlus_template`, `kaon0_template`) book the strange
   step (`strangeStep`, 175.1 MeV) but name no spin term; `SpinFlip.kaon_eq` has one,
   `(27/4)(1 − r)` lines (167.1 MeV). Find where that spin term sits in the kaon rests
   (`HadronRest.restKaonPlus`, `restKaon0`), or whether it is missing. (b) The pion sits `16` MeV below `ρ − 9` lines; it is the only
   meson whose lines are not full (`MesonLines.pion0_binding_holds`): place the `16` MeV there.
3. **The nucleon's held spin (restated 2026-12-11).** The "−3 units, −9/4 lines credit" is a zero-point
   artifact: `SpinFlip` prices `σᵢ·σⱼ`, and the reference `Σσᵢ·σⱼ = 0` is not a pair state (pairs are
   `−3` or `+1`). By `PairSubRecord` an aligned pair holds one orientation and a spin-0 pair none, so
   the variable is the aligned-pair count `a = Σ (σᵢ·σⱼ + 3)/4`. For three spin-½ parts it is an
   operator with a sharp value: `a = 3/2` at total spin ½ (nucleon), `a = 3` at spin 3/2 (Δ). Held
   spin: nucleon `+9/2` lines (310.6 MeV), Δ `+9` lines; Δ − N unchanged. So the nucleon holds spin
   inside its ledger (no credit); the ledger sums to the nucleon with no spin row, so the 9/2 lines sit
   in the binding (14 lines: 3 part + 11 binding; the rest is about 9.1 lines).
   Reading still under test: levels and occupancy differ. The nucleon reserves the Δ's 9 spin levels
   and occupies 9/2; the Δ⁺/Δ⁰ ledger is `deltaLedger` (OVERVIEW). Δ⁺⁺ and Δ⁻ wait on the boundary
   coefficient (§1).
4. **One unit shared over rows** (`symmetric_share`, in PersistenceMechanics): the pion's
   `1/(ν−χ)`, K⁰'s `χπ/(ν−χ)`, the `1/D` in the proton's `D + 1/D`.
5. **Two currencies are two systems** (substrate per-cell Toll/Margin vs FC's interface reflection
   `a/(1−a)`), and with it the `Δ²` label.
6. **Content and electromagnetism** (`D` per d, `(σ−χ)/χ`, `σ + D`). The isospin splittings need an
   EM pair energy about 4× the independent carriers' `⟨1/r⟩` (§1); the charged pion's EM self-energy
   is already a count (`σ + D`). Test whether EM pair energies in a hadron are counted like the spin
   flip (lines full), not computed from a density. First test (2026-12-10): per pair `Q_iQ_j(C + M
   σᵢ·σⱼ rᵢrⱼ)` with content `δ` per d. The octet steps fit any `M` (Coleman–Glashow holds for every
   pairwise rule): `C ≈ 5.5` MeV `≈ 11 α` lines when the spin price ignores `m_d − m_u`, `≈ 2.9` when
   it scales with it. Both give Δ⁰ − Δ⁺⁺ negative (data `+2.7(3)`): the decuplet isospin steps are the
   test, and the Coulomb term must be smaller in the Δ than in the nucleon. A pairwise rule fixes two
   of the three decuplet steps (`ColemanGlashow.decuplet_third_difference`: `Δ⁻ − 3Δ⁰ + 3Δ⁺ − Δ⁺⁺ =
   0`); the octet's Coleman–Glashow relation holds for any pairwise rule (`coleman_glashow`).
7. **Mesons from scratch.**
8. **Flavor-neutral mesons.** Vector `q q̄` pairs cannot annihilate into one colour field quantum
   (colour), so ω ≈ ρ and φ is pure `s s̄`, as data show; pseudoscalars mix (η, η′). One annihilation
   amplitude with `SpinFlip`'s η_s (`762`) does not give both η and η′ (`tools/spin_scaling_tests.py`);
   with the lattice η_s (`688.5`) it does. Waits on item 1(d).

## 1. The ledger from the three nested systems (main line)

A hadron is a `PersistenceMechanics.Execution.CompositeExecution`: parts, an interface governed by Paper III's
three nested rules (`PersistenceMechanics.CapacityPartitioning`, `ReversibleEncoding`,
`ImpedanceMatching`), and the whole's own record. `NucleonInterface.nucleon` already instantiates it.
The OVERVIEW table "The composite as three nested systems" lists what is placed where. Open, in order:

- **Boundary and binding mechanisms.** Derive the named `NucleonLedger.boundary` and
  `binding` rows. Only these rows contribute to `neutron_minus_proton_systems`.
  The Toll/Margin overhead per tick is positive and below `1/100` (`nucleonBinding_pos`,
  `nucleonBinding_lt`); it does not explain the cone phase carried by the eleven binding lines.
- **Lambda's rest (`lambda0_mev`).** Derive the `uds` reference, boundary/content and
  electromagnetic response, and binding overhead. The exported value is only hold plus
  covering. Common spin cancellation in Lambda minus N does not cancel all other rows:
  `SpinFlip.lambda_template_rest` retains the mean nucleon rest, and `lambda_rest_systems`
  locates it in reference/boundary/binding. That inheritance is not a derived Lambda interface
  law. Its first test adds only the certified shift `lambda_inherited_rest_mev`; it does not
  close the discrepancy (`tools/diagnostics/lambda_rest.py`, comparison only). Derive the
  Lambda-specific execution before adding a `HadronRest` row or changing the export. Do not
  choose a term from the measured residual. This depends on the boundary/binding mechanisms
  above and the content/EM rule below.
- **Impedance row (electric).** The proton's charge load `−α(D+1/D)` (its flux crosses the boundary,
  `proton_flux_no_floor`) and the neutron's `σ/2` stand in the same slot. Derive the coefficient and
  read `σ/2` as the neutral case, or place it elsewhere. The meson coefficient `α(σ−χ)/χ` is the same
  row for an open composite.
  Leads (2026-12-10): (a) PMAtoms already names `σ/2` the boundary term (`LinkWeights.boundaryWeight`,
  the hetero/homo splitting: `pp = πD`, `pn = πD − σ/2`, `nn = πD + σ/2`), so `σ/2` is this row at
  the nucleus level too; for the nucleon it is the neutron's like (`dd`) pair against the proton's
  (`uu`). (b) `D + 1/D = Z/Z' + Z'/Z` for an impedance ratio `D` (the two-way mismatch sum of
  `ImpedanceMatching`); but the meson's `(σ−χ)/χ = 3/2` has no such form, so this is not
  established. (c) Settled: PMAtoms's `πD` is the covering (`LinkWeights.coveringWeight`, nucleus
  subsystem N2), the same Encoding-row Protocol saving as here.
  **The paper's split is not the physical one (test, `tools/isospin_splittings.py`).** In the ledger
  `σ/2 = 1.278` MeV and the proton's charge load is `0.016` MeV; physically n − p is about `+2` MeV
  of d−u content and about `−0.8` MeV of electromagnetism (lattice and Cottingham). So only the sum
  matches. Rebuilt as content `δ·(#d)` plus the carriers' electromagnetic pair energy (Coulomb and
  magnetic, same carrier and inertia `M/3`): EM n − p = `−0.41` MeV, `δ = 1.70` MeV from n − p, and
  then Σ⁻ − Σ⁺ = `4.0` (data `8.08`), Ξ⁻ − Ξ⁰ = `2.7` (data `6.85`). The data need `α⟨1/r⟩ = 5.5`
  MeV; the independent carriers give `1.36`.
  **Lead: the boundary row is electromagnetism plus content (2026-12-10).** Read each isospin step
  as lattice QCD+QED splits it:
  * π⁺ − π⁰ is almost all electromagnetic (lattice `4.60(20)` MeV). The ledger's charged-pion terms
    `σ + D = 9 mₑ = 4.599` MeV are that self-energy; `−α(σ−χ)/χ` is a small correction.
  * n − p = (one more d) − (proton self-energy). With content `D mₑ = 2.044` MeV and self-energy
    `(σ−χ)/χ − α(D + 1/D) = 1.469 mₑ = 0.750` MeV, n − p is `D − (σ−χ)/χ + α(D+1/D) = σ/2 +
    α(D+1/D)` (since `D − (σ−χ)/χ = σ/2` at the E8 values), the ledger exactly. Comparison: content
    `2.05(30)` MeV and self-energy `0.76(30)` MeV from the measured difference with the Cottingham
    estimate; BMW's lattice gives `2.52(29)` and `1.00(16)`.
  * So `σ/2` is not one term: it is the d content less the proton's self-energy, and the meson's
    `(σ−χ)/χ` reappears as the proton's leading self-energy count. Open: why `D` per d and
    `(σ−χ)/χ` for the proton (a derivation, not a match), and the kaons (their content step is not
    the nucleon's: lattice puts K⁺ − K⁰ at about `−6` MeV of content and `+2` of EM). The content per
    d is not universal across baryons (Σ⁻ − Σ⁺ is mostly content, about 4 MeV per d), so `D` is the
    nucleon's value, not a quark mass.
- **Magnetic inertia.** In place as `MagneticShare` (core moments `3` and `−2 m_p/m_n`, with the
  named reading that a probe reads each part at the whole's share). Left: derive that reading from
  the interface (the parts have no mass reading of their own, FC `ReadoutScale`), and the pion
  cloud's part in Lean. Constraint: the spin-flip price goes with each part's own mass, not the
  whole's share (`Σ_c − Λ_c` equals the nucleon's light flip; a share would make it 7× smaller);
  the light part `(m_p + m_n)/6` is that mass for the nucleon only. Check the moments' reading with
  the heavy baryons.
- **Closed hold reading.** `ClosedHold` takes "a closed composite regulates its boundary
  coordinates" as a named reading; derive it from `no_flux_admissible` (owning the sphere means
  regulating its two boundary references).
  Route (2026-12-10): FC proves the same step for rows: restoring every admitted first-order
  displacement forces fresh regulation of exactly the dimension-`n` layer, and the tier-2 layer is
  the boundary's `χ` coordinates (`PMFermionConstants.RegulationForcing.forced_fresh`, with
  `SupportedDisplaceable`, `TierPersistence`, cited readings in `CoefficientPremises`). Instantiate it
  for a composite: `Closes x` gives an owned sphere (`no_flux_admissible`, `Derived.boundary_sphere`),
  so its boundary coordinates are admitted displacements; `forced_fresh` then forces `regulates x`
  to hold them. The same instance serves PMAtoms (nucleus N1, atom A1).
- **One label for `Δ²`.** `PMSubstrate.PersistenceCounts` calls the one-cycle cone "Margin's `Δ²`";
  FC and this library read a held region as Capacity. This is a substrate question; decide it there.
- **Two currencies for Toll and Margin.** The nucleon rests use the substrate cell terms
  (`tollTerm` per leg, `marginTerm`); FC's rows use the per-leg reflection series `a/(1−a)` and
  `margin P`. Find the conversion or the reason they differ.
- **Mesons.** Placed: π⁺ − π⁰ is the charged pion's electromagnetic self-energy, `σ + D = 9 mₑ =
  4.599` MeV (lattice `4.60(20)`), the boundary row. The other rest terms (`−χσ`, `1/(ν−χ)`, `−σ`,
  `Dσ`, `Dπ`, `−1/√2`, `−2π/(ν−χ)`) are the paper's fitted forms: splitting their integers into
  system terms is not evidence (`−χσ = −10` splits many ways). Derive the meson rows from scratch
  instead, one meson at a time from π⁰: hold `χ` cells, the pair's own singlet reference
  (Encoding), the binding (an open composite: holonomy or return coordination?), the boundary
  (electromagnetism, content). π⁰'s remainder after the hold is `−9.929 mₑ` (data `±0.001`).
  K⁺'s `+Dπ` is the one left over by the covering rule.
  Leads: (a) K⁰'s `−χπ/(ν−χ)` is `−χ·s₁₂` with `s₁₂ = π/(ν−χ)` the substrate's Cabibbo sine
  (PMAction `GenerationLabel`), and the pion's `1/(ν−χ)` is `s₁₂/π`: both may be the light–strange
  mixing read in the meson, a transfer term. (b) The nucleon's `−1/D` is one unit shared over `D`
  colour rows (`PMHadronConstants.SingletReference`); `1/(ν−χ)` has the same shape over `ν − χ` channel rows, with the
  opposite sign (an open composite pays where a closed one is credited?). Test both from scratch.

## 2. The template's switches

- **Isospin family.** The Coleman–Glashow relation `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` (data: `6.85`
  against `6.79` MeV) holds for every one-body plus pairwise rule (`ColemanGlashow.coleman_glashow`),
  so it tests only terms that are not sums over pairs. Use the decuplet isospin steps (item 6) to
  test pairwise rules instead.

## 3. N–Δ

- Δ − N is `9/2` lines, `310.6` MeV (`SpinFlip.delta_minus_nucleon`), against `293.1` Breit–Wigner
  and about `271` at the pole. The Δ is a transition (it fails Margin against N π), so its pion
  cloud and the Nπ coupling shift it; derive that shift (`tools/carrier_pion_cloud.py`, `0–90` MeV).

## 4. Common colour read scale μ*

`ReadoutScale` reads the colour rows as MS-bar masses `m_q(μ*)` at one common scale. With the E8
`α_s` and PDG masses the rows sit at `μ ≈ 2.61 (s), 2.56 (c), 2.38 (b) GeV`; that is a check, not an
input. Derive `μ*` on E8 (it is not where the E8 `α_s` reaches the lattice `1/π`, `tools/cube_coupling_running.py`: that is `1.76`
GeV). `StrongDressing.h_bounds` carries `μ* ∈ [m_τ, bottomRow]`; the five-loop coefficient
`c5 ∈ [0, 566]` is the other open model input.

## 5. Composites and stability

- `Nucleon` keeps its own `Quark`/`Colour` slot types over the same channels as `Composite`
  (`slotChannel`, `Quark.object`). Fold them into `Composite` if a second user appears.
- One threshold statement for finals that mix catalogue objects and composites (EP `ThresholdStable`
  covers catalogue objects, `Particle.Stable` species; both now check Q/B/L and fermion parity).

## 6. Composite executions

- Mesons: the binding Protocol and labels (in place: `MesonLines.pionPlus_binding_holds`,
  `kaonPlus_binding_holds`, `pion0_binding_holds`). Nucleon: the binding Protocol and the capacity
  value (bracketed by `10 pi`, `NucleonInterface.nucleon_binding_capacity`; sufficient at `Delta`).
  The nucleon's whole is PMAction `Execution.HandoffUpdate` (proton `closed`, neutron `ofWidth`).
- Six-pillar necessity: `MesonMasses`, `CompositeMasses`, `Occupancy` and `PMHadronConstants.TollGovernor` do not
  instantiate `PersistenceMechanics.PillarNecessity.Model` with their own dynamics. `PMHadronConstants.TollGovernor`
  is a record's Toll (boundary weight is not a duration floor) and Governor (cycle credit is not a
  bounded-feedback recurrence). `Occupancy`'s persistence predicate is supplied.
- `PMHadronConstants.StrangeCarrier`: derive the line carrier's occupation of PMConstants `CarrierDirectionRegister`;
  the register's cardinality alone is not a mass or a refresh duty.

## 7. Hadron spectral function (feeds three items downstream)

Physics takes `R(s)` from `e+e-` data (or lattice QCD). PM has the hadron spectrum, so the spectral
function of the vector current is a substrate quantity: a positive sum of poles on each torus
(`PMAction.SpectralForm.dispersive_rate`). It gives:
- hadronic `Delta alpha` (PMConstants W/Z, about `0.028`);
- the muon's hadronic two-loop term, `−0.042 (α/π)²` (Decay);
- a spectral determination of the strong dressing `h` would test the model inputs `μ*` and `c5`.

## 8. Dressing

- Magnetic moments with the centre-of-mass projection and recoil, and the hyperons with their kaon
  clouds (Σ⁺ and Ξ are about 20% off without them).
- The Toll rule for a virtual pion pair that leaves and returns.
- Lean for the cloud integrals (`PionCloud` takes them from `tools/carrier_pion_cloud.py`).
