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
   line": derive it from `MesonLines` and `ModeRecord.single_line_iff`, and say why π⁰ (lines not
   full) still has ρ⁰ − π⁰ at 9 lines. (b) "The pair holds its orientation on every colour state
   exchange allows": derive from `StateIdentity` and `ColourMap`. (c) Heavy parts: read `m_c`, `m_b` as
   parts and test D* − D, B* − B, Σ_c* − Σ_c (heavy–light, `9 r_Q` and `(9/2) r_Q` lines) and
   J/ψ − η_c (heavy–heavy: are its lines full, or is it in the contact regime, PMAtoms
   `Hyperfine`?). (d) The mass scaling `rᵢ rⱼ` is the weakest reading. Data: D_s* − D_s `143.8` ≈
   D* − D `142.0` and B_s* − B_s `48.5` ≈ B* − B `45.4`, where `rᵢ rⱼ` predicts the strange rows
   `0.64×`; and Ξ* − Ξ `215` > Σ* − Σ `191`, where it predicts them equal (`199`). A pair with a
   strange part pays more than `1/m_s` gives when its partner is heavy or strange. K* − K (`+0.1%`)
   and Σ − Λ fit, so the light–strange meson case is right; find the rule that also gives these.
2. **Meson hold and spin.** HadronForm's open composite pays the line part `σℓ` cells (orbit 1):
   K − π hold step `σα⁻¹ = 350.1` MeV. `SpinFlip` gives K − π as `(σ/2)α⁻¹ + (27/4)(1 − r)` lines
   `= 175.1 + 167.1`. Test whether the open composite's second `σ/2` is the spin credit, one
   template for both kinds. First test (2026-12-10): from ρ instead of π, K `+0.11%`, K* `+0.11%`,
   φ `+1.4%`; the pion sits `16` MeV below `ρ − 9` lines (`154.0` against `138.0`). So the spin
   price holds across the vector and pseudoscalar strange mesons, and the pion alone is off. Its
   lines are the only ones not full (`MesonLines.pion0_binding_holds`): place the `16` MeV there.
   The second `σ/2` (`175.1`) and the spin credit step (`167.1`) differ by 4.5%, so they are not
   yet one term; if they are, the orbit-1 line cost of an open composite (`HadronForm.lineCost`)
   double counts the spin.
3. **The nucleon's own spin credit.** In `SpinFlip` the nucleon carries `−3` units, `−9/4` lines
   (`−155` MeV), and the Δ `+9/4`. Place them in `NucleonLedger` (which row holds the spin price?)
   and write the Δ's ledger.
4. **Δ⁺⁺ closure.** `Closes` assigns covers by flavour (u one orientation, d both). Evaluate
   `decide (Closes [u 0, u 1, u 2])`: if u's closing orientation does not depend on its colour,
   Δ⁺⁺ (uuu) gets net cover `(3, 0)` and is booked open, as a meson. The covers are spin-half covers
   (`PairSpin`); find the assignment that closes every baryon and no meson (a per-part orientation
   choice for u closes uuu and leaves every current case unchanged).
5. **One unit shared over rows** (`symmetric_share`, in PersistenceMechanics): the pion's
   `1/(ν−χ)`, K⁰'s `χπ/(ν−χ)`, the `1/D` in the proton's `D + 1/D`.
6. **Two currencies are two systems** (substrate per-cell Toll/Margin vs FC's interface reflection
   `a/(1−a)`), and with it the `Δ²` label.
7. **Content and electromagnetism** (`D` per d, `(σ−χ)/χ`, `σ + D`). The isospin splittings need an
   EM pair energy about 4× the independent carriers' `⟨1/r⟩` (§1); the charged pion's EM self-energy
   is already a count (`σ + D`). Test whether EM pair energies in a hadron are counted like the spin
   flip (lines full), not computed from a density.
8. **Mesons from scratch.**

## 1. The ledger from the three nested systems (main line)

A hadron is a `PersistenceMechanics.Execution.CompositeExecution`: parts, an interface governed by Paper III's
three nested rules (`PersistenceMechanics.CapacityPartitioning`, `ReversibleEncoding`,
`ImpedanceMatching`), and the whole's own record. `NucleonInterface.nucleon` already instantiates it.
The OVERVIEW table "The composite as three nested systems" lists what is placed where. Open, in order:

- **Boundary and binding mechanisms.** Derive the named `NucleonLedger.boundary` and
  `binding` rows. Only these rows contribute to `neutron_minus_proton_systems`.
  The Toll/Margin overhead per tick is positive and below `1/100` (`nucleonBinding_pos`,
  `nucleonBinding_lt`); it does not explain the cone phase carried by the eleven binding lines.
- **Impedance row (electric).** The proton's charge load `−α(D+1/D)` (its flux crosses the boundary,
  `proton_flux_no_floor`) and the neutron's `σ/2` stand in the same slot. Derive the coefficient and
  read `σ/2` as the neutral case, or place it elsewhere. The meson coefficient `α(σ−χ)/χ` is the same
  row for an open composite.
  Leads (2026-12-10): (a) PMAtoms already names `σ/2` the boundary term (`LinkWeights.boundaryWeight`,
  the hetero/homo splitting: `pp = πD`, `pn = πD − σ/2`, `nn = πD + σ/2`), so `σ/2` is this row at
  the nucleus level too; for the nucleon it is the neutron's like (`dd`) pair against the proton's
  (`uu`). (b) `D + 1/D = Z/Z' + Z'/Z` for an impedance ratio `D` (the two-way mismatch sum of
  `ImpedanceMatching`); but the meson's `(σ−χ)/χ = 3/2` has no such form, so this is not
  established. (c) PMAtoms calls `πD` the map weight; here it is the covering (Encoding row,
  Protocol). One label must go.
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
- **One label for `Δ²`.** `PMSubstrate.PersistenceCounts` calls the one-cycle cone "Margin's `Δ²`";
  FC and this library read a held region as Capacity. This is a substrate question; decide it there.
- **Two currencies for Toll and Margin.** The nucleon rests use the substrate cell terms
  (`tollTerm` per leg, `marginTerm`); FC's rows use the per-leg reflection series `a/(1−a)` and
  `margin P`. Find the conversion or the reason they differ.
- **Governor (resolved as no term, 2026-12-10).** FC's row template has a Governor term only for a
  carried row (`−χσΔ`, carried suppression); a row whose branches close has none (the muon). The
  nucleon's branches close (its covering is a holonomy saving), so it has no Governor mass term,
  as the muon has none. Its Governor is the whole's persistence (`TollGovernor.governorPerSlot`).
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
  colour rows (`SingletReference`); `1/(ν−χ)` has the same shape over `ν − χ` channel rows, with the
  opposite sign (an open composite pays where a closed one is credited?). Test both from scratch.

## 2. The template's switches

- **Isospin family.** Test any rule for the rests on the Coleman–Glashow relation
  `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` (data: `6.85` against `6.79` MeV) before deriving single rests.

## 3. N–Δ

- Δ − N is `9/2` lines, `310.6` MeV (`SpinFlip.delta_minus_nucleon`), against `293.1` Breit–Wigner
  and about `271` at the pole. The Δ is a transition (it fails Margin against N π), so its pion
  cloud and the Nπ coupling shift it; derive that shift (`tools/carrier_pion_cloud.py`, `0–90` MeV).
- **Measured input:** `PMHadronsDecay/PionCloud.lean` takes the Δ `293` MeV above N (`jND`, `jDD`).
  Replace it with `SpinFlip.delta_minus_nucleon`.

## 4. Lifetimes

- Done in part (`ChannelClass`): the class of an allowed channel from labels. Left: the photon
  as a `Species` (π⁰ → γγ), the Δ (strong), and "first open" (the class of the lightest allowed
  channel for each species).

## 5. Common colour read scale μ*

`ReadoutScale` reads the colour rows as MS-bar masses `m_q(μ*)` at one common scale. With the E8
`α_s` and PDG masses the rows sit at `μ ≈ 2.61 (s), 2.56 (c), 2.38 (b) GeV`; that is a check, not an
input. Derive `μ*` on E8 (it is not where the E8 `α_s` reaches the lattice `1/π`, `tools/cube_coupling_running.py`: that is `1.76`
GeV). `StrongDressing.h_bounds` carries `μ* ∈ [m_τ, bottomRow]`; the five-loop coefficient
`c5 ∈ [0, 566]` is the other open model input.

## 6. Composites and stability

- `Nucleon` keeps its own `Quark`/`Colour` slot types over the same channels as `Composite`
  (`slotChannel`, `Quark.object`). Fold them into `Composite` if a second user appears.
- One threshold statement for finals that mix catalogue objects and composites (EP `ThresholdStable`
  covers catalogue objects, `Particle.Stable` species; both now check Q/B/L and fermion parity).

## 7. Composite executions

- Mesons: the binding Protocol and labels (in place: `MesonLines.pionPlus_binding_holds`,
  `kaonPlus_binding_holds`, `pion0_binding_holds`). Nucleon: the binding Protocol and the capacity
  value (bracketed by `10 pi`, `NucleonInterface.nucleon_binding_capacity`; sufficient at `Delta`).
  The nucleon's whole is PMAction `Execution.HandoffUpdate` (proton `closed`, neutron `ofWidth`).
- Six-pillar necessity: `MesonMasses`, `CompositeMasses`, `Occupancy` and `TollGovernor` do not
  instantiate `PersistenceMechanics.PillarNecessity.Model` with their own dynamics. `TollGovernor`
  is a record's Toll (boundary weight is not a duration floor) and Governor (cycle credit is not a
  bounded-feedback recurrence). `Occupancy`'s persistence predicate is supplied.
- `StrangeCarrier`: derive the line carrier's occupation of PMConstants `CarrierDirectionRegister`;
  the register's cardinality alone is not a mass or a refresh duty.

## 8. Hadron spectral function (feeds three items downstream)

Physics takes `R(s)` from `e+e-` data (or lattice QCD). PM has the hadron spectrum, so the spectral
function of the vector current is a substrate quantity: a positive sum of poles on each torus
(`PMAction.SpectralForm.dispersive_rate`). It gives:
- hadronic `Delta alpha` (PMConstants W/Z, about `0.028`);
- the muon's hadronic two-loop term, `−0.042 (α/π)²` (Decay);
- a spectral determination of the strong dressing `h` would test the model inputs `μ*` and `c5`.

## 9. Dressing

- Magnetic moments with the centre-of-mass projection and recoil, and the hyperons with their kaon
  clouds (Σ⁺ and Ξ are about 20% off without them).
- The Toll rule for a virtual pion pair that leaves and returns.
- Lean for the cloud integrals (`PionCloud` takes them from `tools/carrier_pion_cloud.py`).
