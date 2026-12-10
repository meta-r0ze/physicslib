# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md).

The masses in `CompositeMasses` and `MesonMasses` are the paper's proposed ledgers (status `M`):
their values match data; terms are being derived one at a time from the composite. They are
comparison records, not tests of other results.

## 0. Order of work (second zoom-out, 2026-12-10)

**Found elsewhere: PM prices pair effects by counting, not by density.** Two PMAtoms modules already
do what N–Δ and the pair quantities need, one level up the tower:
* `HundRule`: two same-spin electrons never coincide, so same-spin pairs carry no coincidence
  events and need no distinction event; Hund's first rule follows by counting.
* `IsospinLedger` ("The persistence filter on like pairs"): a link of two identical nucleons
  persists only in its antisymmetric spin state (1 of 4); unlike links in all 4. Link weights follow
  the persisting-state counts (`8w/5`, `2w/5`), and so does a symmetry energy.
Both rest on PMAction `CarrierStatistics` (exchange is `−1`) and both are, in substance,
PersistenceMechanics `StateIdentity`: which pair readings a composite holds decides which pair
states persist and which coincidences need a distinction event. The same question, "what does the
composite hold?", is the missing half of the line-part rule (§2: which orientation readings a closed
composite holds). So three open items are one upstream piece:

1. **The held readings of a composite of identical carriers (upstream, first).** For a composite of
   identical fermions with internal labels (colour, spin, flavour), and its boundary orientation: which
   readings it holds (`StateIdentity`), which pair states persist (`CarrierStatistics`), and which
   coincidences cost a distinction event. Home: PMAction, beside `CarrierStatistics`; the pure counting
   in PersistenceMechanics. Then read, one case at a time: electrons (reproduce `HundRule`), nucleon
   links (reproduce `IsospinLedger`'s `4` and `1`), quarks in a colour singlet (colour antisymmetric,
   so spin–flavour symmetric: like pair 3 states, unlike 4), and the orientation orbit (§2).
   Progress (2026-12-10): the closed-composite orientation case is derived
   (`HadronForm.stream_cover_returns`); the distinction rule gives the octet and decuplet spin pattern
   from Δ − N alone (PMAction TODO; `tools/baryon_distinction_count.py`); the absolute price is open.
   Check first: naive state counts do not split N from Δ (same flavours); the split must come from
   which coincidences cost a distinction event in the singlet, and its sign must come out with Δ
   above N (Hund's sign is the opposite for electrons: colour antisymmetry is the difference).
2. **One unit shared over rows** (`symmetric_share`, now in PersistenceMechanics): the pion's
   `1/(ν−χ)`, K⁰'s `χπ/(ν−χ)`, the `1/D` in the proton's `D + 1/D`.
3. **Two currencies are two systems** (substrate per-cell Toll/Margin vs FC's interface reflection
   `a/(1−a)`), and with it the `Δ²` label.
4. **Content and electromagnetism** (`D` per d, `(σ−χ)/χ`, `σ + D`); note IsospinLedger's like/unlike
   split also reads `(σ−χ)/σ` numerically, and the nuclear `σ/2` is the nucleon's `σ/2`
   (`LinkWeights`): item 1 may feed this.
5. **Mesons from scratch**, then **N–Δ** with item 1 in hand. The pair-density item (PMAction TODO,
   "The carriers' interaction inside the cube") is the density route; item 1 is the counting route,
   PM's own; try item 1 first.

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
  cloud's part in Lean.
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

- **Line-part rule.** The orbit is a count of valid returns (`HadronForm.coverReturns_card`), and
  the closed case is now derived (`HadronForm.stream_cover_returns`): a closed composite's binding is
  its boundary's stream coupling, a coherent stream binding reverses every port each refresh (KA
  `WallRestPhase.refresh_reverses`), and a held reading, re-established every refresh, takes one value
  on both orientations (`WallRestPhase.coherent_held_const`): two valid returns. The open case: with
  no marker the refresh returns every port (`no_marker_direction_held`), so the direction can be held:
  one. Left: state in Lean that the nucleon's binding is a coherent `StreamBinding` (its `−πD` is two
  covers) and that a meson's binding has no marker; then `coverReturns` no longer reads `Closes`.
- **Isospin family.** Test any rule for the rests on the Coleman–Glashow relation
  `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` (data: `6.85` against `6.79` MeV) before deriving single rests.

## 3. The binding carries the pair quantities (zoom-out, 2026-12-10)

Three short-distance pair quantities come out too small with three independent carriers in the
cube ground mode: the colour-magnetic contact `⟨δ⟩` (N–Δ, about 4× short with inertia `M/3`) and the
Coulomb `⟨1/r⟩` (isospin splittings, about 4× short). Single-carrier quantities work (`g_A`, the
radius, μ with inertia `M/3`). The tree already says where the pair physics lives: interaction is
the binding, priced as the interface overhead (KA `LineCount.independent_lines_add`), and the
nucleon's binding holds 11 lines of its own besides the 3 part lines
(`MesonLines.nucleon_binding_lines`). The carrier tools model the 3 part lines only. Next: give the
binding its own reading in the cube (what its 11 lines hold, and how they couple the parts), then
recompute `⟨δ⟩` and `⟨1/r⟩` and N–Δ as a difference of binding overheads. (A check, not a rule:
in lines `πΔ`, Δ − N is `3.93` at the pole; Σ* − Σ `2.77`, Ξ* − Ξ `3.12`; no integer pattern.)

Where the binding's lines sit: no module places an interface's own capacity in space. The one
worked case is hydrogen (PMAtoms `HydrogenInterface`): the binding's overhead is the parts'
interaction energy from their own dynamics (the ground level's Rydberg phase). The nucleon analog
checks: the binding, `M_N − 3` lines `= 731.8` MeV, against the three carriers' confinement energy
in the cube, `3E₀ = 719.6` MeV at `a = 0.692` fm (−1.7%; equal at `a = 0.680` fm). So the 11
binding lines read as the carriers' confinement, which the tools already include; the pair
quantities are not extra lines. What the tools lack is the binding's coherence: the parts are
taken independent, while a coherent binding Protocol coordinates them (`ReturnCoordination`:
returns of all parts on one refresh). Explored (2026-12-10): the tree's binding readings are event
savings (the covering `−πD` is the nucleon's binding Protocol, two covers; the tau's is return
coordination, `−D`); they fix when the parts return, not where they sit. The pair density is the
substrate's dynamics (as hydrogen's binding is its Coulomb dynamics): the colour field between the
carriers, which the bag reading leaves out. Moved to PMAction TODO ("The carriers' interaction
inside the cube"); this item waits on it. Tested there with Dirac carriers: the derived-strength string
clusters the carriers but costs about 1.5 GeV; the string the mass allows gains under 10% in `⟨δ⟩`.
The bag reading stands; the pair density is still open.

## 4. Spin–spin and N–Δ

The strange baryons need one spin-dependent term on top of the template; a constituent check with
`σ/2` cells as the strange step gives the six within 1.3% (OVERVIEW). Its strength is N–Δ, which is
still unpriced. Ruled out so far (OVERVIEW, "Colour and the Δ"): colour fluctuations (≤ 32 MeV at
any `β`), one-carrier readouts (equal for N and Δ), a pure N π resonance (needs `a < 0.1` fm). The
pion cloud gives 0–90 MeV. The Δ fails Margin against N π, so it is a hosted transient (OVERVIEW,
scope). Open:
- what prices the Δ's core above the nucleon's (about 170 MeV unaccounted);
- candidate: a whole-level rotor, `Δ − N = 3/(2I)`, blocked on where the `Δ²` events sit in space
  (`r_mass = k·r_p` needs `k = 0.67–0.70`; nothing fixes `k`; the rigid rotor does not fit the
  strange steps 293/191/215 MeV);
- **measured input:** `PMHadronsDecay/PionCloud.lean` takes the Δ 293 MeV above N (`jND`, `jDD`).
  Replace it with a derived value; compare a Δ value with the pole (about 1210 MeV), not 1232.

## 5. Lifetimes

- Done in part (`ChannelClass`): the class of an allowed channel from labels. Left: the photon
  as a `Species` (π⁰ → γγ), the Δ (strong), and "first open" (the class of the lightest allowed
  channel for each species).

## 6. Common colour read scale μ*

`ReadoutScale` reads the colour rows as MS-bar masses `m_q(μ*)` at one common scale. With the E8
`α_s` and PDG masses the rows sit at `μ ≈ 2.61 (s), 2.56 (c), 2.38 (b) GeV`; that is a check, not an
input. Derive `μ*` on E8 (it is not where the E8 `α_s` reaches the lattice `1/π`, `tools/cube_coupling_running.py`: that is `1.76`
GeV). `StrongDressing.h_bounds` carries `μ* ∈ [m_τ, bottomRow]`; the five-loop coefficient
`c5 ∈ [0, 566]` is the other open model input.

## 7. Composites and stability

- `Nucleon` keeps its own `Quark`/`Colour` slot types over the same channels as `Composite`
  (`slotChannel`, `Quark.object`). Fold them into `Composite` if a second user appears.
- One threshold statement for finals that mix catalogue objects and composites (EP `ThresholdStable`
  covers catalogue objects, `Particle.Stable` species; both now check Q/B/L and fermion parity).

## 8. Composite executions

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

## 9. Hadron spectral function (feeds three items downstream)

Physics takes `R(s)` from `e+e-` data (or lattice QCD). PM has the hadron spectrum, so the spectral
function of the vector current is a substrate quantity: a positive sum of poles on each torus
(`PMAction.SpectralForm.dispersive_rate`). It gives:
- hadronic `Delta alpha` (PMConstants W/Z, about `0.028`);
- the muon's hadronic two-loop term, `−0.042 (α/π)²` (Decay);
- a spectral determination of the strong dressing `h` would test the model inputs `μ*` and `c5`.

## 10. Dressing

- Magnetic moments with the centre-of-mass projection and recoil, and the hyperons with their kaon
  clouds (Σ⁺ and Ξ are about 20% off without them).
- The Toll rule for a virtual pion pair that leaves and returns.
- Lean for the cloud integrals (`PionCloud` takes them from `tools/carrier_pion_cloud.py`).
