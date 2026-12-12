# PMHadrons — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Decay items are in [PMHadronsDecay](../PMHadronsDecay/TODO.md). Constants
and per-line/per-part coefficients are in [PMHadronConstants](../PMHadronConstants/TODO.md).

The masses in `CompositeMasses` and `MesonMasses` are the paper's proposed ledgers (status `M`):
their values match data; terms are being derived one at a time from the composite. They are
comparison records, not tests of other results.

**Order.** Next: Reversible Encoding — a part's share in a heavy whole (shares are read from the
whole; §0 item 1(d)).

## 1. Composite frame

A hadron is a `PersistenceMechanics.Execution.CompositeExecution`: parts, an interface governed by
Paper III's three nested rules (`PersistenceMechanics.CapacityPartitioning`,
`PersistenceMechanics.ReversibleEncoding`, `PersistenceMechanics.ImpedanceMatching`), and the
whole's own record. `NucleonInterface.nucleon` already instantiates it. The OVERVIEW table "The
composite as three nested systems" lists what is placed where. Shares are read from the whole, not
defined per part (§0 item 1(d)).

## 2. Capacity Partitioning

- **Closed hold reading.** The vacuous global admission premise is repaired:
  `ClosedHold.admitted_covers` and FC `forced_fresh_bounded` give fresh regulation through
  `topTier`, keeping only `TierPersistence` explicit. The bounded coverage follows from the
  specified `admitted` and support dimensions. Still derive the physical identification of
  `Closes` with an owned spherical boundary and the actual displacement/update law:
  `no_flux_admissible` proves zero-incident transfer admissibility, not independent boundary
  displacements. Support typing alone supplies exclusions, not a noise law.

- **Meson hold and spin.** Left: (a) the kaon ledgers (`HadronForm.kaonPlus_template`,
  `kaon0_template`) book the strange step (`PMHadronConstants.Units.strangeStep`, 175.1 MeV) but
  name no spin term; `SpinFlip.kaon_eq` has one, `(27/4)(1 − r)` lines (167.1 MeV). Find where that
  spin term sits in the kaon rests (`HadronRest.restKaonPlus`, `restKaon0`), or whether it is
  missing.
- **The nucleon's held spin.** The "−3 units, −9/4 lines credit" is a zero-point artifact:
  `SpinFlip` prices `σᵢ·σⱼ`, and the reference `Σσᵢ·σⱼ = 0` is not a pair state (pairs are `−3`
  or `+1`). By `PairSubRecord` an aligned pair holds one orientation and a spin-0 pair none, so the
  variable is the aligned-pair count `a = Σ (σᵢ·σⱼ + 3)/4`. For three spin-½ parts it is an operator
  with a sharp value: `a = 3/2` at total spin ½ (nucleon), `a = 3` at spin 3/2 (Δ). Held spin:
  nucleon `+9/2` lines (310.6 MeV), Δ `+9` lines; Δ − N unchanged. So the nucleon holds spin inside
  its ledger (no credit); the ledger sums to the nucleon with no spin row, so the 9/2 lines sit in
  the binding (14 lines: 3 part + 11 binding; the rest is about 9.1 lines). Reading still under
  test: levels and occupancy differ. The nucleon reserves the Δ's 9 spin levels and occupies 9/2.
  Δ⁺⁺ and Δ⁻ wait on the boundary coefficient (§1).
- **N–Δ.** Δ − N is `9/2` lines, `310.6` MeV (`SpinFlip.delta_minus_nucleon`), against `293.1`
  Breit–Wigner and about `271` at the pole. The Δ is a transition (it fails Margin against N π), so
  its pion cloud and the Nπ coupling shift it; derive that shift (`tools/carrier_pion_cloud.py`,
  `0–90` MeV).


## 3. Reversible Encoding

- **Heavy parts.** Read `m_c`, `m_b` as parts and test D* − D, B* − B, Σ_c* − Σ_c (heavy–light,
  `9 r_Q` and `(9/2) r_Q` lines) and J/ψ − η_c (heavy–heavy: are its lines full, or is it in the
  contact regime, PMAtoms `Hyperfine`?).
- **The mass scaling `rᵢ rⱼ` is the weakest reading.** Data: D_s* − D_s `143.8` ≈ D* − D `142.0` and
  B_s* − B_s `48.5` ≈ B* − B `45.4`, where `rᵢ rⱼ` predicts the strange rows `0.64×`; and
  Ξ* − Ξ `215` > Σ* − Σ `191`, where it predicts them equal (`199`). A pair with a strange part pays
  more than `1/m_s` gives when its partner is heavy or strange. K* − K (`+0.1%`) and Σ − Λ fit, so
  the light–strange meson case is right; find the rule that also gives these. Tested (2026-12-10,
  `tools/spin_scaling_tests.py`): "the heavier part's ratio only" gives Ω_c* − Ω_c `71.0` against
  `70.7` and D_s* ≈ D* (data), but Ω `+2.8%`, φ `+3.4%`; the product keeps Ω, φ and misses the heavy
  rows. φ − η_s (lattice η_s `688.5`) needs `r^1.41` for an `s s̄` pair. So no single power of the
  parts' ratios: heavy–light and strange–strange are two cases, or the price depends on the whole as
  well (Ξ* − Ξ > Σ* − Σ is a three-body effect for any pair rule). Status (2026-12-12): shares read
  from the whole do not fix it. Two tests: heavy share = meson − light share (data over prediction
  D 1.14, D_s 1.22, B 1.16, B_s 1.26), and each part = its FC row plus half the binding (K 0.39,
  D 1.41, D_s 1.76, B 1.04, B_s 1.46, J/ψ 4.3). Both fail, and a whole-share price also conflicts
  with "Magnetic inertia" below (the spin-averaged `Σ_c − Λ_c` is near the nucleon's light flip,
  rejecting the tested whole-share suppression without selecting an own-mass law). The open question is that scale: the price uses a part's
  own mass (the moment `1/m`, a borrowed reading), but a part has no isolated mass reading (FC
  `ReadoutScale`). Derive what in a part's record sets the occupancy of its held-orientation levels
  (`PairSubRecord`, `CapacityPartitioning.occupied_le_reserved`) before trying another scaling rule.
- **FC-row occupation tests (2026-12-12).** `tools/spin_level_occupancy.py` tests nine stated
  demand/line-count readings on all meson and baryon steps, plus the existing signed Omega ledger.
  No rule survives. Faster-part inverse drift gets heavy-part-only dependence but gives D*−D
  41.6 and B*−B 9.1 MeV (comparisons 142 and 45.4); a ratio of FC demands gives K*−K 22.8
  (398). Integer counts 1, 2, 15, 69 for l, s, c, b are only minimal aggregate-capacity readings,
  not derived internal phase spectra. A universal additive pair price predicts identical Σ*−Σ
  and Ξ*−Ξ (191 versus 215 in the comparison). Derive the orientation's own drift/demand and
  service allocation, including the spectator or a spin-dependent whole term. Neither Margin
  nor Governor currently supplies that map. Stop formula guessing; no new Lean occupation law.
- **Magnetic inertia.** In place as `MagneticShare` (core moments `3` and `−2 m_p/m_n`, with the
  named reading that a probe reads each part at the whole's share). Left: derive that reading from
  the interface (the parts have no mass reading of their own, FC `ReadoutScale`), and the pion
  cloud's part in Lean. Constraint: the spin-averaged `Σ_c − Λ_c` is approximately the nucleon's
  light flip;
  a whole-share suppression would make it about 7× smaller. This rejects that share reading
  but does not prove a part has an isolated mass or selects a moment `1/m`. The light share
  `(m_p + m_n)/6` is the nucleon's convention; derive the local orientation response. Check the
  moments' reading with the heavy baryons.
- **Lambda's rest (`lambda0_mev`).** Derive the `uds` reference, boundary/content and
  electromagnetic response, and binding overhead. The exported value is only hold plus covering.
  Common spin cancellation in Lambda minus N does not cancel all other rows:
  `SpinFlip.lambda_template_rest` retains the mean nucleon rest, and `lambda_rest_systems` locates
  it in reference/boundary/binding. That inheritance is not a derived Lambda interface law. Its
  first test adds only the certified shift `lambda_inherited_rest_mev`; it does not close the
  discrepancy (`tools/diagnostics/lambda_rest.py`, comparison only). Derive the Lambda-specific
  execution before adding a `HadronRest` row or changing the export. Do not choose a term from the
  measured residual. This depends on the boundary/binding mechanisms below and the content/EM rule
  below.

## 4. Impedance Matching

- **Boundary and binding mechanisms.** Derive the named `NucleonLedger.boundary` and `binding` rows.
  Only these rows contribute to `neutron_minus_proton_systems`. The Toll/Margin overhead per tick is
  positive and below `1/100` (`nucleonBinding_pos`, `nucleonBinding_lt`); it does not explain the cone
  phase carried by the eleven binding lines.
- **Charge, content and electromagnetism.** The proton's charge load `−α(D+1/D)` (its flux crosses
  the boundary, `proton_flux_no_floor`) and the neutron's `σ/2` stand in the same slot. Derive the
  coefficient and read `σ/2` as the neutral case, or place it elsewhere. The meson coefficient
  `α(σ−χ)/χ` is the same row for an open composite. Leads (2026-12-10): (a) PMAtoms already names
  `σ/2` the boundary term (`LinkWeights.boundaryWeight`, the hetero/homo splitting: `pp = πD`,
  `pn = πD − σ/2`, `nn = πD + σ/2`), so `σ/2` is this row at the nucleus level too; for the nucleon it
  is the neutron's like (`dd`) pair against the proton's (`uu`). (b) `D + 1/D = Z/Z' + Z'/Z` for an
  impedance ratio `D` (the two-way mismatch sum of `ImpedanceMatching`); but the meson's
  `(σ−χ)/χ = 3/2` has no such form, so this is not established. (c) Settled: PMAtoms's `πD` is the
  covering (`LinkWeights.coveringWeight`, nucleus subsystem N2), the same Encoding-row Protocol
  saving as here. The paper's split is not the physical one (test, `tools/isospin_splittings.py`). In
  the ledger `σ/2 = 1.278` MeV and the proton's charge load is `0.016` MeV; physically n − p is
  about `+2` MeV of d−u content and about `−0.8` MeV of electromagnetism (lattice and Cottingham). So
  only the sum matches. Rebuilt as content `δ·(#d)` plus the carriers' electromagnetic pair energy
  (Coulomb and magnetic, same carrier and inertia `M/3`): EM n − p = `−0.41` MeV, `δ = 1.70` MeV from
  n − p, and then Σ⁻ − Σ⁺ = `4.0` (data `8.08`), Ξ⁻ − Ξ⁰ = `2.7` (data `6.85`). The data need
  `α⟨1/r⟩ = 5.5` MeV; the independent carriers give `1.36`. Lead: the boundary row is
  electromagnetism plus content (2026-12-10). Read each isospin step as lattice QCD+QED splits it:
  π⁺ − π⁰ is almost all electromagnetic (lattice `4.60(20)` MeV). The ledger's charged-pion terms
  `σ + D = 9 mₑ = 4.599` MeV are that self-energy; `−α(σ−χ)/χ` is a small correction. n − p = (one
  more d) − (proton self-energy). With content `D mₑ = 2.044` MeV and self-energy
  `(σ−χ)/χ − α(D + 1/D) = 1.469 mₑ = 0.750` MeV, n − p is `D − (σ−χ)/χ + α(D+1/D) = σ/2 +
  α(D+1/D)` (since `D − (σ−χ)/χ = σ/2` at the E8 values), the ledger exactly. Comparison: content
  `2.05(30)` MeV and self-energy `0.76(30)` MeV from the measured difference with the Cottingham
  estimate; BMW's lattice gives `2.52(29)` and `1.00(16)`. So `σ/2` is not one term: it is the d
  content less the proton's self-energy, and the meson's `(σ−χ)/χ` reappears as the proton's leading
  self-energy count. Open: why `D` per d and `(σ−χ)/χ` for the proton (a derivation, not a match), and
  the kaons (their content step is not the nucleon's: lattice puts K⁺ − K⁰ at about `−6` MeV of
  content and `+2` of EM). The content per d is not universal across baryons (Σ⁻ − Σ⁺ is mostly
  content, about 4 MeV per d), so `D` is the nucleon's value, not a quark mass.
- **Isospin family and Coleman–Glashow.** The Coleman–Glashow relation
  `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` (data: `6.85` against `6.79` MeV) holds for every one-body plus
  pairwise rule (`ColemanGlashow.coleman_glashow`), so it tests only terms that are not sums over
  pairs. Use the decuplet isospin steps to test pairwise rules instead. The test (2026-12-10): per
  pair `Q_iQ_j(C + M σᵢ·σⱼ rᵢrⱼ)` with content `δ` per d. The octet steps fit any `M`
  (Coleman–Glashow holds for every pairwise rule): `C ≈ 5.5` MeV `≈ 11 α` lines when the spin price
  ignores `m_d − m_u`, `≈ 2.9` when it scales with it. Both give Δ⁰ − Δ⁺⁺ negative (data `+2.7(3)`):
  the decuplet isospin steps are the test, and the Coulomb term must be smaller in the Δ than in the
  nucleon. A pairwise rule fixes two of the three decuplet steps
  (`ColemanGlashow.decuplet_third_difference`: `Δ⁻ − 3Δ⁰ + 3Δ⁺ − Δ⁺⁺ = 0`); the octet's
  Coleman–Glashow relation holds for any pairwise rule (`coleman_glashow`).

## 5. The whole's record and stability

- `Nucleon` keeps its own `Quark`/`Colour` slot types over the same channels as `Composite`
  (`slotChannel`, `Quark.object`). Fold them into `Composite` if a second user appears.
- One threshold statement for finals that mix catalogue objects and composites (EP `ThresholdStable`
  covers catalogue objects, `Particle.Stable` species; both now check Q/B/L and fermion parity).
- Mesons: the binding Protocol and labels (in place: `MesonLines.pionPlus_binding_holds`,
  `kaonPlus_binding_holds`, `pion0_binding_holds`). Nucleon: the binding Protocol and the capacity
  value (bracketed by `10 pi`, `NucleonInterface.nucleon_binding_capacity`; sufficient at `Delta`).
  The nucleon's whole is PMAction `Execution.HandoffUpdate` (proton `closed`, neutron `ofWidth`).
- Six-pillar necessity: `MesonMasses`, `CompositeMasses`, `Occupancy` and
  `PMHadronConstants.TollGovernor` do not instantiate `PersistenceMechanics.PillarNecessity.Model`
  with their own dynamics. `PMHadronConstants.TollGovernor` is a record's Toll (boundary weight is
  not a duration floor) and Governor (cycle credit is not a bounded-feedback recurrence).
  `Occupancy`'s persistence predicate is supplied.

## 6. Mesons

- **Mesons from scratch.** Derive the meson rows from scratch, one meson at a time from π⁰: hold `χ`
  cells, the pair's own singlet reference (Encoding), the binding (an open composite: holonomy or
  return coordination?), the boundary (electromagnetism, content). π⁰'s remainder after the hold is
  `−9.929 mₑ` (data `±0.001`). K⁺'s `+Dπ` is the one left over by the covering rule. The other rest
  terms (`−χσ`, `1/(ν−χ)`, `−σ`, `Dσ`, `Dπ`, `−1/√2`, `−2π/(ν−χ)`) are the paper's fitted forms:
  splitting their integers into system terms is not evidence (`−χσ = −10` splits many ways).
  The 14 channels in `1/(ν−χ)` and `−2π/(ν−χ)` are derived: one unit and the half-turn shared over the
  type-preserving quark channels (`PMHadronConstants.ChannelShares`; `HadronRest.kaonDoubleLeak_eq_s12`:
  K⁰'s leak is `−χ·s₁₂`). Open readings: why the pion carries one unit share (an open composite pays
  where a closed one, the nucleon's `−1/D`, is credited?) and why K⁰ carries `−χ` half-turn shares (two
  legs?). `−χσ`, `−σ`, `Dσ`, `Dπ`, `−1/√2` remain fitted forms.
- **π⁰'s 16 MeV.** Spin 0 holds no orientation and reserves none of the vector's spin levels.
  This removes a spin demand but does not determine the pion's other occupied lines. The
  isospin-mean ρ−π comparison exceeds 9 lines by about 16 MeV (π⁰ alone by about 19 MeV).
  Derive the difference in binding/reference/boundary or the vector transition readout;
  `MesonLines.pion0_binding_holds` alone does not allocate that residual.
- **Flavor-neutral mesons.** Vector `q q̄` pairs cannot annihilate into one colour field quantum
  (colour), so ω ≈ ρ and φ is pure `s s̄`, as data show; pseudoscalars mix (η, η′). One annihilation
  amplitude with `SpinFlip`'s η_s (`762`) does not give both η and η′ (`tools/spin_scaling_tests.py`);
  with the lattice η_s (`688.5`) it does. Waits on item 1(d).

## 7. Downstream feeds

- **Hadron spectral function.** Physics takes `R(s)` from `e+e-` data (or lattice QCD). PM has the
  hadron spectrum, so the spectral function of the vector current is a substrate quantity: a positive
  sum of poles on each torus (`PMAction.SpectralForm.dispersive_rate`). It gives: hadronic
  `Delta alpha` (PMConstants W/Z, about `0.028`); the muon's hadronic two-loop term, `−0.042 (α/π)²`
  (Decay); a spectral determination of the strong dressing `h` would test the model inputs `μ*` and
  `c5`.
- **Dressing.** Magnetic moments with the centre-of-mass projection and recoil, and the hyperons
  with their kaon clouds (Σ⁺ and Ξ are about 20% off without them). The Toll rule for a virtual pion
  pair that leaves and returns. Lean for the cloud integrals (`PionCloud` takes them from
  `tools/carrier_pion_cloud.py`).
