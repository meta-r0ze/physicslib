# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Row terms to derive

Status of every term: OVERVIEW "Row ledger". Work one composite at a time, proton first (its row
matches data to 1e-11, so any change to one of its terms is tested at once). One line per term
that is not derived (D) or a cited reading (C).

### Proton and neutron

- **Proton content −1 (O), cover check (2026-12-20).** Added in 779c5f0f. Checked: the closed
  cover does **not** own the proton's single charged return. `closed_cover_returns` gives the
  cover two valid orientation returns, while the colour-blind electric reading has one valid
  colour return (`baryonColours_card`, `chargedReturns_proton`); `heldReading`/`coverReturns` is
  orientation, `cover_word`/`coverBinding` acts on port streams, not a colour singlet. The named
  cover/reference prices `covering = −πD` and `reference = −1/D` are not `−1`
  (`proton_cover_not_charged_return`), and charged returns are interface operations
  (`ElectricReader.total_charge_not_partwise`). The `−1` offset therefore remains unowned; the
  row is unchanged (`net charged term 0`). Narrowest premise to close: a PM price for the
  reference-only colour-singlet return — either zero-priced/not billed as a charged return, or a
  named owned cover/interface operation carrying `−1`. Without it, deleting the offset raises
  the proton row by `+1 m_e` (not committed).
  Lead (2026-12-20): the fermion rows already drop one unit from every record above the
  reference (`ParticleConstants.RowTemplate.row`: "held provision less the unit, unit kept only
  at tier 0"; `UnitSubsumption.ConfigurationImpliesExistence`). The composite row has no such
  term. If composites drop the unit too, the proton needs no offset, but every composite row
  falls by 1 unless its content carries +1: the neutron would need σ/2 + 1 = (σ+χ)/2, and the pion
  content −χσ + 1/14 + 1. So one unit question fixes the proton offset, the neutron content and
  the pion content together. Settle it once for all composites.
  Inheritance: the neutron and Δ⁰ and Λ are closed neutral and book no charged return either
  way; Δ⁺ inherits the proton's charged-return rule/premise; Δ⁺⁺/Δ⁻ (not yet rowed) would inherit
  the same closed-charged rule; if the cover-owned reading were adopted instead, all closed
  singlet returns would share the cover's status, charged Δ⁺ included.
- **Neutron content σ/2 (P).** PM-5. The owned u→d change is one extra boundary stream, π on the
  `streamPrice` reading (HadronAction `NucleonContent`); hint: n − p then needs ≈ 0.36 m_e more.
  The rest-slot gain is the same orientation over two spin states (`HadronForm.restSlots`), so
  the price may depend on the joint spin record (§2).
- **Reference −1/D (P).** Derive the total, the symmetry and the funding (HadronAction §5).
- **Toll legs σ / σ−χ (S).** Candidate reading: configuration wires. Derive it, and show whether
  the cell Toll and Margin and the ParticleConstants reflection series price the same work.
- **Margin divisor χ / 1 (S).** Derive the divisor and the Margin repair domain.

### Pions

- **Content −χσ (C, PM-5 MAP intersection) and one flip per cycle.** Derive the intersection
  credit and the flip workload locally. The flip share is the derived binding coupling.

### Kaons (after the nucleons)

- **K⁺ offset −9 (O).** Delete it (value change, +9 m_e). Hold until K⁺'s binding and the K⁰ work
  below are derived, so the kaon rows change once.
- **Binding.** `halfTurnShare` is over the 14 type-preserving quark channels; K⁰ = d s̄ is
  type-preserving, K⁺ = u s̄ is not. Derive K⁺'s own binding (HadronAction §2).
- **u→d.** Settled: only the light line changes, one stream at π (`kaon_u_to_d_light_only`).
  Hint: with the returns paid and the binding on K⁰ only, K⁰ − K⁺ needs ≈ 13.5 m_e more K⁰ work.
- **Draft content −σ, Dσ, Dπ, −1/√2 (P)** and the **line cost σ/2·G (P).** Replace with derived
  terms. The re-booking lemmas (`kaon_rebooked_*`) assume the binding is shared; recheck them.

### Λ

- Derive which content and binding services survive replacing a light d by s. The default
  (`lambda_default_test`) copies every neutron service and misses by about 1 MeV.

## 2. Spin

- **Joint spin record.** Decide whether it is whole-held or a pair subsystem; derive its candidate
  space, update and demand (`E8Action.PairSubRecord`: 3/9 held states, levels reserve capacity).
  Constraints: a universal additive pair-only price forces Σ*−Σ = Ξ*−Ξ; cheap demand-ratio tests
  fail (`tools/spin_level_occupancy.py`). `flipPrice`'s product is a borrowed reading.
- **Δ.** Derive the charge-dependent Δ boundary terms.
- **Vector versus pseudoscalar.** Derive the difference in non-spin work.

## 3. Constituents across tiers

- Admit s, c and b records on the common hadron clock. Decide whether a multi-line constituent is
  a lower composite. A ParticleConstants support tier ("line") is not one principal-phase line.

## 4. Probes

- **MagneticShare.** Derive the probe operator, inertia and allocation (the μ_Λ core is 7 standard deviations off).
