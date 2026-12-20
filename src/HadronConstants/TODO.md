# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Row terms to derive

Status of every term: OVERVIEW "Row ledger". Work one composite at a time, proton first (its row
matches data to 1e-11, so any change to one of its terms is tested at once). One line per term
that is not derived (D) or a cited reading (C).

### Proton and neutron

- **Proton content −1 (O).** Added in 779c5f0f. By `held_return_counts` the proton pays its one
  valid return, and the row matches data only with the net charged term 0. Prove whether the
  closed cover owns that return (it is the reference state the cover re-establishes every
  refresh); if so, the −1 is the cover's, not an offset. If not, the rule is incomplete for
  closed composites.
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
