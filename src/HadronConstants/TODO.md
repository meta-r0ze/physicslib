# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Row terms to derive

Status of every term: OVERVIEW "Row ledger". Work one composite at a time, proton first (its row
matches data to 1e-11, so any change to one of its terms is tested at once). One line per term
that is not derived (D) or a cited reading (C).

### Proton and neutron

Stopped here on the lessons rule (2026-12-21): two runs in a row ended "identify it one level
finer" (`NucleonGross`, `NucleonAllocation`). The common missing object is the sub-visit
operation word (SCOPE). Covering and reference are cited readings (Row ledger). Open:

- **Unit question.** One premise for the proton's −1 (electric refresh reuse) and the
  neutron's σ/2 (a net change of gross work or credit; fixed-cone moves cancel,
  `cone_reallocation`). Data fixes the answer (rows match to 1e-11); nothing derives it. Δ⁺
  inherits it.
- **Toll legs and Margin divisors (S).** The cell and particle currencies differ
  (`reflection_exceeds_cell`; `margin_currency_iff`: equal only at provision Δ·j). They stay
  data-selected unless a composite Toll or Margin event is derived.

### Pions

- **Pion colour service law** (HadronAction TODO). Show that the
  owned word discharges 2·upkeep over the refresh without supplying the price
  as overhead or charging the shared colour tour again for π⁺. Derive the
  constituent budgets independently of the row.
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

- **Spin service law.** Identify the scheduled exchange on the shared carrier state,
  the owned operation per held colour return and its demand w. Derive how the joint
  triplet weight couples to that work. `NucleonSpin.flip_account` needs w = line·rᵢrⱼ
  for the current price. `same_visits` leaves w free at fixed ownership and timing.
  Constraints: a universal additive pair-only price forces Σ*−Σ = Ξ*−Ξ; cheap demand-ratio tests
  fail (`tools/spin_level_occupancy.py`). `flipPrice`'s product is a borrowed reading.
- **Δ.** Derive the charge-dependent Δ boundary terms.
- **Vector versus pseudoscalar.** Derive the difference in non-spin work.

## 3. Constituents across tiers

- Admit s, c and b records on the common hadron clock. Decide whether a multi-line constituent is
  a lower composite. A ParticleConstants support tier ("line") is not one principal-phase line.

## 4. Probes

- **MagneticShare.** Derive the probe operator, inertia and allocation (the μ_Λ core is 7 standard deviations off).

## Uniform-share audit follow-up (2026-12-21)

- `CompositeTemplate.proposed` uses `ChannelShares.unitShare` / `halfTurnShare` directly, and
  `Units.inverseD` hard-codes the singlet reference share `-1/D`; neither use carries the required
  transitive colour-channel or quark-channel group. `NucleonLedger.reference_eq_share` and
  `NucleonBooking.row_from_operations` only pass the full-permutation `hsym` premise forward.
  `MagneticShare.part_share` is conditional on `Equiv.Perm (Fin 3)`, while the moment formulas
  hard-code `M/3` and `/6` without a symmetry proof. These are the missing physical transitivity
  premises; no values were changed. See `tools/premise_audit.md` §2.
