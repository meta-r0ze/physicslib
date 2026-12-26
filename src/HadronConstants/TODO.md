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

- **Pion upkeep** (HadronAction TODO). Derive the two cells' upkeep, 3.895 per refresh, from the cells' own
  non-Capacity terms. It is not colour work.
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

- **The price of the strange part.** This is all that is left. The jobs that Λ shares with the neutron are settled (`HadronTemplate.shared_jobs`, `kept_row`). The content of the
  second light d goes, since s carries that cover in its own line (`same_cover`). The proposed half-step `(σ/2)α⁻¹ = 342.590` then misses by `2.33` MeV. The data asks for `347.153 ± 0.012`.
  **Lead, not adopted:** `2·DΔ + π = 347.142`, which is `0.006` MeV (one error) away. `DΔ = 172` is the colour line of s (ParticleConstants `row_s`). The `2` would be the two orientations that a moving s covers (`HadronForm.cover_s`), and `π` the
  one stream that s runs more than u (`NucleonContent.u_to_d_stream_cost`, proved there for d).

  | For the lead | Against it |
  | --- | --- |
  | Each part is an object that is in the repo for another reason | It was found with the data in view. A sum of one such base and one such small term hits a random target in about `7` of `100` cases |
  | | The neutron's second d has the same extra stream, and its row needs `5/2` and not `π` (Unit question, above) |
  | | c and b do not follow it: Λ_c needs more than the c row and Λ_b less than the b row |

  **Where can the `2` come from?** Not from the composite: a closed one has two cover returns and an open one has one (`HadronForm.coverReturns_card`), so the kaons would hold less and they hold more. It can come from s itself, which covers both orientations in each composite (`cover_s`, `cover_sbar`). Then the kaons hold `2` as well, and the rest of them, about `353`, has to be spin: the pair of a kaon loses credit when s replaces a light part, and that of Λ does not. `SpinFlip.kaon_eq` gives `330` for this. So the lead is not excluded, and not confirmed.

  Next: derive from the update of s that its line is paid once for each orientation, with no mass put in. If this fails, drop the lead.

## 2. Spin

- **Light flip.** Derive the baryon pair angle and common phase against free part work (HadronAction `PairExchange`), and justify any additive work beyond
  the common singlet (`BaryonTick.on_singlet`) before using three full lines. Establish
  aligned reversal and independent return phases separately for the meson.
- **Unequal parts.** Derive the reversal duty or partial phase from joint dynamics.
  In the binary model the product requires exactly Δ·rᵢrⱼ reversal ticks per return.
  Identify spectator dependence or additional spin work to break the additive gap tie.
- **Signed baseline.** Identify gross work that funds the three-unit subtraction
  per pair, or its compensation elsewhere in the rest row (`strange_baseline_shift`).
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
