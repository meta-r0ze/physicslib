# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## Order of work

Ranked by what waits on it, and not by the size of the miss (scoreboard of e8p).

| Order | Item | What waits on it | Can it start now? |
| --- | --- | --- | --- |
| 1 | What a moving part costs the whole (Λ, below) | Λ mass, both kaon masses, the share of s in the moments of Λ and Ω, and the emission count of the kaon (`f_K`, the K/π ratio) | Yes |
| 2 | The emission counts `1890` and `1593` (HadronTransitions TODO) | `f_π`, `f_K`, K/π, π⁰, and the cloud of `g_A` | The pion can. The kaon waits on 1 |
| 3 | `g_A` beyond the first order of the cloud | The lifetime of the neutron | Waits on the joint spin record |
| 4 | The last terms of p and n | Two terms that data selected. Their masses fit already | No. Waits on the sub-visit operation word (SCOPE) |

The miss of the pion's lifetime is `24` errors of the measurement, but the supplied radiative correction has an error of `0.2 %` of its own, and with it the miss is about `2.3` errors.

## 1. Row terms to derive

Status of every term: OVERVIEW "Row ledger". Work one composite at a time, proton first (its row
matches data to 1e-11, so any change to one of its terms is tested at once). One line per term
that is not derived (D) or a cited reading (C).

### Proton and neutron

Stopped here on the lessons rule (2026-12-21): two runs in a row ended "identify it one level
finer" (`NucleonGross`, `NucleonAllocation`). The common missing object is the sub-visit
operation word (SCOPE). The proton's `−1` is solved since: it was half of a double booking (`chargedReturns`). Covering and reference are cited readings (Row ledger). Open:

- **The neutron's σ/2.** Find what pays it. Data fixes the number (the row matches to 1e-11), and nothing derives it.
  What it is not:
  * Not work in ticks. The proton and the neutron have the same joint routines over all states (HadronAction `JointRoutine.nucleon_ticks`), and at rest their totals are forced and are mirror images (`RestTotal.nucleon_rest`).
  * Not a move inside the cone (`cone_reallocation`).
  * Not electric. Electric work makes the proton dearer, so it has the wrong sign (`ElectricSplit.proton_pays_more`), and it has the factor `α`. The row leaves room for less than `0.005 α` in the neutron.
  * Not the difference of the d and u rows less the electric work, as far as this can be seen. That difference is `4π − 8 = 4.566`, so the electric part would have to be `2.035`. A charge cloud with the radius of the proton gives `1.56` to `1.81`, by its shape. The sign and the size are right and the number is not. The colour rows are also compared only as ratios (`ReadoutScale`).

  **What is found** (HadronAction `OddQuark`). Summed over the five directions, the clock moves `σ/2` with the hops of d and `−σ/2` with those of u. A u and a d can hop together with no step of the clock, and the third quark is left over. So the odd d of the neutron has `σ/2`, and the first d has none.
  **What is open.** The odd u of the proton has `−σ/2`, and its row needs `0`. Derive three things or drop the reading: that the five directions have the same weight, that the hop from left to right is counted and the hop back is not, and that a step back is no credit. The second is against the mirror of u and d (`JointRoutine.mirror`).
  The line of s (`strangeStep = (σ/2) · G`) is not the same half: the link of s has the sum `σ` (`strange_advance`).
  A lead that is not used: with the half-step, Λ still asks for `4.563 ± 0.012`, and the d and u rows differ by `4π − 8 = 4.566`. It was found with the data in view. Against it: the neutron has a d in place of a u too, and its row has `2.5` and not `4.566`.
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
  * **The line of s is a count on the roots.** To go through its eight states and lose none, s needs `172 = DΔ` ticks in all, and a light quark needs `43` (`ParticleAction.QuarkRoutine.strange_least`, `down`, `up`). So the line is there once, `171.030` with the rest of the row (`LightPair.strangeRow_bounds`). The lead `2·DΔ + π` is dropped.
  * **The question is now who owns the other `176.12`.** It is not in the row of s, and it is not one of the neutron's jobs.
  * **Part by part, neutron and Λ differ in one thing**: seven of the eight states of a light part are free to stay, and only four of those of s.
  * Tried: the other parts wait while s is held, and each pays for this. It fails on the kaons. They have one other part and Λ has two, but they ask for more (about three times the row of s beyond it, and Λ once).
  * The parts together (HadronAction `JointRoutine`): light quarks are even and s is odd. So the total of a pion can be zero, and that of a kaon never (`pion_zero`, `kaon_not_zero`). The total of Λ is odd and that of the neutron is even.
  * Next: what a whole pays for a total that can not close, first for the kaon.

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

## The test of a held record

- **The test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. In `MesonLines` a record is an argument and is not built. Build it, or say what is missing.
