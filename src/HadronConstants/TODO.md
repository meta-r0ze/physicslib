# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Rests to derive

- **Kaon content (u→d) (2026-12-20).** Settled: under u→d only the light constituent line
  changes (`KaonExecution.KaonIndex = Fin χ ⊕ Fin σ`, `kaon_u_to_d_light_only`,
  `sbar_already_covers_d_extra`): one extra boundary stream, π on the `streamPrice` reading.
  Corrections to the earlier review (2026-12-19), which set the ≈16.70 target:
  (i) The draft K⁺ content contains `−9` (`proposed`, charged line-bearing branch), so the draft
  cancels K⁺'s nine charged returns, as the proton's `−1` cancels its one
  (`nucleon_content`). Only π⁺ pays its returns net. The comparison with data must use the same
  convention, so 16.70 was not a target.
  (ii) `halfTurnShare` is shared over the 14 type-preserving quark channels (`ChannelShares`).
  K⁰ = d s̄ is a type-preserving pair; K⁺ = u s̄ is not. So "the binding is shared, book it in
  both rows" is not forced; `KaonExecution` gives both kaons `strangeExchangeBinding` by
  construction. Derive K⁺'s binding separately.
  Hint only (data): with the local π and the binding on K⁰ only, K⁰ − K⁺ needs
  (K⁰'s other u→d work) − (K⁺'s net charged term) ≈ σ (to 0.005 m_e). That is σ with the returns
  cancelled, or 14 = `quarkChannels` with them paid; the kaon alone cannot separate the two.
  (a) Charged-return offset, zoom-out 2026-12-20: the offsets are bookkeeping, not physics.
  Commit 779c5f0f added `chargedReturns` with values unchanged: the pion's draft content already
  held `σ + D = 9`, which the nine returns replaced, but the proton and K⁺ drafts had no charged
  term, so `−1` and `−9` were added to their contents. `held_return_counts` pays a held reading
  once per valid return, so by that rule alone p pays 1 and K⁺ pays 9. Check against data before
  deleting: the proton row (net charged term 0) matches the measured ratio to about 1e-10, and
  its Toll and Margin selection (`CompositeMassPulls`) moves the row only by multiples of
  `tollTerm` ≈ 1e-5, so the coarse row already matched without a paid return. A paid +1 would
  miss by 5e-4. So either the proton's single valid return (the reference) is owned by its cover
  and paid there, or the rule is incomplete for closed composites. K⁺ has no such constraint (its
  draft coefficients are free). Consequences: the
  nucleon's "(σ+χ)/2 per extra d" is PM-5's σ/2 plus that offset (χ/2 = 1), so the half-support
  reading had no object behind it; the old kaon slope 16.69 also contains the +9. Deleting the
  offsets moves the proton row +1 m_e and K⁺ +9 m_e. Hint only: with the local π per extra d and
  the returns paid, n − p needs ≈ 0.36 m_e more than π, and K⁰ − K⁺ needs ≈ 13.5 m_e of K⁰ work
  beyond its light line and binding. Open: whether a closed cover owns the proton's
  single return; then delete the K⁺ offset (value change) and find the missing kaon work;
  (b) K⁺'s binding; (c) the rest of K⁰'s u→d work beyond the light line. Owner of (b), (c):
  HadronAction §2.
- **Nucleon content (u→d).** The stored (σ+χ)/2 = 3.5 is conditional on a PM-5 half-support
  allocation; no owned operation is priced at half of the 7-element interface support
  (`interface_leg_count`). The one priced change is one extra boundary stream at π
  (`HadronAction.NucleonContent.u_to_d_stream_cost`, `stream_price_ne_half_support`), and even
  that stream price is a reading, since `NucleonInventory.core` keeps stream prices symbolic.
  Hint: π in place of 3.5 lowers n − p by 3.5 − π ≈ 0.36 m_e. The rest-slot gain 2→4 is the same extra
  orientation counted over two spin states (`HadronForm.restSlots`), so the price depends on the
  joint spin record (§2). The Margin repair domain is open.
- **Pion.** Derive the PM-5 intersection credit and one flip workload locally. The flip share is
  the coupling of the derived binding (`pion_content_flip_coupling`); the π⁰ inventory matches the
  row and the π⁺ line is billed (`pionPlus_interface_per_refresh_eq`).
- **Toll and Margin currency (from HadronSubstrate).** Show whether the cell Toll and Margin
  terms (`tollTerm`, `marginTerm`) and the ParticleConstants reflection series and provision
  Margin price the same work; equal pillar names are not a conversion.
  `TollGovernor.emissionWeight` is an event fraction, not a duration floor, and its uniform χ/Δ
  credit is not feedback (PMAtoms reads `governorPerSlot`).
- **Λ.** Derive which content and binding services survive replacement of a light d by s. The
  closed neutral default (`lambda_default_test`) inherits all neutron services.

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
