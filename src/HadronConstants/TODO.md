# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Rests to derive

- **Kaon content (u→d), split result (2026-12-20).** `KaonExecution.KaonIndex = Fin χ ⊕ Fin σ`
  splits the seven line parts into the χ = 2 constituent lines and the s̄'s σ = 5
  direction-register lines (`kaonIndex_card_occupancy = mesonOccupancy 1`,
  `kaon_lines_partition`). Under u→d only the light constituent line changes
  (`kaon_u_to_d_light_only`, `kaon_u_to_d_only_light_line`): one extra closing orientation =
  one boundary stream, priced `π` per refresh on the existing `streamPrice` reading. The moving
  s̄ already covers both orientations (`sbar_already_covers_d_extra`), so no s̄ register line
  changes. Thus locality gives content `π ≈ 3.14159` m_e per extra light d, not the stored
  content slope `D(σ−π)−χ·halfTurnShare+1/√2+9 ≈ 16.69194` (or the shared-rebooked row-required
  slope ≈ 16.7029). No value was changed; the stored rows remain old K⁰ ≈ 973.8032 m_e /
  497.6124 MeV and K⁺ ≈ 966.1003 m_e / 493.6762 MeV. If one instead takes the derived local
  content `π` and books the shared binding, charge load and hold in both rows, the hypothetical
  rows are K⁰ ≈ 961.9338 m_e / 491.5472 MeV and K⁺ ≈ 967.79225 m_e / 494.54082 MeV (K⁰−K⁺ flips
  to ≈ −5.8584 m_e / −2.9936 MeV); not committed. The remaining ≈ 13.55 m_e gap must be
  rechecked in the shared terms/counts, not in the light line: shared strange-exchange binding
  `−χ·halfTurnShare`, shared open charge load `−α(σ−χ)/χ`, shared hold/strange-step
  `(χ+σ)`/`lineCost`/`strangeStep`, K⁺'s charged returns 9 (`kaon_held_valid_returns`), and the
  old free coefficients/residual `Dπ`, `−1/√2`, `Dσ`, `−σ`, `D(σ−π)+1/√2`. K⁺ still keeps 9
  colour returns. Owner: HadronAction §2.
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
