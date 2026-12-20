# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Rests to derive

- **Kaon branch ownership (resolved 2026-12-19).** The binding coupling is derived
  (`HadronAction.KaonExecution.strangeExchangeBinding`, `halfTurnShare = π/14 = CKM.s12`), shared
  into both kaon rows as `ProposedCoefficients.bindingCoupling` (`kaon_binding_coupling`); the
  open charge load `−α(σ−χ)/χ` is also shared (`kaon_charge_load`). K⁺'s charged line bills the
  nine returns less the loop load (`kaonPlus_interface_per_refresh_eq`); a charged-only line is
  insufficient for `kaonPlusOverhead` (`kaonPlus_charged_line_only_insufficient`). The moving s̄'s
  held readings do not separate colour states (`KaonExecution.kaon_held_valid_returns`), so the
  valid colour-return count remains **9** (`chargedReturns_kaonPlus`).
- **Content per extra light d (derived rule).** The owned held support is `σ + χ = 7`: interface
  legs on a closed composite (`closed_content_support`, `neutron_content_support`), and the
  `χ + σ` line occupancy on a line-bearing kaon (`kaon_content_support`,
  `StrangeCarrier.kaon_occupancy`). One extra closing orientation carries half of that support:
  `contentPerExtraLightD = (σ+χ)/2` on closed or line-bearing composites and `0` on an open
  line-free composite (`contentPerExtraLightD_active`, `contentPerExtraLightD_inactive`). This
  gives one rule across π, N and K: π 0 (`pion_content_perLightD`), N 3.5
  (`nucleon_content_perLightD`), K 3.5 (`kaon_content_perLightD`; K⁰ 3.5, K⁺ 0 in
  `kaon_content`). All four old free kaon coefficients (`Dπ`, `−1/√2`, `Dσ`, `−σ`) are deleted.
  Narrow premise: the library proves the support cardinality 7 but does not price a held wire or
  the one extra closing orientation at 1/2; that half-support owner rule is the premise.
- **Kaon re-booking consequence (committed).** Both rows now share the hold/strange-step, binding
  coupling and charge load. Old rows were K⁰ ≈ 973.8032 m_e / 497.6124 MeV and K⁺ ≈ 966.1003 m_e
  / 493.6762 MeV; the derived rows are K⁰ ≈ 962.2923 m_e / 491.7303 MeV and K⁺ ≈ 967.7923 m_e
  / 494.5408 MeV. The derived rule reverses the observed K⁰−K⁺ ordering (+3.936 MeV measured,
  −2.811 MeV derived) and moves K⁰/K⁺ off their measured values by −5.88 MeV / +0.864 MeV; the
  old agreement was carried by the four free coefficients. No fitting was done. Open: the split
  of the seven line indices into χ base vs σ register, the s̄ direction-register local service
  word, and Λ's own content/binding services.
- **Pion.** Derive the PM-5 intersection credit and one flip workload locally. The flip share is
  already the coupling of the light open q q̄ binding (`HadronAction.PionExecution.openPairBinding`,
  `pion_content_flip_coupling`). The π⁰ refresh inventory matches the row
  (`MesonLines.pion0_inventory_row`), the π⁺ line is billed at `pionPlus_interface_per_refresh_eq`
  and its nine colour returns fit one line on three ticks (`pionPlus_colour_return_fits`,
  `pionPlus_colour_return_three_ticks`). Open: the local derivation of the workload and credit,
  which three ticks carry the returns, and whether the refresh landing is the paid ninth return or
  the refresh event (`pionPlus_colour_return_registered_card` counts eight non-refresh events).
- **Nucleons.** The content per extra light d is half the owned interface support
  (`closed_content_support`, `neutron_content_support`); the absolute σ/2 content of n, the −1
  proton return and the Margin repair domain remain supplied/conditional.
- **Toll and Margin currency (from HadronSubstrate).** Show whether the cell Toll and Margin
  terms (`tollTerm`, `marginTerm`) and the ParticleConstants reflection series and provision
  Margin price the same work; equal pillar names are not a conversion.
  `TollGovernor.emissionWeight` is an event fraction, not a duration floor, and its uniform χ/Δ
  credit is not feedback (PMAtoms reads `governorPerSlot`).
- **Λ.** Reusable pieces: `contentPerExtraLightD_active` (closed support half = 3.5),
  `ProposedCoefficients.bindingCoupling`, the shared hold/lineCost (`lineParts_lambda0 = 1`) and
  the open charge-load slot. The closed neutral default (`lambda_default_test`) still copies the
  neutron interface and adds `strangeStep`; Λ's own content, binding and strange-exchange service
  are not derived.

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
