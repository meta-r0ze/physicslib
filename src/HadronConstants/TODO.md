# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Rests to derive

- **Kaon branch ownership.** The binding coupling is derived (`HadronAction.KaonExecution.strangeExchangeBinding`,
  `halfTurnShare = π/14 = CKM.s12`; `kaon0_content_binding_coupling`); K⁺'s charged line bills
  the nine returns less the loop load (`kaonPlus_interface_per_refresh_eq`), but a charged-only
  line is insufficient for `kaonPlusOverhead` (`kaonPlus_charged_line_only_insufficient`).
  `kaon_content` decomposes into `kaonContentResidual = D(σ−π)+1/√2` (unowned), charged returns
  (interface), and `−χ·J.re` (binding). Open: the owner/price of `kaonContentResidual`, the split
  of the seven line indices into χ base vs σ register, and the s̄ direction-register service word.
- **Kaon review (2026-12-19).** Checked. The moving s̄'s held readings (`HadronForm.heldReading`
  orientation, the `σ=5` direction register) do not depend on the colour state
  (`KaonExecution.kaon_held_valid_returns`), so K⁺'s valid colour-return count remains **9** and
  the charged term is unchanged (`chargedReturns_kaonPlus`). The shared binding coupling
  `−χ·halfTurnShare` and shared open charge load `−α(σ−χ)/χ` must both appear in both kaon rows;
  the old contrast `kaon_content_owner_decomp` books the binding only in K⁰. Re-booking both rows
  consistently forces a value change (not committed):
  K⁰ rest 14.5512 → 16.6810 (+2.1298), K⁺ rest 6.8483 → 8.5403 (+1.6919);
  row masses change by the same amounts. The consistent content per extra light d is
  `kaonContentPerLightD = D(σ−π)+1/√2+chargedReturns` ≈ 17.141 (old content slope 16.692).
  Per-extra-light-d values remain 0 (π), 3.5 (N), 17.141 (K): no single rule exists from the
  switches. Unconstrained proposed kaon coefficients: `Dπ`, `−1/√2`, `Dσ`, `−σ` (all four are
  free entries of `CompositeTemplate.proposed`). The old rows match the measured K⁺ and K⁰ to
  about 0.003 m_e (966.100 vs 966.102; 973.803 vs 973.800), and the re-booking moves them off by
  +1.69 and +2.13 m_e. So the old agreement is carried by the four free coefficients: the kaon
  rows are not a test of the template until the kaon content is derived. The old coefficients
  were draft guesses and may be replaced: book the shared terms in both rows, and replace the
  free coefficients with derived ones. The kaon content per extra light d is open work in the
  same item as Λ's content question.
  Tried and reverted (cec9b091, reverted 3bd7b2bc): a switch `contentPerExtraLightD` giving
  (σ+χ)/2 to any closed or line-bearing composite. The nucleon's support of σ+χ = 7 is a proved
  cardinality (`BoundaryInterface.interface_leg_count`), but the half-support price was assumed,
  and the extension to K was a pattern import. It gave K⁰ 491.73 MeV (−5.88) and K⁰ − K⁺ = −2.81
  MeV (wrong sign). With K⁺'s 9 charged returns, the kaon needs about 16.70 m_e per extra light d,
  so its owner is not the nucleon's. Open premise: the owner and price of the kaon's u→d content,
  from the 7-line inventory (`kaonCycle`), without borrowing N's rule. Lead for N only: half of the
  7-element interface support.
- **Pion.** Derive the PM-5 intersection credit and one flip workload locally. The flip share is
  already the coupling of the light open q q̄ binding (`HadronAction.PionExecution.openPairBinding`,
  `pion_content_flip_coupling`). The π⁰ refresh inventory matches the row
  (`MesonLines.pion0_inventory_row`), the π⁺ line is billed at `pionPlus_interface_per_refresh_eq`
  and its nine colour returns fit one line on three ticks (`pionPlus_colour_return_fits`,
  `pionPlus_colour_return_three_ticks`). Open: the local derivation of the workload and credit,
  which three ticks carry the returns, and whether the refresh landing is the paid ninth return or
  the refresh event (`pionPlus_colour_return_registered_card` counts eight non-refresh events).
- **Nucleons.** Identify the content service and Margin repair domain.
- **Toll and Margin currency (from HadronSubstrate).** Show whether the cell Toll and Margin
  terms (`tollTerm`, `marginTerm`) and the ParticleConstants reflection series and provision
  Margin price the same work; equal pillar names are not a conversion.
  `TollGovernor.emissionWeight` is an event fraction, not a duration floor, and its uniform χ/Δ
  credit is not feedback (PMAtoms reads `governorPerSlot`).
- **Λ.** Derive which content and binding services survive replacement of a light d by s. The closed neutral default inherits all neutron services.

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
