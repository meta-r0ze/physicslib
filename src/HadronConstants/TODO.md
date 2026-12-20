# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 1. Rests to derive

- **Kaon content (u→d).** Both kaons run one binding (`strangeExchangeBinding`), so the shared
  binding coupling, charge load and hold go in both rows; that re-booking is proved
  (`kaon_rebooked_boundary*`, `kaon_content_eq_shared_add`) but not committed. The draft
  coefficients `Dπ`, `−1/√2`, `Dσ`, `−σ` are free entries of `proposed` and may be replaced: the
  old rows match data (to 0.003 m_e) only through them. K⁺ keeps 9 charged returns
  (`kaon_held_valid_returns`). Hint: with 9 returns the kaon needs about 16.70 m_e per extra
  light d. Tried and reverted (cec9b091 → 3bd7b2bc): giving K the nucleon's (σ+χ)/2 by a switch;
  K⁰ came out 5.88 MeV low with K⁰ − K⁺ of the wrong sign. Owner: HadronAction §2, "Kaon u→d
  owner".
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
