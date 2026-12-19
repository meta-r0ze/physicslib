# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 0. Plan (2026-12-18)

1. **Done.** `CompositeTemplate.row` owns the six masses. Deriving the coefficients in
   `ProposedCoefficients` remains open.
2. Derive the rows one hadron at a time: proton, neutron (n − p is a sharp test), π⁰, π⁺, K.
   Each term of today's rest is derived from the template or marked not derived.
3. Test: the template gives the Λ rest with no new input (today: template only, −2.2 MeV).

If a rest cannot come from a common template, record that; do not fit per hadron.

## 1. Rests to derive

Inventory (2026-12-18). Derived for every row: the hold (A), the covering −πD and the reference
share −1/D (C). Not derived: about 15 choices in `CompositeTemplate.proposed` for 6 masses
(nucleon Toll legs 2, Margin divisors 2, content 1, charge load 1; meson content terms about 8,
meson charge load 1). The nucleon binding term is 5.8e-5 m_e against a proton uncertainty of
3.2e-8, so data fixes (5, 2) uniquely; that is selection, not derivation. The particle currency
(σ·α/(1−α) Toll legs) would move the proton by 0.037 m_e and is excluded with the other terms
fixed. Work order: n − p first (it isolates C: σ/2 + (D+1/D)α − χ·tollTerm − marginTerm/2),
then π⁺ − π⁰ (σ + D − (σ−χ)α/χ), then the absolute rows.

**Composite charge-reader cost.** Identify the compulsory local registration
relative to neutral upkeep, its frequency, payer and reuse of held services.
Derive its event currency and distinguish any line-dependent content from
the shared loop load. Signed down content cannot separate charge at fixed
baryon number (`ElectricReader.quark_balance`, `meson_read_tie`).
Reduced (2026-12-19) with readings the library already cites: the charged term is the count of
valid colour returns of the whole's electric reading, one electron unit each. State identity
(`StateIdentity.validReturns`) with "a held reading is paid once per valid return"
(ParticleConstants `MassHop.held_return_counts`, the rule behind tau's χ, b's σ, c's 1); the
electric reading is colour-blind, so every held colour state is a valid return
(`PairSubRecord.held_on_all_colours`); per-payload refresh reaches them all (HadronSubstrate
`ColourReturns`). Charged lepton 1 (the unit), q q̄ meson 9 (π⁺ − π⁰ = 9 − (σ−χ)α/χ, 4.5934 MeV).
Baryon: the colour candidates of the whole (1 for the antisymmetric singlet); `PairSubRecord`
has no three-part candidate space yet. Consequence: K⁺ and p carry the term (+9, and +1 if the
baryon count is 1), so their content terms change by the same amount and the six values stay.
Per extra d the content is then 0 (π), 3.531 (N), 16.69 (K): it depends on the hold type.
Done in Lean: `CompositeTemplate.pion_charged_returns` (the π splitting is the 9 valid returns
less the load) and `PairSubRecord.baryon_held_on_one` (the baryon count is 1, from the
antisymmetric colour state, `PairStates.exclusiveStates`). Open: carry the charged term in the
row for K⁺ and p (values unchanged; their content fields absorb −9 and −1), then derive the
content term per light d by hold type. Note: the signed `downContent` is tied to charge
(`ElectricReader.quark_balance`); a mass content term should count d and d̄ alike.

- **Nucleons.** Proton −(D+1/D)α, σ Toll legs, −1/χ Margin; neutron (σ−χ) Toll legs, σ/2.
  Separate content and electric response by physical work.
- **Mesons.** Pion −χσ and the chiral leak; kaon −σ, Dσ, Dπ, −1/√2, the half-turn shares and the
  extra `strangeStep` (`CompositeTemplate.lineCost`, `HadronConstants.strangeStep`).
- **Λ.** Reference, boundary and binding. Keep the public template until a Λ execution exists.

**Binding (Toll legs, Margin) — candidate reading, 2026-12-19.** The data-selected nucleon
coefficients match the substrate's configuration split σ = 3 position wires + χ boundary (time)
wires (`BoundaryCredits.configuration_split`, `RowTemplate.boundary_wires_are_time`,
`MassHop.direction`). Neutron (neutral): σ − χ = 3 legs, the position wires. Proton (charged): σ =
5 legs, position plus boundary wires, as a charged record's owned boundary keeps its references
on the boundary wires (tau's rule, `BoundaryCredits.shared_requirements`). Mesons own no boundary
and pay no binding (consistent with `proposed`). Margin divisor: 1 neutral, χ charged; a reading
"the correction is shared over the χ boundary wires that hold references" fits but is not yet
tied to a theorem. To do before adopting: (i) state the leg rule as a function of `Closes` and
`Charged` in `CompositeTemplate` and prove it reproduces (5, 2) and (3, 1); (ii) find the Margin
rule in an existing reading or name it. The binding is 5.8e-5 m_e, so it is the last term to settle.

## 2. Spin

- **Joint spin record.** Decide whether it is whole-held or a pair subsystem; derive its candidate
  space, update and demand (`E8Action.PairSubRecord`: 3/9 held states, levels reserve capacity).
  Constraints: a universal additive pair-only price forces Σ*−Σ = Ξ*−Ξ; cheap demand-ratio tests
  fail (`tools/spin_level_occupancy.py`). `flipPrice`'s product is a borrowed reading.
- **Δ.** Place the spin occupation in the ledger once; derive the charge-dependent Δ boundary terms.
- **Vector versus pseudoscalar.** Derive the difference in non-spin work.

## 3. Constituents across tiers

- Admit s, c and b records on the common hadron clock. Decide whether a multi-line constituent is
  a lower composite. A ParticleConstants support tier ("line") is not one principal-phase line.

## 4. Probes

- **MagneticShare.** Derive the probe operator, inertia and allocation (the μ_Λ core is 7 standard deviations off).
