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

Composite-record view (2026-12-18). A colour count has no scale-free value (ParticleConstants
`ReadoutScale.colour_count_read_at_own_mass`), so content terms such as n − p's σ/2 are not
"d − u in electron units". They are terms of the composite's own row, keyed by its switches.
Switch test on the isospin splittings (row values, m_e): π⁺ − π⁰ = σ + D − (σ−χ)α/χ = 8.989,
K⁺ − K⁰ = −7.703, p − n = −2.531. Within each pair only `Charged` changes, but the charged
meson term is σ + D for π and absent for K, so `proposed` is not one function of the switches.
One row needs (i) one `Charged` term shared by π and K, and (ii) a content switch for the extra
d over u. A structural candidate exists: `HadronForm.cover` already tells u (one orientation)
from d (both). With a shared charged term, the d-over-u content would be 16.69 (K) and 11.52 (N):
different, so the content term also depends on the hold (open or closed). Start with π⁺ − π⁰:
no content change, only the charge reader.
Lead tested (2026-12-18): σ + D as the leg-probe counts (`LocalizationProvision.leg_probes`: σ
lepton configurations, D colour coordinates). It fails on currency: the rows price a probe leg at
α/(1−α) (Toll, 9 legs = 0.066), while π⁺ − π⁰ needs 9 whole units (a Capacity amount), and no
provision rule makes a charged composite hold σ + D unit events. Named premise: **the cost of
the charge reader on a composite** (open and closed). It is the shared `Charged` term.

- **Nucleons.** Proton −(D+1/D)α, σ Toll legs, −1/χ Margin; neutron (σ−χ) Toll legs, σ/2.
  Separate content and electric response by physical work.
- **Mesons.** Pion −χσ and the chiral leak; kaon −σ, Dσ, Dπ, −1/√2, the half-turn shares and the
  extra `strangeStep` (`CompositeTemplate.lineCost`, `HadronConstants.strangeStep`).
- **Λ.** Reference, boundary and binding. Keep the public template until a Λ execution exists.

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

## 4. Probes and dressing

- **MagneticShare.** Derive the probe operator, inertia and allocation (the μ_Λ core is 7 standard deviations off).
- **StrongDressing is a Standard Model input.** It evaluates supplied QCD coefficients and
  `α_s(m_τ)`; only `HadronTransitions.TauHadronic` reads it. Retire both or name it in SCOPE.
