# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## 0. Plan (2026-12-18)

The six exports match data at the ppm level, but each hadron has its own rest (`HadronRest`).
Six recipes for six masses do not show that the substrate forces them.

1. Write one composite row (`CompositeTemplate`, the role `RowTemplate` has for particles). Each
   hadron is one six-pillar system with three subsystems, one per PM-3 rule: Capacity (the hold,
   the cone Δ²), Encoding (colour, spin, flavour) and Interface (boundary and binding).
2. Derive the rows one hadron at a time: proton, neutron (n − p is a sharp test), π⁰, π⁺, K.
   Each term of today's rest is derived from the template or marked not derived.
3. Test: the template gives the Λ rest with no new input (today: template only, −2.2 MeV).

If a rest cannot come from a common template, record that; do not fit per hadron.

## 1. Rests to derive

- **Nucleons.** Proton −(D+1/D)α, σ Toll legs, −1/χ Margin; neutron (σ−χ) Toll legs, σ/2.
  Separate content and electric response by physical work.
- **Mesons.** Pion −χσ and the chiral leak; kaon −σ, Dσ, Dπ, −1/√2, the half-turn shares and the
  extra `strangeStep` (`HadronForm.lineCost`, `HadronConstants.strangeStep`).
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
