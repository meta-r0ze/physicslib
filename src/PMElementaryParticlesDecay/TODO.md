# PMElementaryParticlesDecay — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## Open model premises (`DecayPremises.workList`)

The bridge is done ([OVERVIEW](OVERVIEW.md#substrate-to-continuum-bridge)). Open:

1. **The muon's remaining corrections.** In place: the corrections add to the phase factor, the
   massive-electron one-loop term, the updated two-loop terms (`H2`, electron mass `−0.434 ppm`,
   closed tau loop `−0.0032 ppm`), the third-order QED coefficient `X3 = −18.3(1.6)`, the closed
   muon loop `+0.027 ppm`, and the coupling `α_e(m_μ)` (`MuonDecay.radiativeFactor`). The old
   `Δq⁽²⁾ = +36.59 ppm` versus MuLan's `+36.3 ppm` gap was the `α(0)` versus MS-bar coupling
   convention, not a missing term. Open, each below the enclosure width:
   - the hadronic two-loop term, coefficient in `[-0.0440,-0.0416]` (about `−0.23 ppm`), and the
     order-three allowance `[0,0.054] ppm`: model only in the true-value theorems, needs the E8
     hadron spectral function (PMHadrons);
   - then read the midpoint residual as a test of the E8 `G_F` (the lifetime goes as `G_F⁻²`). The
     central enclosure midpoints `2.1969775 us` and the hadronic-inclusive true enclosure
     `2.1969780 us`, about `−1.3` and `−1.1` sigma against MuLan; the implied `G_F` ratio is
     `−0.72 ppm` at the true midpoint.

   The substrate's inclusive rate is one forward amplitude (`InclusiveRate.optical`), all orders at
   once; the loop expansion is its series in `α` (through three loops, orders four to six bounded).
2. **Strong dressing** (`tauHadronic`): `h` at the tau mass is derived in
   `PMHadrons.StrongDressing.h_bounds` (interval `1.207-1.226`) and used by
   `PMHadronsDecay.TauHadronic` together with the strange dimension-two series, `δNP` and both
   first-row CKM readings. Open: the common colour read scale `μ*` (and the strange-mass scan it
   fixes), the fifth-order bound `c5 ∈ [0, 566]`, the next dimension-two coefficient `c₃ ∈ [0, 92]`,
   and a derivation of `δNP ∈ [-0.010, 0]`.
3. **Optional Lean proofs** of the cited mathematics: Reisz's theorem, F1, the two-loop values, the W
   moments and longitudinal terms (W2, W3), the massive-daughter one-loop shift.
4. **Orders four to six** (`model`: `|c_n| ≤ 1000`). Each `c_n` is the value of a defined continuum
   integral (the bridge carries every order), so it is `mathematics` that nobody has computed, not a
   modelling choice. The substrate gives no cheaper route: a finite-lattice `LoopSeries.amplitudeCoeff`
   carries `O(a²)` artifacts and needs the same extrapolation. Effect `(α/π)⁴ ≈ 3e-11`. Low priority:
   reclassify once a published bound exists.
5. **`c3` error.** `X3 = −18.3 ± 1.6` (arXiv:2607.02657 eq. 10) supersedes the earlier
   `−15.3 ± 2.3` (arXiv:2011.13654). It is a numerical uncertainty of a defined integral; the
   integral has one value. Tighten from a newer evaluation if one appears; no E8 work.

Related outside Decay: PMAction's polarization continuum matching (uses B1 and B6), PMConstants'
W/Z remainder (about +0.009 in `Delta r`: vertex, box and Higgs terms, the same machinery at one
loop) and hadronic `Delta alpha` (B6 with a hadron spectral function from Hadrons).

## Channels and transitions

- **Catalogue states to records** for the rows beyond the leptons (FC `RowRecord`). The quarks are
  records only inside composites (PMHadrons `EventPassages`); the t is read on its own (FC
  `TopReserve`, `TopReading`).
- **Nearest cheaper final** (`SectorStability.NearestGap`): a least gap for the mu and tau records.
  Blocked on the neutrino energies: `ElectronThreshold.catalogueEnergy` leaves unread entries
  (neutrinos) at any nonnegative energy, and there is no E8 neutrino mass row (FC `MassHop`). With
  massless neutrinos the label-level least gap is a many-electron final (mu: `m_mu - 205 m_e`), a
  label artifact; the physical nearest final is the charged-current three-body.
- **Charged-current-only rule and neutrino thresholds.** Q/B/L alone allow the radiative final
  (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`); consume PMFlavor's
  radiative suppression result.
- **Tau hadronic channels (first pass in place).** `PMHadronsDecay.TauHadronic` supplies
  `Rτ`, `B_e` and the total lifetime for the undressed and dressed first-row readings. Open: the
  colour-record transition instance, the `μ*`/`m_s` derivation, and the `c₃`/`δNP` premises.
