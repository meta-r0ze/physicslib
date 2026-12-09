# PMElementaryParticlesDecay — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## Open model premises (`DecayPremises.workList`)

The bridge is done ([OVERVIEW](OVERVIEW.md#substrate-to-continuum-bridge)). Open:

1. **The muon's remaining corrections.** In place: the corrections add to the phase factor, the
   massive-electron one-loop term, the two-loop electron-mass term and the coupling `α_e(m_μ)`
   (`MuonDecay.radiativeFactor`). Open, each below the enclosure width:
   - the hadronic two-loop term, `−0.042 (α/π)²` (about `−0.23 ppm`): needs the E8 hadron spectral
     function (PMHadrons);
   - the three-loop term `(α/π)³ X₃`, `X₃ = −15.3 ± 2.3` at the physical mass ratio (about `−0.20 ppm`;
     Fael-Schönwald-Steinhauser, arXiv:2011.13654, PRD 104 (2021) 016003; the 2025 update "Muon
     Lifetime and Fermi Constant"). Four loops are
     about `(α/π)⁴ × O(100) ≈ 3e-9`, negligible. The substrate's inclusive rate is one forward
     amplitude (`InclusiveRate.optical`), all orders at once; the loop expansion is its series in `α`;
   - our `Δq⁽²⁾ = +36.59 ppm` against MuLan's `+36.3 − 0.4`: reconcile the `0.3-0.5 ppm` (which `α`
     multiplies `H2`; the hadronic and tau-loop terms);
   - then read the midpoint residual as a test of the E8 `G_F` (the lifetime goes as `G_F⁻²`). Now
     `2.196977 us`, `−1.5` sigma against MuLan; the three items above move it by about `+2e-12 s`
     (to about `−0.7` sigma).
2. **Strong dressing** (`tauHadronic`): `h` at the tau mass, a PMHadrons item.
3. **Optional Lean proofs** of the cited mathematics: Reisz's theorem, F1, the two-loop values, the W
   moments and longitudinal terms (W2, W3), the massive-daughter one-loop shift.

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
- **Tau hadronic channels.** Need the colour record and strong dressing.
