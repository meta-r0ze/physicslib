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
   - our `Δq⁽²⁾ = +36.59 ppm` against MuLan's `+36.3 − 0.4`: reconcile the `0.3-0.5 ppm` (which `α`
     multiplies `H2`; the hadronic and tau-loop terms);
   - then read the midpoint residual as a test of the E8 `G_F` (the lifetime goes as `G_F⁻²`). Now
     `2.1969774 us`, `−1.3` sigma against MuLan; the two open items above move it by about
     `+1e-12 s` (to about `−0.8` sigma).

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
5. **`c3` error.** `−15.3 ± 2.3` is a numerical uncertainty of a defined integral; the integral has
   one value. Tighten from a newer evaluation if one appears; no E8 work.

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
