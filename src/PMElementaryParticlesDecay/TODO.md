# PMElementaryParticlesDecay — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## Open model premises (`DecayPremises.workList`)

The bridge is done ([OVERVIEW](OVERVIEW.md#substrate-to-continuum-bridge)). Open:

1. **Higher orders for the tau daughters** (`runningCoupling`): the model premise `|h_d| ≤ 1e-5`
   (two-loop daughter-mass dependence, `O(α m²/M_W²)` cross terms). Far below the data (`±2.8e-3`).
2. **The electron-mass term of the muon's one-loop factor.** `MuonDecay.radiativeFactor` uses the
   `m_e → 0` one-loop function as a multiplicative factor. The width is `f(x) + (α/2π) g(x)`, with
   `g(x) − g(0) = −24x(ln x + 17/6) + …` (`+4.4e-3` at `x = r`). Net, against the present factor:
   `(α/2π)(g(0)(1 − f) + Δg) ≈ +4.4e-6` of the rate, about four times the W term and wider than the
   enclosure. It moves the lifetime by about `−9.6e-12 s` (midpoint from +2.0 to about −2.4 sigma).
   Include it the same way as the tau daughters, then review the E8 `G_F` precision against MuLan.
3. **Strong dressing** (`tauHadronic`): `h` at the tau mass, a PMHadrons item.
4. **Optional Lean proofs** of the cited mathematics: Reisz's theorem, F1, the two-loop values, the W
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
