# PMElementaryParticlesDecay — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## Open model premises (`DecayPremises.workList`)

The bridge is done ([OVERVIEW](OVERVIEW.md#substrate-to-continuum-bridge)). Open:

1. **Tau daughters** (`runningCoupling`): massive-daughter radiative and W effects. The W part is
   `WPropagator.transverse_bounds` at the tau with each daughter's moment and longitudinal term
   (`tools/w_factor_check.py`: τ→μ `m₁ = 0.30636`, `L = −3.2e-6`; τ→e `m₁ = 0.30000`).
2. **Strong dressing** (`tauHadronic`): `h` at the tau mass, a PMHadrons item.
3. **Optional Lean proofs** of the cited mathematics: Reisz's theorem, F1, the two-loop values.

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
