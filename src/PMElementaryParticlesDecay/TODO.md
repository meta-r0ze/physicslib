# PMElementaryParticlesDecay — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## Radiative factor and W propagator

- **F1 inclusive cancellation and identification.** `RadiativeDiagrams` defines the vertex kernel on
  the Feynman simplex, both external-emission diagrams, their trace/Jacobian, the regulated virtual
  and real rates and `massivePhotonRate` (one photon mass throughout); `vertexDenominator_pos`,
  `electron_half_log`. Open: basis transport from the tool; the continuum, UV-subtraction and
  real-measure identification; convergence at singular boundaries; cancellation of the
  regulator-dependent logs in the inclusive sum; the zero-regulator pointwise limit equal to
  `RadiativeFactor.F1` (its integral is proved, not this identification).
- **W propagator remainder.** `WPropagator` derives 3/5 as twice the normalized first moment 3/10 of
  F0 (W transfer `p - k = pe + kbar`). Bound the integrated higher-order remainder and the
  massive-daughter/longitudinal corrections.
- **Two-loop electron-loop enclosure.** `RadiativeDispersion.electronLoop`, `runningElectronLoop`
  (1/6 normalization, no extra 1/(6 pi)); `spectralDensity_bounds`; `electronKernel_integrable`
  (conditional). Derive the integrable envelope for the actual inclusive Gamma1, certify tails,
  quadrature and regulator error, and enclose the scored coefficient 3.22034.
- **Photonic two-loop part.** Rebuild or derive it; the photonic and muon-loop constants stay named
  `model` premises. Do not change the value to match a numerical check.
- **Tau beyond common parent factors.** Threshold matching in `tauAlphaInv`; bound massive-daughter
  radiative and W effects and higher orders. No tau two-loop coefficient is supplied.
- **Muon lifetime enclosure.** Tighten it: the interval contains MuLan's central value, but its e8p
  midpoint is +2.00 sigma because the interval is about 5 sigma wide.
- **Registry identifications.** The mass-row, measure, external-amplitude and
  survival-family identifications (`DecayPremises.workList`).

## Channels and transitions

- **Where the open channel sits in the composite.** `MuonTransition.open_channel_not_persists` is a
  one-line statement; place it in a line, the binding or the interface (PMAction TODO, the whole's
  record).
- **Catalogue states to records** for the rows beyond the leptons (FC `RowRecord`).
- **External states.** Bind external states to admitted decay executions (`ExternalStates`). A
  generation-changing current's Map is `G ^ n` (PMHadrons `EventPassages`; PMFlavor `ConductionRule.readout`).
- **Nearest cheaper final** (`SectorStability.NearestGap`): a least gap for the mu and tau records.
- **Charged-current-only rule and neutrino thresholds.** Q/B/L alone allow the radiative final
  (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`); consume PMFlavor's
  radiative suppression result.
- **Tau hadronic channels.** Need the colour record and strong dressing.
