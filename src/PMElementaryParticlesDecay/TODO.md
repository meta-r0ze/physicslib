# PMElementaryParticlesDecay — open work

Next: the radiative factor (`DecayPremises.Factor.radiative`): what the emitted charged leg pays on the substrate. It closes the muon's 0.42% and the radiative terms of the tau ratios.

1. The muon, end to end, from the registry. In place: `MuonDecay` assembles the width from registry factors only (G_F, canonical row, `192 pi^3` from `MuonRate`, the electron's phase factor) and gives 2.18775-2.18776 us without a radiative factor, 0.42% below MuLan 2.1969811(22) us (e8p `muon_lifetime_s`, not scored). Open: the radiative factor (`DecayPremises.Factor.radiative`) and the other `model` premises: rows, G_F, measure, amplitude, threshold, survival law; derive or label each `model` premise (`DecayPremises.workList`; the radiative series is the main one). Needs a positive-electron many-body stability threshold and a two-generation mode/clock/current bridge; use the total parent mass and the massive-daughter phase space. The muon's higher-order radiative terms contain virtual tau and hadronic loops. Compare with MuLan in e8p.
2. Tau leptonic widths. In place (`TauLeptonic`): B_mu/B_e = f(r_mu)/f(r_e) = 0.9724-0.9727 against PDG 0.9762(28) (-1.3 sigma); Gamma(tau -> e)/Gamma(mu -> e) = 1.3455e6-1.3457e6 against tau_mu B_e/tau_tau = 1.3486(38)e6 (-0.8 sigma); the radiative factor cancels at leading order. Open: the W propagator and the running between the two masses (`DecayPremises`, model), a few 1e-4 each.
3. Tau hadronic widths: the colour record (colour rows are in place).
4. Rename the moved machinery's namespaces from `PMElementaryParticles.*` to `PMElementaryParticlesDecay.*` (with every qualified use and `open` in PMFlavor, PMHadrons, PMAtoms, PMCosmology and e8p).
After each step, check for a common pattern (as `RowTemplate` did) before the next.

## From EP (decay items)

- Instantiate `PersistenceMechanics.PillarNecessity.Model` for `DecayLaw` from its own execution: corrected identity record and robust viable set (Map, Margin), reserve Capacity, replica Protocol, duration-floor Toll and feedback Governor.
- Derive which cheaper final attains the nearest gap (`SectorStability`).
- Derive the charged-current-only decay rule and neutrino thresholds; Q/B/L alone allow the radiative final (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`). Consume PMFlavor's radiative suppression result.
- Bind external states and currents to admitted decay executions, then transport partial rates (`ExternalStates`, `CarrierTransitionOperator.substrateOperator`).
