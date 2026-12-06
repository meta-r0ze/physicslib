# PMElementaryParticlesDecay — open work

Next: the radiative factor (`DecayPremises.Factor.radiative`).

Route: the rate factorizes over the neutrino-pair mass y (`RadiativeFactor`: tree weight F0, int F0 = 1). The one-loop weight is F0 - (alpha/2 pi) F1. The substrate's one-loop integrand is the continuum's in the bulk (`PMAction.SpinorVertex`, `LeadingLog`, `FiniteKernel`). F1(y) is rebuilt from that integrand (vertex, self-energies, real photon; photon-mass regulator) to 5e-4 at y = 0.05, 0.3, 0.7 (`tools/radiative_f1_from_integrands.py`). `MuonDecay` now carries the one-loop factor: 2.196987-2.196997 us, +5 sigma vs MuLan. Open, in order:
   c. Lean: `RadiativeFactor.F1_integral` (int_0^1 F1 = pi^2 - 25/4) is written, not yet built; once it builds, drop this item and move the registry's integral premise from `mathematics` (cited) to derived.
   f. Cutoff remainder, rest: the continuum tail |k| > M (pi^2 a^2/6 at a^2 M^2 = 6) and the outer zone a^2|k|^2 > 6 (lower bound on `LeadingLog.symbol` away from the origin, no doublers).
   g. Beyond one loop: alpha's running to the muon mass in the one-loop term (-3.5e-5 on the width; `runningCoupling` factor, check `PMAction.RunningCoefficients`), the two-loop 6.743 (alpha/pi)^2 (+3.6e-5), the W propagator (3/5) m^2/M_W^2 (+1.0e-6). Net +5e-6 on the width: with them the chain should land on MuLan. Then score `muon_lifetime_s`.
   e. Same pass for the tau ratios: the factor at the tau mass and the W propagator (E8 M_W).

1. The muon, end to end, from the registry. In place: `MuonDecay` assembles the width from registry factors only (G_F, canonical row, `192 pi^3` from `MuonRate`, the electron's phase factor) and the one-loop radiative factor: 2.196987-2.196997 us against MuLan 2.1969811(22) us (e8p `muon_lifetime_s`, not scored). Open: the radiative items above and the other `model` premises: rows, G_F, measure, amplitude, threshold, survival law; derive or label each `model` premise (`DecayPremises.workList`; the radiative series is the main one). Needs a positive-electron many-body stability threshold and a two-generation mode/clock/current bridge; use the total parent mass and the massive-daughter phase space. The muon's higher-order radiative terms contain virtual tau and hadronic loops. Compare with MuLan in e8p.
2. Tau leptonic widths. In place (`TauLeptonic`): B_mu/B_e = f(r_mu)/f(r_e) = 0.9724-0.9727 against PDG 0.9762(28) (-1.3 sigma); Gamma(tau -> e)/Gamma(mu -> e) = 1.3455e6-1.3457e6 against tau_mu B_e/tau_tau = 1.3486(38)e6 (-0.8 sigma); the radiative factor cancels at leading order. Open: the W propagator and the running between the two masses (`DecayPremises`, model), a few 1e-4 each.
3. Tau hadronic widths: the colour record (colour rows are in place).
4. Rename the moved machinery's namespaces from `PMElementaryParticles.*` to `PMElementaryParticlesDecay.*` (with every qualified use and `open` in PMFlavor, PMHadrons, PMAtoms, PMCosmology and e8p).
After each step, check for a common pattern (as `RowTemplate` did) before the next.

## From EP (decay items)

- Instantiate `PersistenceMechanics.PillarNecessity.Model` for `DecayLaw` from its own execution: corrected identity record and robust viable set (Map, Margin), reserve Capacity, replica Protocol, duration-floor Toll and feedback Governor.
- Derive which cheaper final attains the nearest gap (`SectorStability`).
- Derive the charged-current-only decay rule and neutrino thresholds; Q/B/L alone allow the radiative final (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`). Consume PMFlavor's radiative suppression result.
- Bind external states and currents to admitted decay executions, then transport partial rates (`ExternalStates`, `CarrierTransitionOperator.substrateOperator`).
