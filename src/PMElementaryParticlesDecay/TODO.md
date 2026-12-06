# PMElementaryParticlesDecay — open work

Next: the radiative factor (`DecayPremises.Factor.radiative`).

Route: the rate factorizes over the neutrino-pair mass y (`RadiativeFactor`: tree weight F0, int F0 = 1). The one-loop weight is F0 - (alpha/2 pi) F1. The substrate's one-loop integrand is the continuum's in the bulk (`PMAction.SpinorVertex`, `LeadingLog`, `FiniteKernel`). F1(y) is rebuilt from that integrand (vertex, self-energies, real photon; photon-mass regulator) to 5e-4 at y = 0.05, 0.3, 0.7 (`tools/radiative_f1_from_integrands.py`). `RadiativeFactor.F1_integral` proves int F1 = pi^2 - 25/4. `MuonDecay` carries the full factor (g). Open, in order:
   f. Cutoff remainder outer zone: moved to the PMAction TODO (minor, O(a^2)).
   g. In place: `MuonDecay` carries the radiative factor to two loops and the W propagator: 2.196980-2.196991 us, MuLan inside (scored). The two-loop electron-loop part (3.22034) is rebuilt from the one-loop integrand with a massive photon and the electron loop's spectral density (`tools/radiative_h2_electron_loop.py`: 3.22016 as m_e -> 0); that also fixed the scheme of alpha_r (no 1/(6 pi)). Open: the photonic two-loop part 3.55877 (supplied); the Lean form of the electron-loop integral; at physical m_e the electron-loop part is 3.1617 (a few 1e-7 on the width, not used: 6.743 is the m_e -> 0 sum).
   e. Same pass for the tau ratios: the factor at the tau mass and the W propagator (E8 M_W).

1. The muon, end to end, from the registry. In place: `MuonDecay` assembles the width from registry factors only (G_F, canonical row, `192 pi^3` from `MuonRate`, the electron's phase factor), the radiative factor and the W propagator: 2.196980-2.196991 us against MuLan 2.1969811(22) us (e8p `muon_lifetime_s`, scored). Open: the radiative items above and the other `model` premises: rows, G_F, measure, amplitude, threshold, survival law; derive or label each `model` premise (`DecayPremises.workList`; the radiative series is the main one). Needs a positive-electron many-body stability threshold and a two-generation mode/clock/current bridge; use the total parent mass and the massive-daughter phase space. The muon's higher-order radiative terms contain virtual tau and hadronic loops. Compare with MuLan in e8p.
2. Tau leptonic widths. In place (`TauLeptonic`): B_mu/B_e = f(r_mu)/f(r_e) = 0.9724-0.9727 against PDG 0.9762(28) (-1.3 sigma); Gamma(tau -> e)/Gamma(mu -> e) = 1.3455e6-1.3457e6 against tau_mu B_e/tau_tau = 1.3486(38)e6 (-0.8 sigma); the radiative factor cancels at leading order. Open: the W propagator and the running between the two masses (`DecayPremises`, model), a few 1e-4 each.
3. Tau hadronic widths: the colour record (colour rows are in place).
After each step, check for a common pattern (as `RowTemplate` did) before the next.

## From EP (decay items)

- Muon decay as a transition: in place (`MuonTransition`: the muon's light record hands off to three light records, `muonTransition_holds`; the open channel removes Margin, `open_channel_not_persists`; handoff law `DecayLaw.ticks_exact`). The carry's form is forced: a persisting product has one frequency, so it starts on one branch of its record (`carry_lands_on_a_branch`, `ExternalStates.persistent_on_shell`); the weight of each final cohort is the squared carrier-product amplitude (`handoffWeight`). Open: the map from catalogue states (protocol, tier) to light records (their light masses); the channel's per-tick cost `c` from the substrate; the light masses (PMAction TODO).
- Derive which cheaper final attains the nearest gap (`SectorStability`).
- Derive the charged-current-only decay rule and neutrino thresholds; Q/B/L alone allow the radiative final (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`). Consume PMFlavor's radiative suppression result.
- Bind external states and currents to admitted decay executions, then transport partial rates (`ExternalStates`, `CarrierTransitionOperator.substrateOperator`).
