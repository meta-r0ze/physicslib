# PMElementaryParticlesDecay — open work

Next: the radiative factor (`DecayPremises.Factor.radiative`).

Route (checked 2026-12-06, `tools/radiative_factorization_check.py`): the photon touches only the mu-e line, so the rate factorizes over the neutrino-pair mass y = q^2/m^2 (`PairTransport`: the pair average depends only on q). With the Fermi contact the y weight is uniform: tree F0(y) = 2(1-y)^2(1+2y), int F0 = 1 (the 192 pi^3 normalization). With the abelian heavy-to-light one-loop function F1(y) (vertex + self-energy + real photon at fixed q^2; Jezabek-Kuhn form), int_0^1 F1 = pi^2 - 25/4 to 30 digits: the muon's number. Work, in order:
   a. Done at tree level (`RadiativeFactor`): the rate in the pair-mass variable is `G^2 m^5/(192 pi^3) F0(y)` (`rate_in_pair_mass`) and int F0 = 1 (`F0_integral`).
   b. Derive F1 on the substrate: the virtual part from the conserved vertex and self-energy (`PMAction.SpinorVertex`, `LeadingLog`; no log survives, `MuonRadiativeLog`), the real part from one-photon emission at fixed q^2 (`RadiativeIntegrals.softAngular_average` is the soft piece), their infrared cancellation. This is the real derivation; until then F1 is supplied QED.
      Substrate side, in place: Ward identity at every loop momentum, so Z1 = Z2 (`SpinorVertex.propagator_ward`); vertex and propagator are gamma^mu and the continuum propagator up to O(a^2) (`SpinorVertex.ward_gap`, `LeadingLog.symbol_gap`); the log shell (`LeadingLog.leading_log`); the finite 1/k^6 shell (`PMAction.FiniteKernel.shell_finite`: gap 4 pi^2 a^2 ln(M/mu), relative 4 (a mu)^2 ln(M/mu)).
      Open, in order:
      1. The finite vertex part at fixed q^2, one massive and one massless leg (virtual: vertex + self-energies, photon-mass regulator). Continuum integral of the substrate's leading integrand.
      2. The real one-photon spectrum at fixed q^2 and the infrared cancellation with 1. First a numeric check from the integrands alone (no JK input) that 1 + 2 reproduce F1(y) pointwise; then Lean.
      3. Cutoff remainder, rest: the continuum tail |k| > M (pi^2 a^2/6 at a^2 M^2 = 6) and the substrate's outer zone a^2|k|^2 > 6 (lower bound on `symbol` away from the origin, no doublers).
      `dilog_one` gives the pi^2 in pi^2 - 25/4; the -25/4 is the rational parts.
   c. Lean: int_0^1 F1 = pi^2 - 25/4 (polynomial, log and Li2 integrals; `RadiativeIntegrals.dilog_one`).
   d. Put (1 - (alpha/2 pi)(pi^2 - 25/4)) into `MuonDecay` (expect +5 sigma: the rest is two-loop, about 4e-5) and reclass the registry entry.
   e. Same pass for the tau ratios: the factor at the tau mass and the W propagator (E8 M_W).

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
