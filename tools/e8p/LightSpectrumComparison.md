# Implied flip ratios: frozen e8p inputs

Inverse comparisons, not predictions. Each t is a rational sign bracket of the
Lean-exported invariant equation on t >= 1. Brackets are narrower than 1e-28;
the printed digits are numerical precision, not measurement precision.

| Type | Third/second input | t (+) | t (reverse) | Input status |
| --- | ---: | ---: | ---: | --- |
| e (leptons) | 16.817666397 | 3.998813851 | 1.833076143 | precise charged-lepton ratios |
| d (down quarks) | 44.737967914 | 6.618490397 | 2.209148058 | scheme/scale dependent |
| u (up quarks) | 135.561665357 | 11.601023105 | 2.732015210 | scheme/scale dependent |

Input-endpoint root sensitivities (central ± each frozen uncertainty, treated
independently; these are not combined confidence intervals):

- e (leptons): + [3.998706, 3.998922]; reverse [1.833058, 1.833094].
- d (down quarks): + [6.584172, 6.653221]; reverse [2.204853, 2.213481].
- u (up quarks): + [11.570167, 11.632020]; reverse [2.729235, 2.734804].

## Conditional shared-flip check (+ for leptons and down)

Frozen m_mu = 105.658375496 MeV; m_s = 93.500000000 MeV.
Observed central m_mu/m_s = 1.130036102; shared-flip spectral ratio = 1.005970546.
Calibrating the shared flip to m_s gives m_mu = 94.058246017 MeV.
The separately inferred |delta_e|/|delta_d| is 1.059872263.
The frozen central values fail this shared-flip comparison. This is conditional on
the same first-order conversion/crossing normalization, not a scheme-independent exclusion.

## Separate up flip, down in + orientation

- Up +: |delta_u|/|delta_d| = 3.691485920.
- Up reverse: |delta_u|/|delta_d| = 5.733118326.

These inferred flip ratios assume a common mass-unit and crossing normalization.
With free type-dependent crossings or conversion factors the physical flip ratio is undetermined.
nu: no measured third/second absolute-mass ratio is supplied by these frozen inputs; no t is inferred.

## Reference and interpretation limits

Leptons use the existing frozen muon/electron and tau/electron references
(mohr_codata_2025, pdg_2024).
The tau reference limits lepton t precision; nine displayed decimals do not imply that accuracy.
Quark inputs are the frozen PDG running-mass benchmarks: s at 2 GeV, c at m_c, b at m_b;
the top entry is a direct-reconstruction benchmark. They are not all in one common scheme/scale.
A common-scale running/matching calculation is required for a physical cross-sector test.
[PDG 2024 quark conventions](https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf).
Forward ratios also admit reciprocal t values, with the same delta-normalized spectrum
(`LightSpectrum.reciprocal_normalized_invariants`); the table displays t >= 1.
The reverse lepton solution may be below 2, outside the displayed asymptotic bounds.
No experimental values, inferred t values or fitted rates are added to src.
The first-order zero does not explain the measured first-generation mass.
