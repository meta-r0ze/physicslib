# Carrier ratio and Koide comparisons

Comparison only. The first-order model has an exact zero eigenvalue and free carrier
ratio. These inverse fits select neither that ratio nor a first-generation correction.
The + ratio has reciprocal t branches (`CarrierRatio.reciprocal_spectrum_ratio`);
Economy gives the carrier **magnitude** ratio |K|/k = t^3 (`economy_ratio`).
It is K/k only in the nonnegative-real convention (`economy_real_ratio`).

## Scale-robustness check

| Convention | Type | Third/second | Forward t | Reversed t | Forward − reversed |
| --- | --- | ---: | ---: | ---: | ---: |
| PDG headline | leptons | 16.817666397 | 3.998813851 | 1.833076143 | 2.165737708 |
| PDG headline | down | 44.737967914 | 6.618490397 | 2.209148058 | 4.409342339 |
| PDG headline | up | 135.561665357 | 11.601023105 | 2.732015210 | 8.869007896 |
| common M_Z Full SM | leptons | 16.985633709 | 4.019557504 | 1.836558666 | 2.182998838 |
| common M_Z Full SM | down | 53.404815651 | 7.242967261 | 2.285134305 | 4.957832955 |
| common M_Z Full SM | up | 271.387096774 | 16.443787186 | 3.123886768 | 13.319900418 |

Quark headline masses are scheme/scale dependent: s at 2 GeV, c at m_c, b at m_b,
and a direct-reconstruction top benchmark. Leptons use the frozen mass ratios.
The common-scale table uses one published Full-SM row for all types, not a mixture
of EFT and Full-SM masses. Its effective masses are y_f v_F/sqrt(2) at M_Z =
91.1876 GeV, with fixed v_F = 246 GeV. [Huang and Zhou, Tables 2–3](https://arxiv.org/pdf/2009.04851).
That publication uses PDG2020-era inputs; the headline inputs are the repository’s
newer frozen references. This is a convention/input-set robustness diagnostic,
not a controlled RG evolution of identical inputs or a statistical compatibility test.
[PDG headline quark conventions](https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf).
No neutrino hierarchy ratio is supplied, so no neutrino t is inferred.

## Lepton carrier magnitude ratio (+ orientation)

| Convention | t >= 1 | K magnitude / k = t^3 | Reciprocal k / K magnitude |
| --- | ---: | ---: | ---: |
| PDG headline | 3.998813851 | 63.943081712 | 0.015638908436 |
| common M_Z Full SM | 4.019557504 | 64.943357624 | 0.015398033557 |

The reciprocal statement is for the forward operator. It does not hold as a
universal reversed-orientation law (`reverse_reciprocal_invariants_differ`).
A class/wall-resolved carrier-amplitude readout would distinguish the branches.

## Conditional Koide projection

For R = m_tau/m_mu supplied by the free-t spectrum, set y = sqrt(R) and
x = sqrt(m_e/m_mu). The GenerationRecord premise (retired EP `KoideSelection`, git history)
gives Q = 2/3. Then x^2 - 4(1+y)x + 1+y^2-4y = 0.
The ordered light-electron branch is x = 2(1+y)-sqrt(3(1+4y+y^2)).
The other quadratic root does not have x^2 < 1. No GenerationRecord selection
or nonzero first-order electron mass has been derived here.

| Convention | Model R after inverse fit | Koide-implied m_e/m_mu | Reference m_e/m_mu |
| --- | ---: | ---: | ---: |
| PDG headline | 16.817666397 | 0.004835035404 | 0.004836331699 |
| common M_Z Full SM | 16.985633709 | 0.005401547896 | 0.004746870271 |

Here the model R was inferred from that same tau/mu input. This conditional Koide
projection is therefore not an independent prediction of R or the electron mass.

## Shared-flip comparison and separate up flip

| Convention | Observed mu/s | Shared + spectral ratio | Inferred delta_e / delta_d magnitude | Inferred delta_u / delta_d magnitude (+ / reverse) |
| --- | ---: | ---: | ---: | ---: |
| PDG headline | 1.130036102 | 1.005970546 | 1.059872263 | 3.691485920 / 5.733118326 |
| common M_Z Full SM | 1.914334086 | 1.006133803 | 1.379370698 | 3.416248620 / 5.752068336 |

These flip comparisons require a common crossing and mass-unit normalization.
Free type-dependent crossings leave the physical flip ratios undetermined.

## Endpoint sensitivity

Central ± each quoted input error is propagated independently to ratio endpoints.
These are sensitivity ranges, not confidence intervals; correlations are not used.
Nine displayed decimals describe solver precision, not input accuracy.

| Convention | Type | Orientation | t lower | t upper |
| --- | --- | --- | ---: | ---: |
| PDG headline | leptons | + | 3.998706 | 3.998922 |
| PDG headline | leptons | reverse | 1.833058 | 1.833094 |
| PDG headline | down | + | 6.584172 | 6.653221 |
| PDG headline | down | reverse | 2.204853 | 2.213481 |
| PDG headline | up | + | 11.570167 | 11.632020 |
| PDG headline | up | reverse | 2.729235 | 2.734804 |
| common M_Z Full SM | leptons | + | 4.018746 | 4.020369 |
| common M_Z Full SM | leptons | reverse | 1.836423 | 1.836695 |
| common M_Z Full SM | down | + | 6.910441 | 7.619831 |
| common M_Z Full SM | down | reverse | 2.245170 | 2.329155 |
| common M_Z Full SM | up | + | 16.185748 | 16.712050 |
| common M_Z Full SM | up | reverse | 3.104875 | 3.143466 |

## Reproduction

Use the successful `LightSpectrumInput.lean` export log with this script’s `--input`
argument. The script reconstructs the exact degree-at-most-14 invariant polynomials
from the Lean Values samples, validates five held-out samples, and finds exact
rational sign brackets narrower than 1e-28. It checks reconstructed spectral ratios
and the Koide quadratic. It does not assert uniqueness of the inverse fit.
Frozen common-scale values and provenance are in `mz_running_benchmark.json`.
Measured inputs and inverse-fit outputs stay in the diagnostic/reference layers, never in src.
