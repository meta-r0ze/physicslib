# Fermion ledger residual targets

Forward comparison only. Residual = frozen data minus declared ledger, in electron-event units.
No coefficient, sign, mass or rate is fitted or sent to src. These are targets for a later execution derivation.

The model column is a certified enclosure: midpoint display is not extra model precision.
Quoted data uncertainties are separate from model half-widths. The electron mass calibration is held fixed.
Quark references are scheme- and scale-dependent frozen PDG 2024 inputs; these standardized differences are not a likelihood analysis.

| Particle | Residual (events) | Data uncertainty | Model half-width | Residual / Toll ± data error | Residual / Margin ± data error | Residual / alpha ± data error |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| electron | 0 | unit convention | 0 | 0 | 0 | 0 |
| muon | 0.000011 | 0.0000046 | 1e-7 | 0.928100 ± 0.388114 | 3.78305 ± 1.58200 | 0.00150740 ± 0.000630366 |
| tau | 0.36 | 0.18 | 0 | 30374.2 ± 15187.1 | 123809 ± 61904.5 | 49.3330 ± 24.6665 |
| up | 0.198631 | 0.136987 | 0.00684933 | 16759.0 ± 11557.9 | 68311.8 ± 47111.6 | 27.2195 ± 18.7721 |
| down | 0.143836 | 0.136987 | 0.00684933 | 12135.8 ± 11557.9 | 49467.2 ± 47111.6 | 19.7107 ± 18.7721 |
| strange | -0.0782780 | 1.56556 | 0.0782780 | -6604.53 ± 132091 | -26920.9 ± 538418 | -10.7269 ± 214.538 |
| charm | 11.2525 | 9.00198 | 0.450099 | 949401 ± 759521 | 3.86988e+6 ± 3.09591e+6 | 1541.99 ± 1233.59 |
| bottom | 2.73973 | 13.6987 | 1.36987 | 231159 ± 1.15579e+6 | 942232 ± 4.71116e+6 | 375.442 ± 1877.21 |
| top | -198.631 | 567.516 | 28.3758 | -1.67590e+7 ± 4.78828e+7 | -6.83118e+7 ± 1.95177e+8 | -27219.5 ± 77770.1 |

The electron row is the defining unit, not an independent prediction.

## Uncertainty thresholds

No hidden threshold is used: the next table displays both one and two quoted data uncertainties.
“Outside” requires the entire certified model interval to lie strictly outside the corresponding data interval.

| Particle | Residual / data uncertainty (model interval) | Outside 1 error? | Strictly outside 2 errors? | Citation key |
| --- | ---: | --- | --- | --- |
| muon | [2.36957, 2.41304] | True | True | mohr_codata_2025 |
| tau | [2, 2] | True | False | pdg_2024 |
| up | [1.4, 1.5] | True | False | pdg_2024 |
| down | [1, 1.1] | False | False | pdg_2024 |
| strange | [-0.1, 0] | False | False | pdg_2024 |
| charm | [1.2, 1.3] | True | False | pdg_2024 |
| bottom | [0.1, 0.3] | False | False | pdg_2024 |
| top | [-0.4, -0.3] | False | False | pdg_2024 |

With these frozen references, strictly beyond two quoted uncertainties: **muon**.
The tau ratio is exactly at the two-error boundary; The table distinguishes closed two-error intervals from one-error intervals; these are quoted-input comparisons, not a significance selection.

## Muon: one-Toll target

The input gives **0.9281 ± 0.3881 Toll terms**, with a separate model-enclosure range
[0.919662, 0.936537] before adding the data uncertainty.
This is compatible with one Toll event. The frequently quoted rough 0.96 ± 0.39 is not the exact central result of this frozen export.
Neither compatibility nor the choice of comparison unit derives a Toll event or the physical baseline.

## Reproducibility

`LedgerInput.lean` exports e8p Catalog bounds and frozen Experimental references; the catalog names their Values certificates.
The accompanying input JSON is the exact rational export. All arithmetic and interval endpoints in this script use Fraction.
No measured value or residual is added to src.
