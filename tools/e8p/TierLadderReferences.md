# Official Tier Ladder comparison reference record

The convention in `TierLadderPredictions.lean` was registered before reference
loading or evaluation. All 1,255 `src/` files and SCOPE were hash-frozen before
loading these masses. The manifest is `tier_ladder_source_freeze.json`;
`verify_tier_ladder_freeze.py` checks it. Predictions and premises come only
from `PMElementaryParticles.Values.tierLadderBounds/tierLadderPremises`.

Reference edition: S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024).

| Reference | Quoted mass | Convention |
|---|---|---|
| e | 0.51099895000 ± 0.00000000015 MeV | Pole; electron/electron is exactly 1 |
| mu | 105.6583755 ± 0.0000023 MeV | Pole |
| tau | 1776.93 ± 0.09 MeV | Pole |
| s | 93.5 ± 0.8 MeV (90% CL) | MS-bar at 2 GeV, scheme-dependent |
| b MS-bar | 4.183 ± 0.007 GeV (90% CL) | At its own mass, scheme-dependent |
| b pole | 4.78 ± 0.06 GeV | Quoted two-loop conversion estimate, scheme-dependent |
| t | 172.57 ± 0.29 GeV | Direct reconstruction; pole interpretation, scheme-dependent |

Sources: [lepton summary, pp. 1–2](https://pdg.lbl.gov/2024/tables/rpp2024-sum-leptons.pdf),
[quark summary, pp. 1–2](https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf),
[b-quark listing, p. 1](https://pdg.lbl.gov/2024/listings/rpp2024-list-b-quark.pdf).
The bottom listing's pole estimate converts its older 4.18 +0.04/-0.03 GeV
input; it is printed as quoted, not recalculated from the summary average.
It is not an independent experimental observation.

Reporting rules fixed before the first evaluation: signed differences are
prediction minus reference; central-value inclusion decides interval status.
Quoted errors are printed unchanged. For s and b MS-bar, the requested sigma
column uses Gaussian-equivalent sigma = the quoted 90%-CL half-width divided
by 1.6448536269514722. This is a reporting assumption, not a likelihood
reconstruction; scheme/theory uncertainties need not be Gaussian. Independent
numerator/electron errors are propagated in quadrature; no covariance is
supplied. Enclosure rounding is not a statistical model uncertainty. No
aggregate score, endpoint selection or model adjustment follows the report.

Run only after building e8p: `.lake/build/bin/e8p --tier-ladder`.
The official saved run is [e8p_output.txt](e8p_output.txt). Up and down are
not derived (first-order kernel); charm is not derived (held tier open).

Compilation repair before comparison: the end-of-round e8p build found that
PMFlavor.TextureZeroReadout referred to PMSubstrate.E8Values without importing
it. The first source change after reference loading was adding that import;
no formula, bound, theorem statement or premise changed. The manifest records
both hashes and the reason. All new model files retain their pre-reference
hashes. The official comparison was still unrun when this repair was recorded.

The official Tier Ladder section is appended once to `e8p_output.txt`.
The preceding legacy catalog snapshot is preserved without re-evaluation;
it is not this round's official model comparison. `tier_ladder_run.json`
records the command, freeze/report/output hashes and run time.

Second pre-comparison compilation repair: PMAction.CyclicSpectrum.rotate_value
was private although WallRestPhase reuses it after the canonical-code move.
It is now public; its statement and proof are identical. The manifest records
both hashes. No source formula, prediction bound or premise changed.
