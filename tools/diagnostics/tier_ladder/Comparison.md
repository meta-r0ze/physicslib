# Tier Ladder: leading Capacity comparisons

Forward comparisons only; no fitting, correction derivation or selected particle/key identification.
The held-cone Capacity reading is the named F2 TierLadder premise. Canonical ledger values are unchanged.
Ledger enclosures are rounded outwards; ratios and uncertainties are rounded display values.
Data are frozen e8p references. Electron calibration is held fixed; quark data depend on scheme and scale.
Leading multiplicities are supplied identifications, including eta overhead and charm colour dilution.
The top row uses the LEGACY cubic target; it is not either tier-3 lattice cone.

| Particle | Tier | Multiplicity | Cone count / legacy target | Leading (events) | Ledger enclosure (events) | Data / leading ± data error | Citation |
| --- | ---: | ---: | ---: | ---: | --- | --- | --- |
| electron | 0 | 1 | 1 | 1 | [1, 1] | 1 (defining unit) | unit convention |
| muon | 1 | 5 | 43 | 215 | [206.768271, 206.768272] | 0.961712943 ± 2.13953488e-8 | mohr_codata_2025 |
| tau | 2 | 2 | 1849 | 3698 | [3477.00000, 3477.00000] | 0.940335316 ± 0.0000486749594 | pdg_2024 |
| up | 0 | 4.02339181 | 1 | 4.02339181 | [4.02153467, 4.03523334] | 1.05060972 ± 0.0340475373 | pdg_2024 |
| down | 0 | 4.02339181 | 1 | 4.02339181 | [9.04698530, 9.06068397] | 2.28604893 ± 0.0340475373 | pdg_2024 |
| strange | 1 | 4.02339181 | 43 | 173.005848 | [182.974935, 183.131492] | 1.05762284 ± 0.00904917934 | pdg_2024 |
| charm | 2 | 1.34113060 | 1849 | 2479.75049 | [2479.49628, 2480.39649] | 1.00461674 ± 0.00363019404 | pdg_2024 |
| bottom | 2 | 4.02339181 | 1849 | 7439.25146 | [8181.81719, 8184.55693] | 1.10036969 ± 0.00184140277 | pdg_2024 |
| top | 3 | 4 | 79507 | 318028 | [337881.320, 337938.072] | 1.06189098 ± 0.00178448389 | pdg_2024 |

## Tier 3 mismatch

L1 cone = 53019; box cone = 105995; cubic legacy target = 79507.
With the same D anchor multiplicity, compare the two actual cones separately:

| Shape | D × cone (events) | Top data / leading ± data error |
| --- | ---: | --- |
| L1 diamond | 212076 | 1.59240586 ± 0.00267600220 |
| L-infinity box | 423980 | 0.796525934 ± 0.00133854390 |

These ratios are comparison diagnostics, not premises. No norm, multiplicity or correction is selected by proximity to data.
Geometry formulas are proved in PersistencePremises.CausalCones; conditional leading equalities and the top mismatch are in TierLedger.
The tier pattern and key ordering do not derive physical occupation or the massEvents bridge.
