# PMFermionConstants — open work

Rows and their status are in [OVERVIEW](OVERVIEW.md) ("Rows"). The lepton rows have no `model`
premise left (`BoundaryHolonomyOwnsPath` is a cited reading; SCOPE, Tier Ladder named premises).

## `model` premises (`CoefficientPremises.workList`)

- **t row (budget level).** `ReserveMarginIdentification`, `ZeroReserveIdentification`
  (`LeadingSlots`, `Corrections`). No canonical row uses them. The t row's correction needs the E8
  width at the budget level (the Standard Model width law is deleted).

## Rows

- **d row (tier 0).** u is the cone D (`row_u`). Data in s-row units (s = 171.029): the precise,
  isospin-symmetric ratio ms/mud = 27.23(10) (FLAG 2024) gives u + d = 12.562(46); the split
  mu/md is scheme-dependent through QED (BMW 16 0.485(11)(8)(14), MILC about 0.458, FLAG 0.465(24)),
  so u = 3.95 .. 4.10 and d = 8.46 .. 8.61. The lattice difference: d's two time steps (t+, t-)
  both close every branch, u's only one (`MassHop.rest_on_time_steps`). Readings tested:
  * once per record (as the electron): d = D, u + d = 8, excluded;
  * once per closing time orientation: d = 2D, u + d = 3D = 12, excluded by ms/mud (28.50 against
    27.23(10)), although ms/md 21.4 alone is only +3 sigma.
  Hint from data, not a mechanism: u + d = 4 pi = 12.566 gives ms/mud = 27.220, and with u = D,
  d = 4 pi - D: mu/md = 0.467, ms/md = 19.97 (19.89(48)), Q = 22.6 (eta -> 3 pi: 22.3(8)). Look for
  an E8 reason for a full phase turn per light record (a turn 2 pi per closing time orientation;
  the principal phase per tick, `PMAction.AlignedRestPhase.line_phase_bound`; the rest phase,
  `PMAction.Execution.RestProtocol`). Do not write it until derived. PMFlavor's texture route gives
  d = 8.91 (`PMFlavor.Values.msOverMd_bounds`, conditional on `DownSectorCarriesCabibbo`).
  e8p: add `ms_over_mu` once a sourced FLAG reference is in `Experimental`.
- **t row.** Read on shell (`TopReading`; width bound Decay `TopWidth.top_width_bound`). At budget
  level, y = 1 gives 174.10 GeV against 172.57(29): a 0.9% (about 3000 event) reserve is open
  (`ZeroReserveIdentification`).
- **The muon at -2.3 sigma.** The row is 206.76827225 against 206.7682827(46) (CODATA 2022), about
  1.05(46)e-5 low. The existing small terms are the wrong size (Margin 5.8e-7; one more leg 7.4e-3);
  carried legs do not apply. No principled term of this size yet; do not fit.

## Mechanisms

- **Colour Protocol.**
- **Boundary-chart attachment** (`SubsystemAudit.BoundaryChartAttachment`).
- **Primitive A/B/C ownership.**
- **Record W and R.**
