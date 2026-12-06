# PMFermionConstants — open work

## Tier Ladder (in order)

1. Foundations: turn each `model` premise in `CoefficientPremises.workList` into an upstream theorem or a cited PM definition, or show it is a genuine choice. Settle a choice between readings by the Selection Principle and write the comparison as a theorem (pattern: `complete_of_persistence`, `margin_radius_selected`). Do not build rows, decays or composites on a coefficient whose leading premises are still `model`. Physics laws are not premises: `TwoBodyWeakWidth` (budget) uses a Standard Model weak width; derive the E8 width or remove it.
2. Tau residual: the leading form gives 3477.05 against 3477.37 +- 0.18 (-1.8 sigma). Do not fit it; check first whether the leg series or Margin changes at tier two.
3. Quark rows, compared only as ratios at one common scale (`ReadoutScale`: colour counts run, their ratios persist; t on shell). Data: lattice ratios, scale-free: ms/mud 27.23(10), mc/ms 11.766(30) (FLAG 2024, Nf = 2+1+1); mb/ms 53.93(12), mb/mc 4.577(8) (FNAL/MILC/TUMQCD 2018); mb/mc 4.586(12) (HPQCD 2021). The colour cone `D Delta^n` fails (mb/ms = 43); the old per-record hints were tuned to mixed-scale `m(m)` values and are dropped.
   - Leading forms (2026-12-05) and pulls, leading order: s = `D Delta` (tier 1, closing: the D colour axes over the line, `colour_row`); b = `sigma Delta^2` (tier 2, carried); c = `Delta (Delta + D)` (hint). mc/ms 47/4 = 11.75 (-0.5 FLAG, -1.5 FNAL), mb/ms 215/4 = 53.75 (-1.5), mb/mc 215/47 = 4.574 (-0.3, -1.0). With the template's small terms (unit, -D, legs): 11.81, 54.03, 4.574, all within 1.5 sigma.
   - b: in place. `MassHop.colour_carried_term`: with no owned boundary there is no orientation to reverse and no fixed interaction direction, so a carried branch is held in sigma directions (tau: chi orientations, `third_leading_term`). Open: (i) prove that an owned boundary fixes the interaction direction (tau's count uses direction 0); (ii) Rule 1 for the colour cone: the D colour axes are among the sigma = 1 + D directions, so the cone `D Delta^2` lies inside the carried `sigma Delta^2` and is not paid twice; state this in Lean and then the b row in `RowTemplate` (replace `colourRow`'s carried slot).
   - s: in place at leading order (`colour_row` at tier 1, no carried term since every packet closes).
   - c: up tier 2 (ladder [0, 2, 3]); half its packets keep a closing branch (`up_pattern`), its link is the neutrino's. The form `Delta^2 + D Delta` (one carried area in one direction, plus the colour line) matches but is not derived. Derive what Economy keeps over mixed packets.
   - d, u (tier 0): read through composites; ms/mud gives d + u of about 12.6 in s = `D Delta` units, so not the bare cone D. Open.
   - t: budget level (`ZeroReserveIdentification`, model premise).
4. Remaining mechanisms: `BoundaryHolonomyOwnsPath`, colour Protocol, boundary-chart attachment and orientation readout, primitive A/B/C ownership, record W and R, colour isolation (confinement). A zero minimal-removal price is not a B Governor mechanism.
5. Neutrinos: derive a mass interface for neutral records. The charged interface does not read nu (`MassHop.neutrino_link_unread`).

## Decays (new modules here; EP cannot import the Tier Ladder)

- Muon decay on the Tier Ladder: first prove a positive-electron many-body stability threshold and a two-generation mode/clock/current bridge. Use the total parent mass and massive-daughter phase space. Admit the measure, the charged-current restriction (`SectorStability`, named) and the hazard readout; then recertify the lifetime.
- Tau decays after the tier-2 record: tau mode, electronic branch, hadronic channels; then the common-coupling, finite-W, phase-space and radiative hypotheses. Muon higher-order coefficients contain supplied virtual tau and hadronic terms.
