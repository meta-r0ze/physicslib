# PMFermionConstants — open work

## Tier Ladder (in order)

1. Foundations: turn each `model` premise in `CoefficientPremises.workList` into an upstream theorem or a cited PM definition, or show it is a genuine choice. Settle a choice between readings by the Selection Principle and write the comparison as a theorem (pattern: `complete_of_persistence`, `margin_radius_selected`). Do not build rows, decays or composites on a coefficient whose leading premises are still `model`. Physics laws are not premises: `ThreeBodyWeakBound` (payload) and `TwoBodyWeakWidth` (budget) use Standard Model weak rates; derive the E8 rate/width or remove them.
2. Tau residual: the leading form gives 3477.05 against 3477.37 +- 0.18 (-1.8 sigma). Do not fit it; check first whether the leg series or Margin changes at tier two.
3. Readout scale. The canonical rule exists upstream: a read is taken at the mass of the mode that executes it, with no matching log (`PMConstants.ReadScale.matching_log_zero_iff`, `exact_read_on_shell`); a persistent normal mode is read at its rest frequency (`PMConstants.OnShell.scale_at_rest`). Charged leptons are isolated persistent modes, so their rows are read on shell. Open for quarks: `OnShell` needs a persistent isolated mode, which the colour isolation premise denies. Candidate: a colour-record count runs (through the payload, as alpha_s does), so it is read at mu = m (MS-bar at its own mass); the top row is the link budget (zero reserve, y = 1), not a colour count, so it is read on shell. Hint only: v1 matches c and b at MS-bar(m) (-0.5%, 0.0%; pole would be -24%, -12%) and t on shell (+0.1%; MS-bar(m) would be +6.3%). Derive both halves as theorems in FC from the PMConstants rule; u, d, s at mu = m are non-perturbative and need a composite read instead.
4. Quark rows, one record at a time, after the readout scale (item 3): every comparison mixes schemes until it is fixed (MS-bar at 2 GeV for u, d, s; at the own mass for c, b; pole for t). Structure to derive, in order:
   - b (down tier 2): its link is the electron's (`EPLabelGen.links_follow_sector_links`), so it carries every branch like tau (`long_round_trips`). Derive whether it has a carried area and, with no owned colour boundary, no carried suppression (`Localization.carried_suppression` needs boundary coordinates). Hint only: over the colour cone D Delta^2 / eta the data leave about chi Delta^2 / (sigma eta).
   - c (up tier 2): its link is the neutrino's; half its packets keep a closing branch (`up_pattern`). Derive what Economy keeps and whether holonomy applies (`loop_within_refresh` rule). Hint only: the data sit near D Delta^2 / (3 eta).
   - s (down tier 1) and d, u (tier 0): derive the down-family extra over the colour cone (hint: sigma at d, chi sigma at s) and why u has none.
   - t: budget level (`ZeroReserveIdentification` is still a model premise).
5. Remaining mechanisms: `BoundaryHolonomyOwnsPath`, colour Protocol, boundary-chart attachment and orientation readout, primitive A/B/C ownership, record W and R, colour isolation (confinement). A zero minimal-removal price is not a B Governor mechanism.
6. Neutrinos: derive a mass interface for neutral records. The charged interface does not read nu (`MassHop.neutrino_link_unread`).

## Decays (new modules here; EP cannot import the Tier Ladder)

- Muon decay on the Tier Ladder: first prove a positive-electron many-body stability threshold and a two-generation mode/clock/current bridge. Use the total parent mass and massive-daughter phase space. Admit the measure, the charged-current restriction (`SectorStability`, named) and the hazard readout; then recertify the lifetime.
- Tau decays after the tier-2 record: tau mode, electronic branch, hadronic channels; then the common-coupling, finite-W, phase-space and radiative hypotheses. Muon higher-order coefficients contain supplied virtual tau and hadronic terms.

## Generation mass mechanisms

- Derive class/wall/type-resolved carriers, their normalized node-restoring process and the attempt-to-clock map. Determine K/k and its reciprocal branch; do not select from comparisons.
- Derive whether e and u need an extra carrier factor relative to nu and d. Test charge-dependent dressing, wall asymmetry and the conjugate link; derive, do not fit. `NodeCarriers.wall_asymmetry` blocks one common wall law without an execution bridge.
- Decide whether primitive attempts are species-blind; derive the internal-read schedule, same-spectrum replacement family and non-read bills before applying `FlipReadPricing`. Derive any type-dependent flip or orientation from the admitted link, not the supplied spectrum.
- Derive the joint sector/reference rest execution: ownership, event counts, mandatory response, common primitive clock and amplitude-to-count map. Substrate service quotas do not determine carrier attempts.
- Resolve the fermion mass-unit/occupied-phase calibration and full-wall/effective-operator bridge before interpreting the Economy kernel as an electron. Derive first-generation next-order masses.
- Derive the viable/non-viable boundary and admitted disturbance of `PMFermionConstants.CriticalLoop` before selecting a loop deficit as Margin. Bound the varying nonzero singular denominator, including complex carrier phases, before using its conditional spectral error estimate.

- Derive the fermion sector disturbance, deadline and mandatory response work before applying OperationalClock; use KA SectorDisturbance only for its geometric/background inventory, not a selected event rate.
