# PMFermionConstants — open work

## Tier Ladder (in order)

1. Foundations: turn each `model` premise in `CoefficientPremises.workList` into an upstream theorem or a cited PM definition, or show it is a genuine choice. Settle a choice between readings by the Selection Principle and write the comparison as a theorem (pattern: `complete_of_persistence`, `margin_radius_selected`). Do not build rows, decays or composites on a coefficient whose leading premises are still `model`.
2. Tau row, one pillar at a time on E8; then do the arithmetic. The value 3477.05 (measured 3477.37 +- 0.18) is a hint until every pillar below is proved.
   - Capacity. C: the carried area chi Delta^2 (`MassHop.third_area`, `third_leading_term`): proved count. A: the line sigma Delta, as for mu (`Localization.line_inside_area` under the existing `LocalizationByBoundary` premise; no fresh tier-2 coordinate, `TierTwoGap.A_has_no_fresh_two`). Settled once the build passes.
   - Toll. Legs (sigma + chi) a/(1 - a): as mu (legs complete, `CorrectionsII.isolated_tolls`, `complete_of_persistence`). Settled. Toll cannot supply tau's -sigma Delta: PM-1's sign rule makes Toll spend (its transitions add); only Governor (restriction) and Protocol (merging) lower a count (`PersistencePremises.restriction_lowers`, `merging_lowers`). No other library uses Toll for a Delta-scale term (hadrons: k Z_TOL per boundary leg; EP: registrations per period; KA: tick floor and alpha per leg). The "non-aliasing exclusion" route was mis-signed and is retired.
   - Governor of the carried subsystem: the open term. Read the carried branches as C's nested subsystem (PM-3 Rule 1) with its own six pillars: Capacity chi Delta^2, Map the two Toll configurations, Protocol -D, Governor, Toll legs, Margin. Candidate: A's line lies inside the carried area (`Localization.line_inside_area`), so Rule 1 pays it once inside the area, and the subsystem's Governor suppresses the carried transitions that would land on the record's own sigma coordinates each tick: -sigma Delta. Prove the suppression count (sigma per tick, once for the subsystem, not per orientation copy) and that the line is not also paid by A. Quark check: colour must not get this term (v1 b has none); find why (no owned boundary, so no carried subsystem of this kind, or a different count).
   - Protocol. Return coordination saves D (`third_return_coordination`, reading of PM-1 Protocol). Holonomy: why mu pays the 2 pi covering phase (`CorrectionsIIProtocol.spherical_phase`, model premise `BoundaryHolonomyOwnsPath`; a real covering needs held dimension 2, `P3_not_tier_one`) and tau does not. Candidate (`MassHop.loop_within_refresh`): the 2 pi covering phase is saved only along a closing branch (a valid PM-1 transition, `BranchPricing`). mu has one in every packet; tau has none in any packet. It must be closing branches, not returns before the refresh, or Economy would move tau onto its tick-42 packets. Put this rule in the holonomy registry entry next to `DegreeOneBoundaryCovering` (it refines "one closure per refresh"). `BoundaryHolonomyOwnsPath` is a different premise (P1 path saving not billed twice) and stays open.
   - Map. -chi, as mu: the parent shares its two references once (`BoundaryCredits.credit_bound`, `two_references_shared_once`). Settled.
   - Governor. 0, tier-independent (`Coefficients.governor_price_reference`). Settled.
   - Margin. Delta marginTerm / provision (`CorrectionsII.margin_formula`): below 1e-7 for tau. Settled.
   - Registry: after all pillars, add the tau coefficient with premise classes and check mu is unchanged.
3. Quark rows (d, s, b; u, c, t): combine the tiers (`declared_tier_sets`) with the colour record (D, eta); derive whether colour holds its own region per tier or shares A's.
4. Remaining mechanisms: `BoundaryHolonomyOwnsPath`, colour Protocol, boundary-chart attachment and orientation readout, primitive A/B/C ownership, record W and R, colour isolation (confinement). A zero minimal-removal price is not a B Governor mechanism.
5. Readout scale: state at what scale a record's mass is read before any quark comparison (quark masses run).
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
