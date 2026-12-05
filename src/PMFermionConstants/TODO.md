# PMFermionConstants — open work

## Tier Ladder (in order)

1. Foundations: turn each `model` premise in `CoefficientPremises.workList` into an upstream theorem or a cited PM definition, or show it is a genuine choice. Settle a choice between readings by the Selection Principle and write the comparison as a theorem (pattern: `complete_of_persistence`, `margin_radius_selected`). Do not build rows, decays or composites on a coefficient whose leading premises are still `model`.
2. Top saturation. `MassHop.ladder` (a family's generations hold strictly increasing levels) is the only premise that lifts the top from an area to the budget. Ground it (generic lemma in PersistenceMechanics: distinguishability or one shared held level per family) or replace it with a C-side reason the up-family third-generation link has zero reserve (`LeadingSlots.zero_reserve_mass`; lead: the u/nu link is aligned with the vacuum link, `PMConstants.LinkMass.link_charge_one`). Closing patterns do not separate the top from tau and b.
3. Tau row. Decide how A's sigma Delta line enters: added, subsumed (a carried branch already holds the configuration; Rule 1 no double payment) or credited (something else maintains it); this is `Localization.GenerationSharesCone`. Lead for "credited": the leading term counts the carried area once in each Toll configuration; if the two copies share exactly A's held line, Rule 1 (no double payment) counts the overlap once, so the line enters with a minus sign (inclusion-exclusion). Prove or refute the overlap: is A's held line fixed by `flipOrientation`, and is it the whole intersection? Carry over C's tier-independent boundary terms from mu. Check the reading behind `MassHop.third_leading_term` (carried branch held in both Toll configurations; two link halves would also give 2). Add a tau coefficient to the registry. Must leave mu unchanged.
4. Quark rows (d, s, b; u, c, t): combine the tiers (`declared_tier_sets`) with the colour record (D, eta); derive whether colour holds its own region per tier or shares A's.
5. Clock-placement robustness in Lean. `tools/mass_hop_placements.py` shows all ten aligned placements give the same hop data (labels of the glue keys may permute). Lean has only the certified one. The five in its W(A4) orbit follow by transport (W(A4) fixes the clock plane); the other orbit of five needs a certificate or a clock-preserving map.
6. Remaining mechanisms: `BoundaryHolonomyOwnsPath`, colour Protocol, boundary-chart attachment and orientation readout, primitive A/B/C ownership, record W and R, colour isolation (confinement). A zero minimal-removal price is not a B Governor mechanism.
7. Readout scale: state at what scale a record's mass is read before any quark comparison (quark masses run).
8. Neutrinos: prove that nu has no charged ladder (it follows the up pattern but nu_R is map-invisible, EP `Catalogue`); derive a mass interface for neutral records.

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
