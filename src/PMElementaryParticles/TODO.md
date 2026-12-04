# PMElementaryParticles — open work

## Tier Ladder (in order)

1. Foundations: work the `model` premises in `CoefficientPremises.workList` in order (leading terms, then corrections, then tier two). Turn each into an upstream theorem or a cited PM definition, or show it is a genuine choice. Do not build further rows, decays or composites on a coefficient whose leading premises are still `model`.
2. Key-to-tier map: derive which tier the records of each generation key hold. Lead: KA `GenerationClock.silent_tier_square` (0, 2, 8 = 2 n^2). The count of three is upstream.
3. Tier-2 record (tau, and b through the shared cone): derive what an isolated tier-2 record holds beyond the tier-1 line. Constraints: A-side, fresh (not sigma on more events), paid by a held structure, leaves mu unchanged. Open sub-steps: the Euler-net pricing bridge (`SliceBoundary.NerveReading`; `cycle_positive_union_reading_impossible`), complete endpoint comparisons (`NoSelfRegulation` does not require them), midpoint position-price subsumption, an R1 failure derived against `TierPersistence`, and area/line coordinate sharing.
4. Remaining rows: charm shift (conjugate link), first-generation next-order masses (u, d), shared-cone floor versus equality (`Localization.GenerationSharesCone`).
5. Remaining mechanisms: `BoundaryHolonomyOwnsPath`, colour Protocol, boundary-chart attachment and orientation readout, primitive A/B/C ownership, record W and R, colour isolation (confinement). A zero minimal-removal price is not a B Governor mechanism.
6. Keep v1/v2 source values, exports and comparison artifacts unchanged. A later mechanism revision is a new version.

## Decays

- Muon conversion to the Tier Ladder: first prove a positive-electron many-body stability threshold and a two-generation mode/clock/current bridge. Use the total parent mass and massive-daughter phase space. Admit the measure, the charged-current restriction (`SectorStability`, named) and the hazard readout; then recertify the lifetime.
- Tau decays after the tier-2 record: tau mode, electronic branch, hadronic channels; then the common-coupling, finite-W, phase-space and radiative hypotheses. Muon higher-order coefficients contain supplied virtual tau and hadronic terms.
- Derive the radiative coefficients, running law and inclusive hadronic factors supplied to lifetime adapters (`MuonQEDLoops`, `TauBranching.branching`).
- Instantiate `PersistenceMechanics.PillarNecessity.Model` for `DecayLaw` from its own execution: corrected identity record and robust viable set (Map, Margin), reserve Capacity, replica Protocol, duration-floor Toll and feedback Governor.

## Catalogue and spin

- Admit the sixteen-channel representation as the physical mode content (`Catalogue.channels_per_generation`).
- Certify the finite scalar kernel, full character labels, vector restriction and physical mode admission (`CatalogueSpin.positive_word_irreducible`, `restriction_intertwines`, `angular_casimir`).
- Identify photon helicities and W/Z/gluon polarization spaces (`CatalogueGauge.colourCoordinatesEquiv`, `weakCoordinatesEquiv`).
- Admit a scalar Higgs mode and its spin action (`PMConstants.Values.higgsMass`; no EP scalar-mode bridge).
- Derive the physical generation-to-family map (`GenerationIndexBridge.table`).

## Persistence filter

- Derive exclusion of isolated colour non-singlets from the interacting pillars; then remove `Catalogue.IsolatedColourPremise`.
- Derive recurrence and Margin for the candidate modes (`Catalogue.persistent_subset`).
- Check physical observability of neutral modes separately from the invisible class (`PMConstants.ProgramClasses.invisible_iff`).

## Conservation, stability and allowed decays

- Prove joint interacting Q/B/L conservation for admitted external states and each vertex (`WalkCharge.wall_charge_iff`, `CatalogueSelection.lepton_flipWeak`).
- Add spin/colour tensor contractions and nonzero native vertices to the label filter (`CatalogueSelection.Allowed`, `allowedFinals`).
- Derive thresholds over all many-body final states and stable multiplets (`CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`); derive which cheaper final attains the nearest gap (`SectorStability`).
- Derive the charged-current-only decay rule and neutrino thresholds; Q/B/L alone allow the radiative final (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`). Consume PMFlavor's radiative suppression result.
- Bound glue/sector-breaking amplitudes before inferring long lifetimes (`FootprintNoGo.generation_preserved_iff`).
- Bind external states and currents to admitted decay executions, then transport partial rates (`ExternalStates`, `CarrierTransitionOperator.substrateOperator`).

## Code cleanup

- Consolidate the repeated budget expression `vevRatio alpha / sqrt 2` into one definition (`CorrectionsWeak.linkBudget`; written out in `SectorCurrency.LinkEventBudget` and `LocalizationFloor`). Needs a build in the loop. The other audit pairs (reflected load, record Margin, phase currencies, `SectorCapacity.LinkBudgetIdentification`) are specializations with different inputs, not duplicate definitions.
- Make the tier-ladder freeze verifiers (`tools/e8p/verify_tier_ladder_freeze.py`, `verify_tier_ladder_v2.py`) check the recorded commit, not the working tree; any later source edit fails them now.
