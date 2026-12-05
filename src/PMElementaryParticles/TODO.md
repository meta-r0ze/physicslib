# PMElementaryParticles — open work

## Decays

- Derive the radiative coefficients, running law and inclusive hadronic factors supplied to lifetime adapters (`MuonQEDLoops`, `TauBranching.branching`).
- Instantiate `PersistenceMechanics.PillarNecessity.Model` for `DecayLaw` from its own execution: corrected identity record and robust viable set (Map, Margin), reserve Capacity, replica Protocol, duration-floor Toll and feedback Governor.

## Catalogue and spin

- Admit the sixteen-channel representation as the physical mode content (`Catalogue.channels_per_generation`).
- Certify the finite scalar kernel, full character labels, vector restriction and physical mode admission (`CatalogueSpin.positive_word_irreducible`, `restriction_intertwines`, `angular_casimir`).
- Identify photon helicities and W/Z/gluon polarization spaces (`CatalogueGauge.colourCoordinatesEquiv`, `weakCoordinatesEquiv`).
- Admit a scalar Higgs mode and its spin action (`PMConstants.Values.higgsMass`; no EP scalar-mode bridge).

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

## Legacy mass ledgers (retire)

- Quark ledgers are retired; PMHadrons, PMAtoms and the e8p muon/tau rows read `PMFermionConstants.Values`. The lepton ledger (`PMSubstrate.SpeciesFootprints.Lepton`, `LeptonMasses`, tau 3477 exactly) remains only for the EP decay modules below FC (`MuonLifetime*`, `TauLifetime*`, `TauBranching`, `TauE8`, `PhysicalUnits`, `LeptonLifetime`, `MuonQEDLoops`) and e8p `TauInputs`. Give those modules the lepton masses as hypotheses or move them above FC (FC TODO, Decays); then delete both files and the EP `Values` lepton exports.
