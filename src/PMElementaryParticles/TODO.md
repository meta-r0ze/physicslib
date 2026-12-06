# PMElementaryParticles — open work

The admission items below are fields of one shared instance; see the PMAction TODO, Admission.

## Catalogue and spin

- Admit the sixteen-channel representation as the physical mode content (`Catalogue.channels_per_generation`).
- Certify the finite scalar kernel, full character labels, vector restriction and physical mode admission (`CatalogueSpin.positive_word_irreducible`, `restriction_intertwines`, `angular_casimir`).
- Identify photon helicities and W/Z/gluon polarization spaces (`CatalogueGauge.colourCoordinatesEquiv`, `weakCoordinatesEquiv`).
- Admit a scalar Higgs mode and its spin action (`PMConstants.Values.higgsMass`; no EP scalar-mode bridge).

## Persistence filter

- Derive exclusion of isolated colour non-singlets from the interacting pillars; then remove `Catalogue.IsolatedColourPremise`. From Map: KA `ColourMap.vacuum_reference_not_persistent` (an isolated colour record read through the vacuum's reference `L`, which has no colour response, has no correction signal). Open: its two readings, (a) a non-singlet's colour record drifts, (b) colour is read only through the reference. From Margin, without drift: `ColourMap.held_colour_not_persists` (a held colour orientation is left by arbitrarily small gauge rotations). Equal cost of every orientation: `ColourMap.symmetric_move_free`. The dichotomy without that reading: an uncorrected colour angle (irrational step per tick) leaves any set of angles that misses an arc (`PersistenceMechanics.UncorrectedWander.uncorrected_angle_not_persists`), so an isolated record either reads no colour or does not persist. Open: the colour angle's step per tick from the substrate's colour fluctuations (irrational, or a finite orbit), and the step from one U(1) angle to the full colour orbit.
- Derive recurrence and Margin for the candidate modes (`Catalogue.persistent_subset`).
- Check physical observability of neutral modes separately from the invisible class (`PMConstants.ProgramClasses.invisible_iff`).

## Conservation and stability

- Prove joint interacting Q/B/L conservation for admitted external states and each vertex (`WalkCharge.wall_charge_iff`, `CatalogueSelection.lepton_flipWeak`).
- Add spin/colour tensor contractions and nonzero native vertices to the label filter (`CatalogueSelection.Allowed`, `allowedFinals`).
- Derive thresholds over all many-body final states and stable multiplets (`CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`).
- Bound glue/sector-breaking amplitudes (`FootprintNoGo.generation_preserved_iff`); PMElementaryParticlesDecay needs the bound before it infers long lifetimes.

