# PMElementaryParticles — open work

Admission is two items in the PMAction TODO ("Admission"): (a) preparation, (b) the bridge from the walk to the top-down record (FC `RowRecord`). The catalogue items below are sub-items of (b).

## Catalogue and spin

- Admit the sixteen-channel representation as the physical mode content (`Catalogue.channels_per_generation`).
- Certify the finite scalar kernel, full character labels, vector restriction and physical mode admission (`CatalogueSpin.positive_word_irreducible`, `restriction_intertwines`, `angular_casimir`).
- Identify photon helicities and W/Z/gluon polarization spaces (`CatalogueGauge.colourCoordinatesEquiv`, `weakCoordinatesEquiv`).
- Admit a scalar Higgs mode and its spin action (`PMConstants.Values.higgsMass`; no EP scalar-mode bridge).

## Persistence filter

- Derive exclusion of isolated colour non-singlets from the interacting pillars; then remove `Catalogue.IsolatedColourPremise`. Status:
  - Map and Margin routes (KA `ColourMap`: `vacuum_reference_not_persistent`, `held_colour_not_persists`, `symmetric_move_free`; `UncorrectedWander.robust_set_component`, `robust_set_path`; `lone_colour_no_readout`, `pair_readout_invariant`) show that an isolated non-singlet's colour is unreadable and cannot be part of a persisting record. They do not exclude the object: a record that reads "this object, any colour" is untouched. So confinement is not a record (Map, Margin) statement.
  - Capacity route (`PersistenceMechanics.FluxShells.isolated_source_not_persists`): an isolated source pays for every shell around it, so its maintained field exceeds any intake. Inputs, in order: (1) Gauss's law on the substrate: every closed shell around a colour source has a link carrying colour flux (needs the electric/representation basis of the D4 gauge links; the repo's gauge layer is Euclidean, `GaugeInvariance`); (2) the flux floor: a link carrying a nontrivial representation costs at least `c > 0` over the vacuum (electric Casimir, discrete units as in `FloorSelection`); holds relative to a flux-free vacuum, i.e. at strong gauge coupling; (3) the substrate's gauge coupling, to decide (2): derived in PMAction `GaugePriceScale` (`beta = 1/2` on `Re tr(1 - U)`, `beta_W = 3/2` for colour, from `TollAmplitude`'s unit and complete basis probing once per tick), the strong-coupling side (character coefficient `u = 0.093`, leading string tension positive); the area law at this `beta` is a named lattice input (`AreaLawInput`, PMAction TODO: plain surface counting misses by a factor of about 2, `tools/area_law_surface_count.py`); (4) the record of a coloured object maintains its field each tick (Capacity demand). With (1)-(4), replace the premise by `isolated_source_not_persists`.
- Derive recurrence and Margin for the candidate modes (`Catalogue.persistent_subset`): done for the charged leptons (FC `RowRecord.electron_record_six_pillars`, `muon_binding_holds`, `tau_binding_holds`; heavy rows are `linesComposite`s); open for the other entries (quarks: their rows are ratios at one scale, `ReadoutScale`, and colour records have no owned boundary; neutrinos: no mass interface yet).
- Check physical observability of neutral modes separately from the invisible class (`PMConstants.ProgramClasses.invisible_iff`).

## Conservation and stability

- Prove joint interacting Q/B/L conservation for admitted external states and each vertex (`WalkCharge.wall_charge_iff`, `CatalogueSelection.lepton_flipWeak`). This also fixes a decay product's branch sign (the conjugation label; Decay `MuonTransition`, `ModeRecord.flag_branch_symm`): `ProtocolDynamics.State` has no such label, so `ν` and `ν̄` are the same state there.
- Add spin/colour tensor contractions and nonzero native vertices to the label filter (`CatalogueSelection.Allowed`, `allowedFinals`).
- Derive thresholds over all many-body final states and stable multiplets (`CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`).
- Bound glue/sector-breaking amplitudes (`FootprintNoGo.generation_preserved_iff`); PMElementaryParticlesDecay needs the bound before it infers long lifetimes.

