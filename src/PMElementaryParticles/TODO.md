# PMElementaryParticles — open work

The catalogue items are part of bridge (b) (PMAction TODO): the walk's labels onto the top-down
record (FC `RowRecord`).

## Catalogue and spin

- **Mode content.** The sixteen channels are the 8 internal carriers on the 2 walls, and a massive
  fermion is one record spanning a left and a right channel (KA `RecordLabels.sixteen_channels`,
  `moving_on_sites`, `catalogue_records`). Open: the record of a neutral right channel `n` with no
  mass interface (FC TODO, neutrinos), and the map from `Catalogue.Channels` to these records.
- **Spin certificates.** The finite scalar kernel, full character labels, vector restriction and
  physical mode admission (`CatalogueSpin.positive_word_irreducible`, `restriction_intertwines`,
  `angular_casimir`).
- **Gauge polarizations.** Photon helicities and W/Z/gluon polarization spaces
  (`CatalogueGauge.colourCoordinatesEquiv`, `weakCoordinatesEquiv`).
- **Scalar mode.** A scalar Higgs mode and its spin action (`PMConstants.Values.higgsMass`; no EP
  scalar-mode bridge).

## Confinement (`Catalogue.IsolatedColourPremise`)

The Capacity route replaces the premise by `PersistenceMechanics.FluxShells.isolated_source_not_persists`
(the Map and Margin routes cannot: OVERVIEW, "Persistence filter"). Its inputs:

- **Gauss's law on the substrate.** Every closed shell around a colour source has a link carrying
  colour flux. Needs the electric (representation) basis of the D4 gauge links; the gauge layer is
  Euclidean (`GaugeInvariance`).
- **The flux floor.** A link carrying a nontrivial representation costs at least `c > 0` over the
  vacuum (electric Casimir, discrete units as in `FloorSelection`). At the derived coupling
  (`PMAction.GaugePriceScale`, `beta = 1/2`) this is the named lattice input `AreaLawInput` (SCOPE).
- **Maintained field.** The record of a coloured object maintains its field each tick (Capacity
  demand).

## Persistence filter

- **Quark records.** Recurrence and Margin for the quark entries (`Catalogue.persistent_subset`;
  rows are ratios at one scale, `ReadoutScale`; colour records have no owned boundary). The
  charged leptons are done (FC `RowRecord`).
- **Neutrino records.** Need a mass interface for neutral records (FC TODO).
- **Neutral observability.** Check physical observability of neutral modes separately from the
  invisible class (`PMConstants.ProgramClasses.invisible_iff`).

## Conservation and stability

- **Joint Q/B/L conservation** for admitted external states and each vertex
  (`WalkCharge.wall_charge_iff`, `CatalogueSelection.lepton_flipWeak`). This also fixes a decay
  product's branch sign, its conjugation label (Decay `MuonTransition`, `ModeRecord.flag_branch_symm`):
  `ProtocolDynamics.State` has no such label, so `ν` and `ν̄` are the same state there.
- **Vertex contractions.** Spin/colour tensor contractions and nonzero native vertices in the label
  filter (`CatalogueSelection.Allowed`, `allowedFinals`).
- **Thresholds.** Over all many-body final states and stable multiplets
  (`CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`).
- **Sector-breaking bound.** Bound glue/sector-breaking amplitudes
  (`FootprintNoGo.generation_preserved_iff`); EP-Decay needs it before inferring long lifetimes.
