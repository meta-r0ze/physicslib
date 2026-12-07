# PMElementaryParticles — open work

The catalogue items are part of bridge (b) (PMAction TODO): the walk's labels onto the top-down
record (FC `RowRecord`).

## Catalogue and spin

- **Mode content.** The sixteen channels are the 8 internal carriers on the 2 walls, and a massive
  fermion is one record spanning a left and a right channel (KA `RecordLabels.sixteen_channels`,
  `moving_on_sites`, `catalogue_records`). Open: the record of a neutral right channel `n` with no
  mass interface (FC TODO, neutrinos), and the map from `Catalogue.Channels` to these records.
- **Spin certificates.** For the fermions the spin is fixed on the records: the continuous spin
  generators commute with the record's Hamiltonian, `S^2 = 3/4` and `S_z = +1/2` (KA
  `RecordLabels.rest_spin`, `spin_casimir`, `moving_spin`), which the finite little group
  (`CatalogueSpin`) could not do. Open: the vector restriction for the gauge modes (needs the gauge
  records) and the finite scalar kernel.
- **Gauge polarizations.** Photon helicities and W/Z/gluon polarization spaces
  (`CatalogueGauge.colourCoordinatesEquiv`, `weakCoordinatesEquiv`).
- **Scalar mode.** A scalar Higgs mode and its spin action (`PMConstants.Values.higgsMass`; no EP
  scalar-mode bridge).

## Confinement (`Catalogue.IsolatedColourPremise`)

`ColourConfinement.isolated_colour` derives the premise for any persistence whose non-singlet
objects keep their colour field (`ColourField`); Gauss (`fundamental_no_fixed`,
`conjugate_no_fixed`, `adjoint_no_fixed`) and the floor (`fluxFloor`, from
`RequirementComplement.colour_requirement`) are in place.

- **Coloured records.** Give each non-singlet catalogue object its record with its `ColourField`
  (shells, flux links, demand). This is the quark-record item below.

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
