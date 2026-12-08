# PMElementaryParticles — open work

The catalogue items are part of bridge (b) (PMAction TODO): the walk's labels onto the top-down
record (FC `RowRecord`).

## Catalogue and spin

- **Mode content.** The sixteen channels are the 8 internal carriers on the 2 walls, and a massive
  fermion is one record spanning a left and a right channel (KA `RecordLabels.sixteen_channels`,
  `moving_on_sites`, `catalogue_records`). The neutral right channel `n` has no mass row (FC
  `MassHop.neutrino_unread_by_all`). Channels map to records by their carrier
  (`CatalogueRecords.channelCarrier`, `channel_record`).
- **Spin certificates.** For the fermions the spin is fixed on the records: the continuous spin
  generators commute with the record's Hamiltonian, `S^2 = 3/4` and `S_z = +1/2` (KA
  `RecordLabels.rest_spin`, `spin_casimir`, `moving_spin`), which the finite little group
  (`CatalogueSpin`) could not do. Gauge modes have spin 1 and the scalar spin 0 (`GaugeModes`).
  Open: the finite scalar kernel.

## Persistence filter

- **Neutral observability.** Check physical observability of neutral modes separately from the
  invisible class (`PMConstants.ProgramClasses.invisible_iff`).

## Conservation and stability

- **Conjugation label on records.** Q/B/L hold at the weak, colour and scalar vertices
  (`CatalogueRecords.weak_vertex_allowed`, `colour_vertex_allowed`, `scalar_vertex_allowed`) and along
  each record (`RecordLabels.charge_conserved`, `species_conserved`). Open: the record side of the
  catalogue's conjugation flag (`SignedMatter`), which fixes a decay product's branch sign (Decay
  `MuonTransition`, `ModeRecord.flag_branch_symm`): `ProtocolDynamics.State` has no such label, so
  `ν` and `ν̄` are the same state there. Lead: the record reversal maps a record to the energy `-E`
  mode (`RecordLabels.reversed_rest_mode`).
- **Vertex contractions.** Spin/colour tensor contractions and nonzero native vertices in the label
  filter (`CatalogueSelection.Allowed`, `allowedFinals`).
- **Thresholds.** Over all many-body final states and stable multiplets
  (`CatalogueSelection.ThresholdStable`, `threshold_forbids_decay`).
- **Sector-breaking bound.** Bound glue/sector-breaking amplitudes
  (`FootprintNoGo.generation_preserved_iff`); EP-Decay needs it before inferring long lifetimes.
