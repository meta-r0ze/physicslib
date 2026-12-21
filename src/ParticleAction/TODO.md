# ParticleAction — open work

The catalogue has no open items. The node's laws hold for every admitted update (OVERVIEW,
"Node"). Its primitive program, prices, owners, ports and deadlines are named implementation
premises, not open work: OVERVIEW, "Lessons from the node and flavour work".

Questions about pricing the `MassHop` and `NeutralCarriers` routes belong in the
[ParticleConstants TODO](../ParticleConstants/TODO.md).

## Review items (2026-12-21)

- **`ColourField` / `ColouredRecord` are uninhabitable.** `ColourConfinement.isEmpty_colourField`
  proves no finite-demand model `m` admits `ColourField m`: disjoint shells each carry a
  `fluxFloor > 0` link, so the claimed fixed bound `m.demand` is contradicted. Consequently
  `isEmpty_colouredRecord_nonsinglet` proves `ColouredRecord o m` empty for every non-singlet `o`.
  Affected: `coloured_source_not_persists` (its `hfield` hypothesis is impossible),
  `isolated_colour` (its `hfield` for non-singlets is impossible), `coloured_gauss` and
  `coloured_support_unbounded` (their `ColouredRecord`/non-singlet hypotheses are impossible),
  and the non-singlet branch of `RecordPersists` / `isolated_colour_records` /
  `persistent_subset_records`. Reading (2026-12-21): this emptiness is the confinement result, not
  a broken accounting. `ColourField` bundles Gauss (flux on every shell) with "the record's
  demand covers its field"; `isEmpty_colourField` says no record can do both, i.e. an isolated
  coloured source cannot pay for its field. The theorems that take `ColourField` as a hypothesis
  state that content as a vacuous implication. Restate them in the direct form: Gauss on disjoint
  shells ⇒ the field cost exceeds every bound (`FluxShells.isolated_source_not_persists`), so no
  record with a non-singlet source covers its field. See `tools/inhabitability_audit.md`.

## Named premises (not worked unless a value needs them)

- Nonzero reference content and the independent-phase disturbance contract for
  `robust_fixed_iff`; competing programs and complete edge costs for
  `NodeReferenceSelection.selected_support_singleton`.
- The typed-sector decay contract: the reference/current contract, admitted channel and event
  price of a typed-sector decay.

- **Uniform-slot audit follow-up (2026-12-21).** `WireReferenceCost.uniform_slot_weights` uses
  the counting measure directly, and `uniform_if_maximin` only carries a maximin premise;
  `uniform_if_inherited` is the proved channel-symmetry route (requires the inherited law `hP`).
  Establish the writer's physical population/symmetry premise before reading these as uniform
  initial data. See `tools/inhabitability_audit.md` §2.
