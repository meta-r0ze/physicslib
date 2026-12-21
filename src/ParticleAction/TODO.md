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
  `persistent_subset_records`. Do not redesign here; a valid field accounting needs per-shell
  cancellation or a non-finite/unbounded demand model. See `tools/inhabitability_audit.md`.

## Named premises (not worked unless a value needs them)

- Nonzero reference content and the independent-phase disturbance contract for
  `robust_fixed_iff`; competing programs and complete edge costs for
  `NodeReferenceSelection.selected_support_singleton`.
- The typed-sector decay contract: the reference/current contract, admitted channel and event
  price of a typed-sector decay.
