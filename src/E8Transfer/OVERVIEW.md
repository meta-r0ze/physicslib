# E8Transfer

## What E8Transfer is

`PersistenceMechanics.InformationTransfer` describes three candidate modes. On E8 they are routes relative to the reference:

| Mode | E8 route | Amplitude reading |
| --- | --- | --- |
| Boundary Conduction | In-cycle, avoids the reference | Aperture of the shared interface |
| Capacity Promotion | Through the reference wall | Conductance of the node passage |
| Coordinate Jump | The other wall: two legs and a boundary in series | Series admittance after node elimination |

These lemmas select no Hamiltonian carrier rate, wall-restoring execution or event duration.

**Rate test.** `CertainTransferRate.free_duration_ratio` fixes both pulse areas and one time unit. Varying the other duration realizes every positive rate ratio at the same transfer weight. A common clock unit cancels, while the relative number of ticks matters. `NodeElimination` supplies a coupling only for specified leg amplitudes and energy difference.

## Modules

| Topic | Module | Certifies |
| --- | --- | --- |
| Node elimination | `NodeElimination` | Eliminating a node is a Schur complement: the effective link is `c + t₁t₂/(e − E)` (`eliminate_node`). With leg weight `w`, two legs give an amplitude `w` and one leg a probability `w` (`two_legs`, `one_leg`). |
| Routes and the reference | `ReferenceRouting` | A transfer by class `a` avoids the reference class `r` at both ends exactly when `a = r` (`avoids_reference_iff`), so it is direct on the reference's wall exactly then (`direct_iff`, `direct_pair`). |
| Routes and the reference | `SelectiveCarrierRouting` | The joint spatial control for one split direction (`step_completed`, `step_unitary`, `step_readout`); unconditioned shuffles cannot replace it (`no_single_source`). |
| Transfer across a wall | `WallTransfer` | Chirality changes only by transfer between the walls (`chirality_change`); a flavour-blind background transfers every flavour equally (`flavor_blind_transfer`); a winding history carries `(det M)ⁿ` (`history_factor`). |
| Phase of a wall hop | `WallHopPhase` | On one chirality an in-wall hop is a quarter turn times a Hermitian matrix (`sandwich_beta`, `chiral_hop`); two legs give a real reduced coupling (`quarter_turns_cancel`). |
| Transfer rates | `CertainTransferRate` | A two-state transfer `sin²(tτ)` is certain iff `cos(tτ) = 0` (`certain_iff`, `certain_min`, `flip_lower`); principal-branch inversion (`principal_transfer_area`, `principal_through_area`); a rate ratio needs the durations as well as the pulse areas (`principal_transfer_rate_ratio`); a common tick cancels (`common_tick_rate_ratio`). |

## Notes moved from E8Action OVERVIEW

- `SelectiveCarrierRouting` isolates the joint spatial control needed for one split direction. `native_projector_from_selector` derives its fixed projector from the completed internal circuit for i alpha_j beta. `step_completed` factors the direction into a selective neighbour route, on-site beta echo and inverse route; `step_unitary`, `step_readout`, `step_fixes_even` and `step_supported` give the full-label completion, all-state readout and the original three-source support. `route_even` retains intermediate even-mode translation, so endpoint restoration is not zero primitive work. `singleSource_mul`, `no_single_source` and `no_single_source_realization` show why unconditioned shuffles interleaved with on-site controls cannot replace the joint control: the specified split has two spatial inputs in one output row at nontrivial angles (a five-site witness). `singleSource_readout` shows that using even carrier amplitudes cannot evade this obstruction under the same on-site readout. This is an exact matrix construction; native admission/pricing/timing of the spectral selective route, the spatial permutation, inter-wall crossing and full walk selection remain open.
- `WallHopPhase`: on one chirality the Wilson term drops out (`sandwich_beta`) and an in-wall hop
  is a quarter turn times a Hermitian matrix (`chiral_hop`); two such legs give a real reduced
  coupling for real leg eigenvalues (`quarter_turns_cancel`). This scalar cancellation
  supplies no node operator or background holonomy. Flavor `NodeHopPhase` separates the
  internal reference axis from spacetime time and tests the distinct hop/update candidates.
- `CertainTransferRate.principal_transfer_area` and `principal_through_area` invert the transferred
  and untransferred weights on the nonnegative principal branch. The ratio of two transfer rates
  depends on their durations as well as their pulse areas (`principal_transfer_rate_ratio`).
- `CertainTransferRate`: a two-state transfer `sin²(tτ)` is certain iff `cos(tτ) = 0` (`certain_iff`),
  so a certain event of duration `τ` has `tτ ≥ π/2` (`certain_min`) and flip at least `rπ/(4τ)`
  (`flip_lower`). Admittance (`NodeAmplitude`'s `K = 1`) fixes the carrier's rate only with the event's
  duration.

## Premise audit

A = PM rule or definition, B = proved substrate result, D = comparison convention (moved to SCOPE "Outside comparisons"), E = open choice. Numbers are SCOPE lines at baseline `97c61b17`. Each library keeps its own rows; open (E) rows are also in its TODO.
Summary and the recurring question: [E8Constants OVERVIEW](../E8Constants/OVERVIEW.md#premise-audit).

| SCOPE | Group and subject | Class | Evidence and remaining choice |
|---|---|---|---|
| 105 | Transfer · node | E | `ReferenceRouting` and `NodeElimination` give incidence and a conditional network response. Port drive and carrier coupling are independent. |
