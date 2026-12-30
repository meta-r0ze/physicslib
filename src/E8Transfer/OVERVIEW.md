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
| Node elimination | `NodeElimination` | Eliminating a node is a Schur complement: the effective link is `c + t₁t₂/(e − E)` (`eliminate_node`). With leg weight `w`, two legs give an amplitude `w` and one leg a probability `w` (`two_legs`, `one_leg`). In a conserving network the legs are in series (`kron_two`, `kron_three`), and two equal legs give `α/2` (`node_series`). |
| Node elimination | `ReferenceNode` | A move that touches the class of the reference has two classes, and a direct move has three (`restoring_two_classes`, `direct_three_classes`). `n` equal legs couple each pair by `α/n` (`star_pair`, `star_three`). |
| Node elimination | `ReferenceNodeBoundary` | A free port gives the series value, and a held port adds a load (`series_iff_no_load`). Any host that is joined only to the node leaves it (`closed_host_response`). The free port is the cheapest (`free_boundary_selected`, `free_boundary_equal`). |
| Routes and the reference | `ReferenceRouting` | A transfer by class `a` avoids the reference class `r` at both ends exactly when `a = r` (`avoids_reference_iff`), so it is direct on the reference's wall exactly then (`direct_iff`, `direct_pair`). |
| Routes and the reference | `ReferenceClassHop` | The reference stays a zero mode exactly if no exchange leaves its class (`stationary_iff`). Then a direct exchange out of its class does nothing to the light states of its wall (`out_of_reference_kills_light`), and only one generation has a carrier that does not touch the class (`touches_reference_class`). |
| Routes and the reference | `CarrierAdmittance` | A matrix that keeps chirality and spin is one number on each chirality (`commutant_chiral`), so it is one number on the reference (`scalar_on_reference`). The sums over hops do not tell the classes apart (`uniform_hop`). |
| Routes and the reference | `SelectiveCarrierRouting` | The joint spatial control for one split direction (`step_completed`, `step_unitary`, `step_readout`); unconditioned shuffles cannot replace it (`no_single_source`). |
| Transfer across a wall | `WallTransfer` | Chirality changes only by transfer between the walls (`chirality_change`); a flavour-blind background transfers every flavour equally (`flavor_blind_transfer`); a winding history carries `(det M)ⁿ` (`history_factor`). |
| Phase of a wall hop | `WallHopPhase` | On one chirality an in-wall hop is a quarter turn times a Hermitian matrix (`sandwich_beta`, `chiral_hop`); two legs give a real reduced coupling (`quarter_turns_cancel`). |
| Transfer rates | `CertainTransferRate` | A two-state transfer `sin²(tτ)` is certain iff `cos(tτ) = 0` (`certain_iff`, `certain_min`, `flip_lower`); principal-branch inversion (`principal_transfer_area`, `principal_through_area`); a rate ratio needs the durations as well as the pulse areas (`principal_transfer_rate_ratio`); a common tick cancels (`common_tick_rate_ratio`). |

## What the lemmas do not say

- **Admittance is not a rate.** `NodeElimination.node_series` and `CertainTransferRate` fix a weight. A rate needs the duration of the event as well (`principal_transfer_rate_ratio`).
- **`WallHopPhase`** gives no operator of the node and no phase of the background. ParticleTransfer `NodeHopPhase` keeps the inner reference axis apart from the time of spacetime.
- **`SelectiveCarrierRouting`** is an exact matrix construction. Steps that move all carriers alike cannot do the same (`no_single_source_realization`): the split needs two sources in one output row. Its price, its timing and its place in the machine are open.
- **`ReferenceClassHop`** takes one class for the reference (`E8Action.PersistenceSelections`). The process that restores the reference is not derived.

## Premise audit

A = PM rule or definition, B = proved substrate result, D = comparison convention (moved to SCOPE "Outside comparisons"), E = open choice. Numbers are SCOPE lines at baseline `97c61b17`. Each library keeps its own rows; open (E) rows are also in its TODO.
Summary and the recurring question: [E8Constants OVERVIEW](../E8Constants/OVERVIEW.md#premise-audit).

| SCOPE | Group and subject | Class | Evidence and remaining choice |
|---|---|---|---|
| 105 | Transfer · node | E | `ReferenceRouting` and `NodeElimination` give incidence and a conditional network response. Port drive and carrier coupling are independent. |
