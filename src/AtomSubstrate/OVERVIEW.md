# AtomSubstrate — checked structure

| Module | Result | Boundary |
| --- | --- | --- |
| Nucleus | `Nuclide`, `Atom`, lepton counts, charge, baryon and lepton balance for beta changes, capture, alpha emission and fission | Conservation admits channels without deciding which run. |
| Labels | `nuclide_charge` sums catalogue charges to Z. `atom_neutral` cancels them with Z electrons. | Ordering protons first just indexes the sum. |
| ElectronCloud | `Cloud` is a finite set of spin-orbitals. `AtomSystem.toAtom` forgets their labels. | The set excludes duplicate entries. Valid orbital ranges and filling need separate checks. |
| Shells | `orbitalCapacity_eq` and `shellCapacity_eq` count two spin labels for each magnetic label, giving 2(2ℓ+1) and 2n². | The magnetic range is supplied. |
| PairCounts | Two two-state parts have four product states and one antisymmetric state. | Occupation and binding are separate questions. |
| NuclearGraph | `HadronSubstrate.Nucleon` labels pp, pn and nn links. A fully linked group of two protons and two neutrons has 1, 4 and 1 respectively. | Each vertex has three neighbours. Closure and preferred packing need a rule. |
| NuclearPacking | `packing_laws` counts 9, 12 or 11 edges when two tetrahedra share a face, vertex or edge. | Each count assumes the indicated join. |
| NuclearTopology | `triangle_is_minimal_closed` bounds vertices and edges from below by three for a nonempty simple graph of minimum degree two. A triangle attains both. | Connectivity alone permits a single edge. |

[Open questions](TODO.md) · [Assumptions](../../SCOPE.md#atoms)
