# HadronSubstrate — overview

This library holds what a composite is and the counts it reads before any price. The
composite's execution is in [HadronAction](../HadronAction/OVERVIEW.md); masses are in
[HadronConstants](../HadronConstants/OVERVIEW.md). Open work is in [TODO](TODO.md).

A count is not a price. A register cardinality is not an occupation law.

## Composites

| Module | Proved content | Still needed |
|---|---|---|
| `Composite` | Catalogue lists, additive labels, colour neutrality | Occupied state and colour readout |
| `Composite` (`Nucleon.content`) | Three colour-axis slots, charge and baryon labels | Carrier modes and a common execution |
| `Occupancy` | Minimum room of a persistent placement; a colour-neutral composite of coloured carriers has at least χ = 2 cells; tied placements | The persistence predicate and the placement map |

## Counts

| Module | Proved content | Still needed |
|---|---|---|
| `CausalCone` | The one-cycle cone has Δ² = 1849 events | Which work occupies it |
| `Units` | One line πΔ; cell budget α⁻¹ = line + upkeep (the node's other five pillar terms); the largest line phase per cycle; the reference share −1/D | That a record occupies the cell |
| `StrangeCarrier` | Direction-register footprint σ and complement R_M − σ = 167; meson cell coefficient χ + σℓ (π: 2, K: 7) | The register's occupation |
| `ChannelShares` | 14 type-preserving quark channels; unit and half-turn shares; the half-turn share equals the CKM s12 expression | The occupation and signed multiplicity in meson rests |
| `EqualParts` | If a change of places of the parts turns only the sign of the state, each reading of one part is the same for all (`same_reading`). So each quark of p and n has one third of it (`nucleon_share`) | The state of Λ |
| `SingletReference` | Equal 1/D reference share, if the step from one direction to the next does not change the allocation (`rows_equal`) | Funding and execution (HadronAction TODO) |
| `ColourNames` | How a nucleon is in the registers. No two parts of the singlet have one colour, so colour names the parts and the part numbers go with nothing lost (`distinct`, `same_in_each_order`, `lossless`). If a relabeling of the colours gives the record back, spin and u or d are symmetric together: 20 states, N and Δ. So the `5/3` of `AxialCount` does not need the sign of an exchange | The rival that turns its sign at each relabeling has 4 states, no Δ, and the axial count `−1` (`states_odd`, `odd_axial`) |
| `AxialCount`, `SpinFlavor` | Vector and axial spin-flavour counts and ratios; spin-flavour states and coefficients | The current and the joint spin record |
| `ColourReturns` | With one axis exchange per payload, a q q̄ pair reaches all 9 colour states in one step; a common exchange keeps c = c′ and splits them 3 + 6 | Whether a held reading registers once per reachable landing |
| `TollGovernor` | Emission boundary of χ·167 = 334 addresses with weight tollTerm; self-aliasing fraction σ/R_M; uniform χ/Δ per-slot credit | A duration floor and a feedback recurrence |

## Pillar map (review 2026-12-18)

The substrate gives each cell the node's six-term impedance α⁻¹ = πΔ + χ − 1/167 − χ/Δ + Toll
+ Margin (`Units.cell_is_minimal_defect`). The hadron rows spend these terms on composite work.

| Pillar | Hadron booking now | Particle pricing (`RowTemplate`) | State |
|---|---|---|---|
| Capacity | Closed hold Δ² (the cone sets its shape); open holds count cells | Held provision; tau's carried area Δ² | Consistent |
| Rule-1 credit | −1/D reference | −χ reference credit | Consistent |
| Protocol | −πD covering on a closed hold | −πχ holonomy | Consistent |
| Toll | n · tollTerm, the node's Toll term (about 1.2e-5) | legs · α/(1−α) per interface leg | Two currencies; may be different events (emission at the composite boundary versus reflection at an interface) |
| Margin | marginTerm / j, a node term | margin P, the correction cost | Two currencies |
| Governor | Uniform χ/Δ per-slot credit; the whole at rest has unitary gain one (HadronAction `slot_pillars`) | Carried suppression −χσΔ | Whole's feedback derived at rest; no mass term |

The nucleon Toll and Margin coefficients (n, j) were selected by data
(`tools/e8p/.../CompositeMassPulls`: `protonWith`, `neutronWith`). They are not derived.
