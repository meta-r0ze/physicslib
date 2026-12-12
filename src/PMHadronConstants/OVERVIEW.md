# PMHadronConstants — overview of checked results

The per-line and per-part quantities used by the hadron composites. The composites themselves are
in [PMHadrons](../PMHadrons/OVERVIEW.md).

Stage 2 is resolved: `Occupancy` and `EventPassages` stay in PMHadrons; the other candidates are
moved or split.

| Module | Checked result |
| --- | --- |
| `Units` | one line `πΔ` (`line`); one cell's upkeep (`upkeep`, `cellBudget_split`, `upkeep_bounds`, `cell_is_minimal_defect`); the strange step (`strangeStep`); the singlet reference share (`inverseD`) |
| `AxialCount` | `g_A` step 1: vector `1` (`vector_count`), axial `5/3` (`axial_count`, `axial_ratio`), `5/3 = σ/(σ−χ)` (`axial_ratio_eq_invariants`); measured `1.2754` is `0.765` of it |
| `ChannelShares` | 14 type-preserving quark channels (`quarkChannels_count`, `quarkChannels_eq = ν−χ`); one unit share `1/14` (`unitShare_symmetric`) and half-turn share `π/14 = s₁₂` (`halfTurnShare_symmetric`, `halfTurnShare_eq_s12`) |
| `SingletReference` | one reference cell costs one event (`cell_cost`, `D_pos`); the singlet reference share is `1/D`, with ledger credit `−1/D` (`singlet_reference_share`) |
| `TollGovernor` | Toll emission boundary (`emissionBoundary_card`, `emissionWeight_eq_toll`, `emission_nonaliasing`, `emission_self_aliasing`) and Governor cycle share (`governorPerSlot`, `governorCycleTotal`, `governor_restricts`) |
| `StrangeCarrier` | line-carrier footprint `σ` (`lineFootprint_eq`, `lineFootprint_compl`), residual `167` (`residual_eq`), and meson occupancy `χ + σ·line` (`mesonOccupancy`, `pion_occupancy`, `kaon_occupancy`) |
| `SpinFlavor` | SU(6) spin-flavor coefficients `sumG2`, `protonLit`, `sumG2_proton = 57/16`, `sumG2_delta = 33/16` |
| `StrongDressing` | FOPT coefficients `rtauCoeff`, fifth-order bound `c5Estimate`/`c5Max`, electroweak factor `sEW`, four-loop interval `asMtau_lo`/`asMtau_hi`, and `h_bounds` |
