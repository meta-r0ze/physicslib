# ParticleTransitions — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

**Status (2026-12-10).** No open modelling premise is Decay's own. The lepton widths and the bridge
are in place. Every residue below is either owned by a later library (it is listed there and
named here only so Decay readers can find it) or is mathematics: a defined integral nobody has
evaluated, which carries no modelling choice.

## Owned by later libraries (consumed here when done)

| Residue | Size | Owner |
| --- | --- | --- |
| Hadronic two-loop term of the muon width, coefficient `[-0.0440,-0.0416]` (about `−0.23 ppm`), and the order-three allowance `[0,0.054] ppm` | below the enclosure width | HadronTransitions TODO, "Channels and probes" (hadron spectral function) |
| Strong dressing of the tau: common colour scale `μ*`, `c5 ∈ [0, 566]`, `c₃ ∈ [0, 92]`, `δNP ∈ [-0.010, 0]` | tau hadronic channel | SCOPE "Hadron comparison inputs" (`StrongDressing`), HadronTransitions TODO |
| Tau hadronic channels: the colour-record transition instance | tau hadronic channel | HadronTransitions (`TauHadronic`) |
| Catalogue states to records beyond the leptons | quarks are records only inside composites | HadronAction `EventPassages`; the t is ParticleConstants `TopReserve`, `TopReading` |
| Nearest cheaper final (`SectorStability.NearestGap`) | needs neutrino energies | No charged reader (`ParticleAction.MassHop.neutrino_unread_by_all`); until then the label-level least gap is a many-electron artifact |
| The rate of the radiative final `μ → eγ` (`CatalogueSelection.radiative_template`, `SectorStability.radiative_cheaper`). Its class is settled: a charged-lepton generation change is weak (HadronTransitions `ChannelClass.muon_egamma_weak`, `muon_fastest`) | `μ → eγ` | ParticleTransfer downstream need (radiative suppression from the current and loop kernel) |

When the hadron spectral function exists, read the muon midpoint residual as a test of the E8
`G_F` (`τ ∝ G_F⁻²`): the hadronic-inclusive true midpoint `2.1969780 us` implies `−0.72 ppm`.

## Mathematics only (no E8 work)

- **Optional Lean proofs** of cited mathematics: Reisz's theorem, F1, the two-loop values, the W
  moments and longitudinal terms (W2, W3), the massive-daughter one-loop shift.
- **Orders four to six** (`|c_n| ≤ 1000`, effect `(α/π)⁴ ≈ 3e-11`): each `c_n` is a defined
  continuum integral. A finite-lattice `LoopSeries.amplitudeCoeff` has `O(a²)` artifacts and needs
  the same extrapolation. Reclassify once a published bound exists.
- **`c3` error**: `X3 = −18.3 ± 1.6` (arXiv:2607.02657 eq. 10) is the numerical uncertainty of one
  integral. Tighten if a newer evaluation appears.

Related outside Decay: E8Action's polarization continuum matching (B1, B6) and E8Constants' W/Z
remainder (about `+0.009` in `Δr`) use the same machinery at one loop.

## The test of a held record

- **The test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. In `MuonTransition` a record is an argument and is not built. Build it, or say what is missing.
