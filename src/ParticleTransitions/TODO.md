# ParticleTransitions — open work

Each decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is
`MuonDecay.muonChannel`, rate = full width); results are in [OVERVIEW](OVERVIEW.md).

## Inclusive lepton widths

- Construct the dressed charged decay and identify its final channels.
- Derive the virtual subtraction, hard samples and soft sum with all weights.
- Control regulator removal and prove the normalized spectrum gives F1.
- Verify the two-loop graph and subgraph conditions and the coupling scheme.
- Bound daughter-dependent second and third orders and mixed QED and W terms separately. A bound on a ratio does not bound both widths.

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

## Remaining estimates

- Justify the bounds on orders four through six and the separate tail beyond six.
- **`c3` error**: `X3 = −18.3 ± 1.6` (arXiv:2607.02657 eq. 10) is the numerical uncertainty of one
  integral. Tighten if a newer evaluation appears.

Related outside Decay: E8Action's polarization continuum matching (B1, B6) and E8Constants' W/Z
remainder (about `+0.009` in `Δr`) use the same machinery at one loop.

## The test of a held record

- **The test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. In `MuonTransition` a record is an argument and is not built. Build it, or say what is missing.

## Borrowed terms to replace

Names are fine. Here a borrowed term does work that PM or E8 has to do. Say each one as an operation of a held system, and then derive it or put it in SCOPE as a premise.

| Borrowed | Where | What it has to be in PM |
| --- | --- | --- |
| Loop coefficients of the muon and tau widths | `MuonDecay`, `TauLeptonic`, `DaughterCorrection` | What the light takes along when a label changes, first with one wave of light (`HadronTransitions.NeutronLight` has the outer part) |
| Exchange of a W between two currents | `WExchangeRate`, `TopWidth` | One read of a label at one wall by a link that costs much, so that it is over in a short time (`E8Transfer.NodeElimination`) |
| The flux `1/(2m)` of a rate | `MuonRate`, `ElectronMeasure` | The number of ticks that a held record has for each unit of time (`E8Transitions.HowFast` has a rate from a pulse alone) |
