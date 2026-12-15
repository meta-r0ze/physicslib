# ParticleTransitions

Elementary-particle decays: the mass-free rate machinery and the widths on the Tier Ladder rows.
Masses come from `ParticleConstants.Values`. Sits above ParticleConstants and below ParticleTransfer.
Hadron decays are in [HadronTransitions](../HadronTransitions/README.md).

| Start here | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | What is derived, what is compared |
| [TODO](TODO.md) | Open work in order |
| [DecayPremises](DecayPremises.lean) | Every factor of a lepton width, its pillar and premise classes |
| [Values](Values.lean) | Public exports, read by `tools/e8p` |

Each width is built only from registry factors. A Standard Model formula is a `model` premise
until its substrate counterpart is derived. Retired code is deleted; git keeps it.
