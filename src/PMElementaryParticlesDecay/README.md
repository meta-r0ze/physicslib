# PMElementaryParticlesDecay

Elementary-particle decays on the Tier Ladder rows. Masses come from `PMFermionConstants.Values`;
the mass-free rate machinery (contact width, phase factors, measure, survival law) is in
PMElementaryParticles. Hadron decays will get their own library (PMHadronDecay) later.

| Start here | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | What is derived, what is compared |
| [TODO](TODO.md) | Open work in order |
| [DecayPremises](DecayPremises.lean) | Every factor of a lepton width, its pillar and premise classes |
| [Values](Values.lean) | Public exports, read by `tools/e8p` |

Each width is built only from registry factors. A Standard Model formula is a `model` premise
until its substrate counterpart is derived. Retired code is deleted; git keeps it.
