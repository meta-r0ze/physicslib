# ParticleSubstrate

`PhaseBilling` prices the mode visits of one record and derives the outstanding debt from its reserve trace.

ParticleSubstrate defines the aligned E8 root walk, its clock symmetry, packet
transport and the substrate-side node records. It supplies the spin lift, the
covariant root-link family, the unitary walk, the domain-wall fermion on aligned
roots and the clock action on E8Substrate’s canonical generation keys. Physical
seeds, the coin and the factor order remain inputs; the kinetic constraints fix
the bare rates (`FixedWalk`).

- [OVERVIEW](OVERVIEW.md): checked results.
- [TODO](TODO.md): open work.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.

The node interface, boundary, record, laws, operational action and schedule are
[ParticleAction](../ParticleAction/OVERVIEW.md#node) contracts. This library keeps
the substrate-side transport records used by those contracts.
