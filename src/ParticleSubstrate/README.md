# ParticleSubstrate

KA defines the aligned E8 root walk, its clock symmetry and the node machine.
It supplies the spin lift, the covariant root-link family, the unitary walk, the
domain-wall fermion on aligned roots and the clock action on E8Substrate’s canonical generation keys. The node
machine handles registration, records and decay. Physical seeds, the coin and
the factor order remain inputs; the kinetic constraints fix the bare rates
(`FixedWalk`).

- [OVERVIEW](OVERVIEW.md): checked results.
- [TODO](TODO.md): open work.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.

`NodeAction` now exposes the node's operational action per tick through the generic
`PersistenceMechanics.OperationalBilling` bridge. It derives the global equality under local
phase/work balance and bounded-debt hypotheses, not a supplied global bill. The actual node
primitive execution, calibrated prices, physical clock and phase coupling remain open. The
balanced 32-service census and Born readout alone do not select them or class-1 event order.


`NodeLaws` supplies H-independent unitary response, Born constraints, stationary reference
admission and the actual refresh capacity/order ledger. See `tools/node_laws_report.md`.
No generator, occupied mode or theta is selected. The canonical stationary-part attachment
reuses CompositeExecution's host; reference ownership/metadata and physical repair pricing
remain open. The residual availability is 11/43, distinct from the refresh rate 1/43.
