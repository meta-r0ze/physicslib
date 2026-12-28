# HadronSubstrate — open work

See [OVERVIEW](OVERVIEW.md) for the counts; audit follow-up below.

## Audit follow-up (2026-12-21)

- `ChannelShares.unitShare_symmetric` / `halfTurnShare_symmetric` ask for each permutation of the 14 type-preserving quark channels. One move that goes through all of them is enough (`PersistenceMechanics.CapacityPartitioning.move_share`). Find one on the substrate: 6 of the channels are colour carriers and 8 are spinor carriers, so say first if a move can join the two kinds.
  Direct `unitShare`/`halfTurnShare` uses in `CompositeTemplate`, `PionExecution`, `KaonExecution`,
  `PionLink` and `PionMaintenance` have no such premise at all. See
  `tools/premise_audit.md` §2.
- `SingletReference.rows_equal` asks that the step from one direction to the next (`AvailabilityAudit.dirTick`) does not change the allocation of the reference. Derive this for the record that pays it.
