# HadronSubstrate — open work

See [OVERVIEW](OVERVIEW.md) for the counts; audit follow-up below.

## Audit follow-up (2026-12-21)

- `SingletReference.singlet_reference_share` and `ChannelShares.unitShare_symmetric` /
  `halfTurnShare_symmetric` are conditional on a full-permutation `hsym`; no physical group and
  transitivity on the four colour rows or the fourteen type-preserving quark channels is proved.
  Direct `unitShare`/`halfTurnShare` uses in `CompositeTemplate`, `PionExecution`, `KaonExecution`,
  `PionLink` and `PionMaintenance` have no transitivity premise at all. See
  `tools/inhabitability_audit.md` §2.
