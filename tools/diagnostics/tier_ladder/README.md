# Tier Ladder leading comparisons

Forward diagnostic only. Read the canonical geometric invariants and unchanged
certified ledger intervals from Lean, then compare frozen e8p references with
the named leading terms. No norm, multiplicity or correction is fitted.
See [Comparison.md](Comparison.md) for data-over-leading ratios and the separate
tier-3 mismatch. Quark references depend on scheme and scale. The electron row
is the defining unit, not an independent prediction; its calibration is held fixed.

From the repository root (fast check only):

```sh
./build.sh lean tools/diagnostics/tier_ladder/TierInput.lean > /tmp/tier-input.log
python3 tools/diagnostics/tier_ladder/tier_ladder.py \
  --input /tmp/tier-input.log --output tools/diagnostics/tier_ladder/Comparison.md \
  --snapshot tools/diagnostics/tier_ladder/input.json
```

Replay the exact frozen snapshot:

```sh
python3 tools/diagnostics/tier_ladder/tier_ladder.py \
  --input tools/diagnostics/tier_ladder/input.json --output /tmp/tier-comparison.md
```

`TierInput.lean` exports Delta, sigma, chi, D and RM from E8Values, plus e8p's
certified bounds and frozen Experimental references. `eta=(RM-1)/RM` is the
canonical E8Values.overhead definition. The script uses rational arithmetic;
display rounding does not add precision to the ledger certificates.
The cone formulas are proved in PersistencePremises.CausalCones. TierLedger
owns the conditional leading Capacity statements and multiplicity admissions.
The top's legacy cubic target is labelled separately from both actual cones.
Measured data appear only in this tools diagnostic, not in the model.
