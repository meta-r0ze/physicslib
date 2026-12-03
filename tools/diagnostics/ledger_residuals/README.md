# Legacy fermion ledger residual targets

Forward comparisons from e8p's certified Catalog intervals and frozen Experimental
references. Nothing here fits parameters or supplies a premise to src. The electron
is the unit calibration; quark comparisons depend on scheme and scale. Data errors
and model-enclosure widths are kept separate. See [ResidualTargets.md](ResidualTargets.md)
for all nine rows, Toll/Margin/alpha normalizations, and one- and two-error checks.
The muon one-Toll reading is a target for a mechanism, not a derived transition.

From the repository root (fast Lean check only):

```sh
./build.sh lean tools/diagnostics/ledger_residuals/LedgerInput.lean > /tmp/ledger-input.log
python3 tools/diagnostics/ledger_residuals/ledger_residuals.py \
  --input /tmp/ledger-input.log \
  --output tools/diagnostics/ledger_residuals/ResidualTargets.md \
  --snapshot tools/diagnostics/ledger_residuals/input.json
```

Replay the frozen exact-rational snapshot without Lean:

```sh
python3 tools/diagnostics/ledger_residuals/ledger_residuals.py \
  --input tools/diagnostics/ledger_residuals/input.json --output /tmp/residual-targets.md
```

`LedgerInput.lean` reads canonical e8p bounds and references; it introduces no
physical formula or measured value in src. `ledger_residuals.py` uses rational
interval arithmetic. Report midpoints are display conventions, not additional
precision in the certified model. The calibration's own uncertainty is not
propagated; the electron-unit input is held fixed in this diagnostic.
