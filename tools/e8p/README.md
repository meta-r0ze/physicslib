# e8p — the E8-Persistence value tool

e8p prints certified enclosures of Lean expressions alongside frozen comparisons.
The proof certifies the arithmetic under the stated assumptions. The basis and
inputs explain where those assumptions enter.

## Reading a row

`e8p --only=sin2_theta12` shows **sin²θ₁₂ = π/10** before the zero-based Lean
vector lookup. The relevant condition is [Lepton 12 — whole-jump conductance](../../SCOPE.md#particles).
`e8p --only=tau_mu_over_e` uses the integrated daughter moments and the published Nir correction. The
input line identifies the supplied loop coefficients. The text view abbreviates
SCOPE references to the premise name and omits empty input lines. Use `--derivation ID` to inspect
the certificate's proof tree.

- **Derived** covers the stated count or identity. **Derived given** points to a
  named reading, model choice or [coefficient entry](../../src/ParticleConstants/CoefficientPremises.lean).
  The [upstream conditions](../../SCOPE.md#named-premises) still apply.
- **Uses supplied calculations** includes integral evaluations, radiative
  corrections and perturbative coefficients. **Supplied input** includes
  unit and benchmark values. **Unit only** identifies conversion inputs.
  The electron mass sets the unit. Dimensionless comparisons involving
  dimensionful external integrals still show the conversion to common units.
- Inputs exclude the comparison column. A row with no numerical inputs can
  still depend on a modelling choice. The nucleon binding choices were
  selected against data. Their reuse and shared references limit what the
  aggregate scores can establish.
- JSON retains the v2 `role` and legacy `inputs` identifiers. Read `basis`,
  `input_details` and `short_formula` for the detailed disclosures. `formula`
  remains the Lean expression. The values view groups pure numbers, normalized
  quantities and counts, then dimensional readouts. The registered Tier Ladder
  comparison retains its original unit reference and source freeze.

`E8PConstantsProof` checks every full formula and traces selected named
ingredients through the definitions of each value. Run `python3 tools/numeric_inputs.py --list` at the project root for the input register.
The build checks literal ratios in definitions against `tools/numeric_ratios.txt`
as well as decimal inputs. Review additions at their source declaration. Record
model inputs and their sources in `tools/numeric_inputs.py`. Local arithmetic,
such as a projector factor, stays in the ratio inventory. This is a lexical
check and cannot detect a ratio assembled from separate named constants. The CLI tests also check
the displayed decimal inputs against their source definitions. The short
mathematical labels and interpretation of the premises are editorial.
When adding a row, extend both exhaustive matches in
[Basis.lean](E8PConstants/Basis.lean), the input list and the dependency
checks for any new external calculation.

Binary: **`e8p`** (E8-Persistence). Directory: `e8p`.

## Usage

```
e8p            (no options) every report in one output: values, audit, summary, growth, nuclear,
               shells, masses, periodic table; check this in to keep everything
e8p --values   the value list alone
e8p [--module=NAME] [--only=ID,...] [--json] [--latex] [--audit] [--digits N] [--periodic-table [N]] [--nuclear] [--shells] [--growth] [--summary] [--masses[=Z,N]]

  --module=NAME     only values owned by a top-level module (e.g. ParticleConstants)
  --only=IDS    comma-separated ids (cheap debugging), e.g. --only=wolf_rho,omega_ratio
  --json      machine-readable report (schema pm.e8p.v2)
  --latex     %<*tag>...%</tag> blocks for the manuscript
  --audit     compare each value with its experimental reference (σ), per-module χ² and total
  --digits N  0..50 (default 18); more digits do not narrow the intervals
  --periodic-table [N]  configuration, Hund 2S+1, E8 nuclear mass vs measured (default 20 rows)
  --tier-ladder   Tier Ladder rows from ParticleConstants.Values against PDG
  --nuclear       typed nuclear-graph diagnostic (H-3/He-3/He-4)
  --summary       one Markdown page (scoreboard, comparisons by agreeing digits, tensions); `e8p --summary > PREDICTIONS.md`
  --growth        the growth law as one curve with no free number (PMCosmology.LoadCurve), beside the measured rate times age and slowing
  --shells        E8 Nilsson single-particle ladder (PMAtoms.nilssonE8CostQ), gaps, closures vs magic numbers
  --masses        E8 nuclear ledger masses vs measured: residual, z in ledger-scatter units, summary
  --masses=Z,N    one nucleus, with what each number is (--certified[=Z,N] is an alias)
  --derivation NAME [--depth N] [--flat]
                  how NAME is proved: the tree of repository constants it uses, down to the substrate
```

Examples:
```
e8p                          # everything: values, audit, summary, growth, nuclear, shells, masses, periodic table
e8p --values                 # grouped, friendly detail: formula, value, theorem, exp, diff, σ
e8p --module=E8Substrate     # substrate invariants and pillar terms
e8p --module=ParticleTransitions  # elementary-particle widths and lifetimes
e8p --audit                  # per-value σ with ✓ / ~ / ! status, grouped by owning module
e8p --audit --only=wolf_rho  # debug a single value cheaply
e8p --latex                  # tags for \CatchFileBetweenTags
e8p --periodic-table 20      # configuration, Hund 2S+1, E8 nuclear mass (certifiedMass) vs measured
e8p --nuclear                # typed pp/pn/nn counts and tetrahedron closure
e8p --masses                 # all nuclei: residuals, z in scatter units, |z| ≤ 1/2/3 counts
e8p --masses=6,6             # C-12: E8 ledger mass, measured, E8 − measured, z
e8p --json | jq .constants
e8p --derivation muon_ratio            # proof tree of a reported value, by key id
e8p --derivation muon_value --depth 3  # by unique name suffix, three levels
e8p --derivation=E8Action.OtherWallStationary.economy_selects --flat   # grouped by library
```

`--derivation` reads the kernel terms of the compiled libraries, so it needs the `src` libraries
built; it runs `tools/e8p/Derivation.lean` with `lake env lean --run`. Key ids and full names
first load their most specific compiled module, with a full-library fallback; unique suffixes
search all libraries. Lean still loads the module's transitive imports. Axiom collection uses
Lean's cached imported-module data. `--depth` limits the displayed tree; the footer still covers
the full dependency closure. Without e8p it is
`lake env lean --run tools/e8p/Derivation.lean NAME`. The tree
lists only repository constants; each is expanded once and a repeat is marked `↑`. A `(leaf)` uses no
other repository constant: a substrate definition, a supplied number or a self-contained lemma, so
the leaves of a value are where its chain stops. The footer gives the axioms the kernel needs
(`propext`, `Classical.choice`, `Quot.sound`; anything else is flagged) and the libraries crossed.
Hypotheses of a conditional theorem appear in its printed statement.


`--audit` ends with χ² and reduced χ² for each selected owning module and for all
selected rows. It sums **unrounded** midpoint pulls squared over scored references with
positive uncertainties; `--module` and `--only` apply before aggregation. The nominal
degrees of freedom are `N` scored references, with no fitted parameters subtracted, so
reduced χ² is χ²/N (`n/a` at N = 0). Context-only references contribute nothing.
Correlated quantities, repeated readouts and alternative measurements are counted
separately: this is a diagonal diagnostic, not an independent global goodness-of-fit test.
The JSON comparison field `scored` records the same inclusion rule.


## Decay comparisons

Decay rows identify their observable, channel, correction order and normalization.
Text/audit output and the summary show those conventions; JSON adds a nullable `decay`
object (`observable`, `channel`, `correction_order`, `normalization`) and each comparison
has an `uncertainty_note`. LaTeX includes optional `Observable`, `CorrectionOrder` and
`ComparisonNote` tags. These are additive fields in `pm.e8p.v2`; certified model bounds
and their source formulas are unchanged.

An inverse partial width is compared with `tau_total / branching_fraction`, not with
`tau_total`. The frozen PDG 2024 references use:

| Row | Matching reference |
|---|---|
| charged-pion muonic inverse width | `26.033 ns / 0.9998770` |
| charged-kaon muonic inverse width (`kaon_muonic_partial_lifetime_s`) | `12.380 ns / 0.6356` |
| neutral-pion two-photon inverse width | `8.43e-17 s / 0.98823` |
| kaon/pion muonic width ratio | pion inverse partial lifetime / kaon inverse partial lifetime |

Reference errors use first-order quadrature from the frozen lifetime and branching
errors, rounded up, assuming independent inputs where covariance is unavailable.
Sources: [charged-meson review](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-pseudoscalar-meson-decay-cons.pdf)
and [neutral-pion listing](https://pdg.lbl.gov/2024/listings/rpp2024-list-pi-zero.pdf).
The muon lifetime is reported from the canonical Tier Ladder row in
`ParticleTransitions.MuonDecay`. Tau leptonic ratios are reported by
`TauLeptonic`; a total tau lifetime still needs the hadronic channels.

Small references, errors and residuals use scientific notation rather than printing
as zero. Arithmetic enclosures certify the stated approximation, not theoretical
uncertainty from omitted radiation or channels. The normalized kaon row reads
`HadronTransitions.ChargedCurrentRate.kaonMuLifetimeSeconds`. Its partial reference
shares the same kaon inputs as the scored kaon/pion width ratio, so it is
shown for context. The raw finite-kaon row is a tree-level intermediate.

## Layout

`E8PConstants/` mirrors `src/`: a file that compares or displays the values of `src/PMX/…` lives
in `E8PConstants/PMX/`. Only the reporter core sits at the top: `Catalog` (keys, bounds, theorem
names), `Experimental` (measured references), `Format` (text/JSON/LaTeX).

| folder | files | pairs with |
|---|---|---|
| `E8Substrate/` | `ExperimentalComparison` (α⁻¹ against CODATA/Parker/Morel/Fan) | `src/E8Substrate` |
| `E8Constants/` | `WeakMassPulls`, `ReadoutPulls`, `ScalarAccounting`, `HyperScope` | `src/E8Constants` |
| `ParticleAction/` | `LeptonMassPulls`, `TierLadderPredictions` | `src/ParticleAction` |
| `ParticleTransfer/` | `FlavorPulls`, `ExperimentalPulls` (values only from `ParticleTransfer.Values`); `CandidateTests` (candidate formulas against data, not reported values) | `src/ParticleTransfer` |
| `HadronSubstrate/` | `CompositeMassPulls` | `src/HadronSubstrate` |
| `PMAtoms/` | `Certified` (`--masses`), `Periodic` (`--periodic-table`), `Shells` (`--shells`), `Nuclear` (`--nuclear`) | `src/PMAtoms`, `src/PMAtoms/Values.lean` |
| `PMCosmology/` | `Growth` (`--growth`) | `src/PMCosmology/Sky` |

Namespaces are unchanged (`E8PConstants.CompositeMassPulls`, …), so theorem names cited in the
catalogue do not depend on the folder.
## Architecture

- `E8PConstants/Catalog.lean` — computable `Key` catalogue: exact rational `bounds`,
  unit, inputs, role, owning module, theorem name, LaTeX formula. No `Real`
  evaluation.
- `E8PConstants/Experimental.lean` — frozen references (value, uncertainty, citation)
  as exact `Rat`, mirroring `PM-1-Arch/calculations/experimental_values.py`.
- `E8PConstants/Format.lean` — outward rounding, JSON, text, audit, LaTeX tags.
- `E8PConstantsProof.lean` — **certificates**: every catalogue bound is proved against
  the named Lean definition (`catalog_sound`, `rounded_catalog_sound`). This is what
  makes the tool trustworthy; the runtime never evaluates a `Real`.
- `ConstantsMain.lean` — the CLI.
- `Derivation.lean` — the `--derivation` proof-tree walker (interpreted, loads the library environment).

## Scripts

```
./check.sh    # lake build + kernel formatter fixtures + tests/constants_report.py
```

`tests/constants_report.py` independently re-checks the JSON/rounding/CLI, module
filtering, audit, and LaTeX blocks; it does not duplicate any formula.

## Coverage and next work

See **[TODO.md](TODO.md)**. Current coverage: 130 values, matched against `PM-1-Arch/calculations/constants.txt`.
Reports group values by the top-level module in the cited theorem: `E8Substrate`,
`E8Constants`, `ParticleConstants`, `ParticleTransitions`, `ParticleTransfer`,
`HadronSubstrate`, `HadronTransitions`, `PMAtoms` and `PMCosmology` as applicable.
This follows refactors automatically. `--module=NAME` filters the same ownership;
`--paper` has been retired. JSON schema `pm.e8p.v2` uses a `module` field at report
and row level; the old `paper` and display `section` fields are removed.

Caveat: the composite-mass `*_mev` rows and `proton_radius` are enclosures of pull
theorems (the interval already contains the reference), so their audit `σ` is not
an independent prediction. The ratio rows (`proton_ratio`, `neutron_ratio`,
`muon_ratio`, `tau_ratio`) are direct ledger bounds. The muon and tau rows read the canonical conditional Tier Ladder in
`ParticleConstants.RowTemplate`; the separate light-spectrum route retains open carrier inputs. The review
lists the values whose Lean theorems already exist (easy catalogue additions), values
still needing interval proofs, and the Python scripts each addition lets us retire.

## Adding a value

1. Add a `Key` in `Catalog.lean` with `bounds`, `theoremName`, `unit`, `formula`.
2. Add the reference in `Experimental.lean` (or leave `none`).
3. Add one case in `E8PConstantsProof.lean` (`value` + `catalog_sound`), using the
   existing bounds theorem.
4. Run `./check.sh`.

This is intentionally additive: a new Lean result becomes a reported, audited value by
adding its bound wherever it is proved.

## EP classes

Run `e8p --ep-classes` for the EP classes. It reads only `ParticleAction.Values`.
It shows exact counts, not fitted values: 3 generations (the nonzero glue cosets), 5 visible
classes (the total singlet is invisible), and 15 visible channels per generation. The
record-level six pillars are FC `RowRecord`; masses are the FC rows.
The generation count has a catalogue row, `light_generations`, compared with `N_ν` from the Z
invisible width.

## Light-quark ratios

`ms_over_md`, `ms_over_mud` and `mu_over_md` read FC's row ratios
(`ParticleConstants.Values.sOverD`, `sOverMud`, `uOverD`; u and d are template
rows, `LightPair`). `ms_over_mud` and `mu_over_md` compare with FLAG 2024
(Nf = 2+1+1: 27.227(81), 0.465(24)); `ms_over_md` keeps the PDG input envelope as
unscored context. The former texture-zero route (`TextureZeroReadout`, up rotation
set to zero, 19.196) is retired.

The comparison is the ratio of the existing PDG 2024 frozen inputs,
93.5/4.70 = 19.893617..., in MSbar at 2 GeV. The input masses are
scheme-dependent; their common pure-QCD running cancels in this ratio.
Source: [PDG 2024 quark summary](https://pdgweb.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf).
The displayed 0.48 spread conservatively envelopes propagation of the two
individual quoted 90% intervals. It is neither a Gaussian standard deviation
nor a joint confidence interval; this comparison is excluded from sigma scores.
No inverse fit or experimental datum enters the model enclosure.


## Tier Ladder

`e8p --tier-ladder` prints the charged-lepton rows from `ParticleConstants.Values`
(`RowTemplate` rows and their certified enclosures) against PDG pole masses. It renders only;
no value is computed here. Quark rows are added when they are derived.

