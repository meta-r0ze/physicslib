# E8Constants — open work

## W and Z masses (`WZOnShell`; review 2026-12-08, `tools/wz_delta_r_check.py`)

The tree on-shell relation is in place (`mW = 78.96`, `mZ = 89.57` at `Delta r = 0`); the pole masses
need `Delta r ≈ 0.035`, one common factor (`on_shell_relation`, `ratio_kept`; at the read scale,
`read_scale_relation`). In place from the E8 rows: the leptonic `Delta alpha = 0.0312 .. 0.0315`
(ParticleConstants `LeptonScreening`) and the top `Delta rho = 507/(5504 pi^2) = 0.00933` (ParticleConstants `TopScreening`, from
the t row's `y² = 169/172`; its share of `Delta r` is `-0.0325`). With the data hadronic `Delta alpha`
(0.0277) these give `mW = 80.03`; the SM remainder (about `+0.009`) brings it to 80.40.

- **Hadronic `Delta alpha`** (about `0.028`): needs the hadron spectral function ([HadronTransitions TODO, Channels and probes](../HadronTransitions/TODO.md#channels-and-probes); the method gives `0.0282` with data pole residues, `tools/hadron_spectral_test.py`; the vector residues are the missing PM input).
- **The remainder** (about `+0.009`): vertex, box, Higgs and subleading top terms.

## Premises to name or derive

- Identify the observed doublet displacement on the physical record stream. Establish an open route with clean incoming records or a priced renewal step. The finite phase ring fails indefinite retained-swap restoration.

- **The wall's hop amplitude in electron units.** For the mixing operator only (bridge (b)); masses
  are those of the ParticleConstants rows with `kappa = 1` (ParticleConstants `RowRecord.row_kappa`).

## Physical constant selection

- **Gravitational-handoff interpretation.**
- **Integrated polarization remainder.**
- **Winding support.** Verify the two Wilson inertia certificates in Lean and derive the history weighting and survival objective. A zero-winding ensemble alone leaves all angles tied.
- **VEV and sampling.** Establish the series slot task, fan and event population. Distinguish summed doublet action from the single-event calibration.

## Nested-rule applications

- **Workloads and schedules.** Identify application workloads and causal schedules before applying
  the shared queue/rate bounds (`PersistenceMechanics.Service`, `WorkSelection`).
- **Finite-frame model.** The physical reference alphabet, update and resource price
  (`General.ReferenceCapacity.Encodable`, `period_reflection`).
- **Scalar interface.** Reserve allocation and reflected-load service rates
  (`SurfaceBudget.admissible_if_margin_available`, `PersistentGain.Persistent`).
- **Carrier register.** Tracked in ParticleSubstrate TODO, "Stream binding".

## Open premises from the E8 audit

Each row is an unforced choice to eliminate (OVERVIEW, "Premise audit"; SCOPE lines at `97c61b17`).

- **Normalization · strong CP and VEV** (SCOPE 65). `UnitTransferWitness` needs the two inertia certificates and the history law of `SubstrateCharge`. `VevClosure` composes factors. `StrongLedgerBounds` tests colour coupling, not CP.

- **Uniform/Economy audit follow-up (2026-12-21).** See `tools/inhabitability_audit.md` §2.
  Added cheap transitivity lemmas `RegulatoryBudget.finRotate_transitive` and
  `AvailabilityAudit.dir_cycle_transitive`. Still open: physical transitivity of the colour rows /
  14 quark channels / three parts used by the SingletReference, ChannelShares, CompositeTemplate
  and MagneticShare applications; `AvailabilityAudit.uniform_of_dir_invariant` needs its direction
  invariance `hd` (and the actual `D₄` relabelings are not transitive). Economy selections
  `ReferenceEconomy`, non-persistent `SectorObligations`/`VevEntry`/`ContentWeight`/`TransitionLedger`
  are cost-only and do not establish hazard composition or comparable exposure.
