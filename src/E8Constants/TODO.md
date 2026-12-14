# E8Constants — open work

## W and Z masses (`WZOnShell`; review 2026-12-08, `tools/wz_delta_r_check.py`)

The tree on-shell relation is in place (`mW = 78.96`, `mZ = 89.57` at `Delta r = 0`); the pole masses
need `Delta r ≈ 0.035`, one common factor (`on_shell_relation`, `ratio_kept`; at the read scale,
`read_scale_relation`). In place from the E8 rows: the leptonic `Delta alpha = 0.0312 .. 0.0315`
(ParticleConstants `LeptonScreening`) and the top `Delta rho = 507/(5504 pi^2) = 0.00933` (ParticleConstants `TopScreening`, from
the t row's `y² = 169/172`; its share of `Delta r` is `-0.0325`). With the data hadronic `Delta alpha`
(0.0277) these give `mW = 80.03`; the SM remainder (about `+0.009`) brings it to 80.40.

- **Hadronic `Delta alpha`** (about `0.028`): needs the hadron spectral function (Hadrons TODO §7; the method gives `0.0282` with data pole residues, `tools/hadron_spectral_test.py`; the vector residues are the missing PM input).
- **The remainder** (about `+0.009`): vertex, box, Higgs and subleading top terms.

## Premises to name or derive

- **The carrier premises.** `CarrierRepresentation` rests on three: both sectors carried to the vector
  class by triality, the sign as the doublet index, and the reserved (lepton) axis. Named in SCOPE.
  The reserved-axis premise carries every charge in the tower and the colour subgroup; nothing else
  would catch it being wrong. It also carries the charge-unit stiffness: `ReferenceCharge` derives it
  from one shared electroweak reference untouched by colour, which is the reserved axis.
- **The wall's hop amplitude in electron units.** For the mixing operator only (bridge (b)); masses
  are those of the ParticleConstants rows with `kappa = 1` (ParticleConstants `RowRecord.row_kappa`).

## Physical constant selection

- **VEV correction factors.**
- **Gravitational-handoff interpretation.**
- **Integrated polarization remainder.**
- **Unit-transfer history in Lean.** The certificate is external.
- **Strong-CP.** Rests on the anomaly relation plus least-cost selection among candidate vacua.

## Nested-rule applications

- **Workloads and schedules.** Identify application workloads and causal schedules before applying
  the shared queue/rate bounds (`PersistenceMechanics.Service`, `WorkSelection`).
- **Finite-frame model.** The physical reference alphabet, update and resource price
  (`General.ReferenceCapacity.Encodable`, `period_reflection`).
- **Scalar interface.** Reserve allocation and reflected-load service rates
  (`SurfaceBudget.admissible_if_margin_available`, `PersistentGain.Persistent`).
- **Carrier register.** Tracked in ParticleSubstrate TODO, "Stream binding: what a part holds".
