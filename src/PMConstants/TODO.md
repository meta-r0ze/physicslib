# PMConstants — open work

## W and Z masses (`WZOnShell`; review 2026-12-06, `tools/wz_delta_r_check.py`)

The tree on-shell relation is in place (`mW = 78.96`, `mZ = 89.57` at `Delta r = 0`); the pole masses
need `Delta r ≈ 0.035`, one common factor (`on_shell_relation`, `ratio_kept`). The leptonic
`Delta alpha = 0.0312 .. 0.0315` is in place (FC `LeptonScreening.deltaAlphaE8_bounds`; alone it
gives `mW = 80.23`, `mZ = 91.01`).

- **Hadronic `Delta alpha`** (about `0.028`): needs the hadron spectral function.
- **Top `Delta rho`** (about `-0.033` in `Delta r`): needs FC's t row.
- **The remainder** (about `+0.009`).
- **Read scale.** By `ReadScale` the W and Z masses are read at `mW`, `mZ`; `weakSquared`'s
  `alpha(0)` is the photon's read. State the relation at the read scale.

## Premises to name or derive

- **The weak `SU(2)` on the sign pair.** Colour is the reference axis's stabilizer
  (`ReferenceAxis.axis_stabilizer`) and `bl` is the unique axis charge (`bl_unique`). Left: that the
  action on the sign pair (`CarrierActions.same_axis_iff`) is the continuous `SU(2)`. Named in SCOPE.
- **The link transport form.** The link's unit charge is derived (`LinkMass.link_charge_one`,
  `thetaY_one`); the transport `θ = (g/2)W·σ + (g′/2)Y B` is put in by hand. Closes with the weak
  factor above (`link_quadratic` is already the event law's second-order price).
- **Stiffness per unit of conserved charge.** Derive from the event law that refresh stiffness is
  counted per unit of conserved charge: the `(g/2)`, `(g′/2)` normalization
  (`GeneratorNormalization`; next to `PMAction.CommonResponse`, `LinkFromEvents`).
- **The carrier premises.** `CarrierRepresentation` rests on three: both sectors carried to the vector
  class by triality, the sign as the doublet index, and the reserved (lepton) axis. Named in SCOPE.
  The reserved-axis premise carries every charge in the tower and the colour subgroup; nothing else
  would catch it being wrong.
- **The wall's hop amplitude in electron units.** For the mixing operator only (bridge (b)); masses
  are FC's rows with `kappa = 1` (FC `RowRecord.row_kappa`).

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
- **Carrier register.** Physical full direction-register occupation and its independent-line/clock
  realization, before the canonical `CarrierDirectionRegister` count is used as a phase budget.
