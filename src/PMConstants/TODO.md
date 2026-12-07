# PMConstants — open work

## Nested-rule applications

- Identify application workloads and causal schedules before applying the shared queue/rate bounds (`PersistenceMechanics.Service`, `WorkSelection`).

- Derive the physical reference alphabet, update and resource price for the finite-frame model (`General.ReferenceCapacity.Encodable`, `period_reflection`).
- Derive reserve allocation and reflected-load service rates for the scalar interface (`SurfaceBudget.admissible_if_margin_available`, `PersistentGain.Persistent`).

## Premises to name or derive

- Derive the bridge from the cutoff-unit wall gap (`LinkGapLaw.gapA`) to the particle occupancy cost (`PMSubstrate.OccupancyCost.cost`). The tick is derived in electron units (`PMSubstrate.ClockScale.recordTick`, `1/Delta`), so what is missing is the wall's hop amplitude in electron units, i.e. the tick in hop units `tau_hop`: a record of mass `E` (electron units) has gap `(E/Delta)/tau_hop` in cutoff units. Taking the cutoff unit to be the tick (`tau_hop = 1`) puts the tau at `80.9` cutoff units and law A's `kappa_tau` near `0.5`, against `0.92(8)`; law A at the measured `kappa_tau` needs `m_tau <= 0.24` cutoff units, `tau_hop >= 340` (cheap check, 2026-12-06). So the cutoff is not the tick; derive `tau_hop`. The e8p comparison `FermionLawPulls.tau_pull` assumes `m <= 1/100`.

- **The weak `SU(2)` on the sign pair.** Two thirds of the old subgroup premise are now derived in
  `ReferenceAxis`: colour is the stabilizer of the reference axis (`axis_stabilizer`, already
  there), and `bl` is the only axis charge that commutes with colour, is traceless and reads `−1`
  on that axis (`bl_unique`, new, with `diagonal_commutant`). What is left is the weak factor: the
  sign flip is the only move between the two carriers on an axis
  (`CarrierActions.same_axis_iff`), but that the action on the pair is the continuous `SU(2)` is
  not proved. Named in SCOPE.
- **The link transport form.** `LinkMass` has the substrate picture (the scalar doublet is the
  link between the two D₄ sectors) and the link's unit charge is now derived
  (`link_charge_one`, `thetaY_one`, from `CarrierRepresentation.carrierCharges_yukawa`). The
  transport `θ = (g/2)W·σ + (g′/2)Y B` itself is still put in by hand. The route: the link is
  transported by the packet actions restricted to it, and `link_quadratic` is already the
  second-order form of the event law's price, so this closes once the weak factor above does.
- **Stiffness per unit of conserved charge.** `GeneratorNormalization` selects charge units over
  the packet trace form and names the one step left: a derivation, from the event law, that
  refresh stiffness is counted per unit of conserved charge. That is the `(g/2)`, `(g′/2)`
  normalization, and it belongs next to `PMAction.CommonResponse`/`LinkFromEvents`.
- **The carrier premises.** `CarrierRepresentation` rests on three: both sectors carried to the
  vector class by triality, the sign as the doublet index, and the reserved (lepton) axis. They
  are the inputs to the derived table (`carrierStandard`, checked by `carrierCharges_eq_standard`) and, through
  `ReferenceAxis`, to the colour subgroup and hypercharge generator of the packet action as well.
  Named in SCOPE. The concentration of load on the reserved-axis premise is now this layer's main
  single risk: it carries every charge in the tower and the colour subgroup, and nothing else
  would catch it being wrong.

## Carried over

- **Physical constant selection.** Derive the VEV correction factors, the gravitational-handoff
  interpretation, the integrated polarization remainder and the Lean verification of the
  unit-transfer history. Strong-CP selection still rests on the anomaly relation plus least-cost
  selection among candidate vacua. Blocker: no substrate rule fixes these normalizations, and the
  unit-transfer certificate is external rather than formalized.

- **Absolute W and Z masses (review 2026-12-06, `tools/wz_delta_r_check.py`).** What is computed:
  `ElectroweakE8.weakSquared = 4 pi alpha(0)/clockRatio` with `v` from `G_F` and
  `clockRatio = 1849/8295` (the pole-mass ratio `1 - mW^2/mZ^2`, -1.2 sigma), so
  `mW = sqrt(pi alpha(0)/(sqrt2 G_F sin^2)) = 78.96`, `mZ = 89.57`: the tree-level on-shell relation.
  The pole masses obey the same relation divided by `1 - Delta r`; the needed `Delta r` is `0.0347`
  (W) and `0.0351` (Z), one common factor. So `v`, `alpha(0)` and the ratio are not the error; the
  missing piece is `Delta r`. In Lean: `WZOnShell.on_shell_relation`
  (`mW^2 sin^2 (1 - Delta r) = pi alpha v^2`; `tree_at_zero`: the old values are `Delta r = 0`;
  `ratio_kept`), and the leptonic part from the rows, FC `LeptonScreening.deltaAlphaE8_bounds`
  (`0.0312 .. 0.0315`). By this library's own rule (`ReadScale`: a read is evaluated at the
  mass of the direction that executes it) the W and Z masses are read at `mW`, `mZ`, not at `0`;
  `weakSquared`'s `alpha(0)` contradicts that (`alpha(0)` is the photon's read). Target: the E8
  `Delta r = Delta alpha - (c^2/s^2) Delta rho + remainder`. In hand: leptonic `Delta alpha = 0.0313`
  from FC's lepton rows (gives `mW = 80.23`, `mZ = 91.01` alone). Missing: hadronic `Delta alpha`
  (about `0.028`, needs the hadron spectral function), the top `Delta rho` (about `-0.033` in
  `Delta r`, needs FC's t row), the remainder (about `+0.009`).

## Carrier register

- Derive physical full direction-register occupation and its independent-line/clock realization before using the canonical `CarrierDirectionRegister` count as a particle phase budget.
