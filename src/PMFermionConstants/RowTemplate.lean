import PMFermionConstants.BoundaryCertificatesV2
import PMFermionConstants.MassHop

/-!
# One template for every fermion row

A row is the record's held provision less the unit, plus pillar terms switched on by facts about
the record. The switches are lattice facts or catalogue facts; the terms are the registry's
coefficients (`Coefficients`).

| Term | Pillar | On when | Value |
| --- | --- | --- | --- |
| held provision less the unit | Capacity | always (unit kept only at tier 0) | `P - 1` |
| reference credit | Rule-1 credit | owned boundary, tier >= 1 | `-chi` |
| Toll legs | Toll | tier >= 1 | `(sigma + chi) a/(1 - a)` |
| Margin | Margin | tier >= 1 | `margin P` |
| holonomy | Protocol | a closing branch, owned boundary, tier >= 1 | `-pi chi` |
| return coordination | Protocol | carried (no closing branch) | `-D` |
| carried suppression | Governor | carried, owned boundary | `-chi sigma Delta` |

Charged leptons hold `1`, `1 + sigma Delta`, `1 + sigma Delta + chi Delta^2`
(`Localization.isolated_provisions`). Their switches come from `MassHop.long_round_trips`
(`lepton_switches`): the reference generation has no long branch, the clock generation has
closing branches, the third generation carries every branch.

* `row_e`, `row_mu`, `row_tau`: the three lepton rows. `row_mu` is the v2 muon
  (`BoundaryConventionV2.muon`).
* `colourRow`: a colour record (no owned boundary) holds `D Delta^n` over the payload `eta`. Its
  carried slot is an explicit parameter: the provision framework supplies no carried area for a
  record without boundary coordinates (FC TODO, quark rows). With the slot at zero this is the
  current colour cone.

This is the canonical row definition. The v1/v2 records stay permanent records; legacy quark
ledgers (`PMSubstrate.SpeciesFootprints.Quark`) are retired row by row as each quark row is derived.
-/

noncomputable section
namespace PMFermionConstants.RowTemplate
open PMSubstrate PMSubstrate.E8Values CorrectionsII

/-- Facts about a record that switch pillar terms on. -/
structure Switches where
  tier : ℕ
  closing : Bool
  carried : Bool
  ownedBoundary : Bool

/-- The row: held provision `P` less the unit, plus the switched pillar terms. -/
def row (sw : Switches) (P : ℝ) : ℝ :=
  P - (if 1 ≤ sw.tier then 1 else 0)
  - (if sw.ownedBoundary = true ∧ 1 ≤ sw.tier then (chi : ℝ) else 0)
  + (if 1 ≤ sw.tier then toll (sigma + chi) causalCoupling else 0)
  + (if 1 ≤ sw.tier then margin P else 0)
  - (if sw.closing = true ∧ sw.ownedBoundary = true ∧ 1 ≤ sw.tier then Real.pi * chi else 0)
  - (if sw.carried = true then (D : ℝ) else 0)
  - (if sw.carried = true ∧ sw.ownedBoundary = true then (chi : ℝ) * sigma * Delta else 0)

/-- Charged-lepton held provision by tier (`Localization.isolated_provisions`). -/
def leptonProvision (n : ℕ) : ℝ :=
  1 + (if 1 ≤ n then (sigma : ℝ) * Delta else 0) + (if 2 ≤ n then (chi : ℝ) * Delta ^ 2 else 0)

def eSwitches : Switches := ⟨0, true, false, true⟩
def muSwitches : Switches := ⟨1, true, false, true⟩
def tauSwitches : Switches := ⟨2, false, true, true⟩

/-- **The lepton switches are lattice facts.** Placed indices 1, 0, 2 (e, mu, tau): no long
branch; long and closing branches in every packet; every branch long. -/
theorem lepton_switches :
    ((MassHop.packets 1 (MassHop.leptonL 1)).all fun p => MassHop.longBranches 1 p = 0) = true ∧
    ((MassHop.packets 0 (MassHop.leptonL 1)).all fun p =>
      decide (0 < MassHop.longBranches 0 p ∧ MassHop.longBranches 0 p < 4)) = true ∧
    ((MassHop.packets 2 (MassHop.leptonL 1)).all fun p => MassHop.longBranches 2 p = 4) = true := by
  decide +kernel

theorem row_e : row eSwitches (leptonProvision 0) = 1 := by
  simp [row, eSwitches, leptonProvision]

theorem row_mu : row muSwitches (leptonProvision 1) = BoundaryConventionV2.muon := by
  simp only [row, muSwitches, leptonProvision, BoundaryConventionV2.muon, BoundaryCredits.lowerRecord]
  norm_num <;> ring

theorem row_tau : row tauSwitches (leptonProvision 2) =
    (chi : ℝ) * Delta ^ 2 - (sigma : ℝ) * Delta - chi - D + toll (sigma + chi) causalCoupling +
      margin (1 + (sigma : ℝ) * Delta + chi * Delta ^ 2) := by
  simp only [row, tauSwitches, leptonProvision]
  norm_num [chi_eq, sigma_eq, Delta_eq, D_eq] <;> ring

/-- A colour record of tier `n` with its carried slot supplied explicitly. -/
def colourRow (n : ℕ) (carried : ℝ) : ℝ := ((D : ℝ) * Delta ^ n + carried) / overhead

/-- With an empty carried slot the colour row is the bare colour cone. -/
theorem colour_cone (n : ℕ) : colourRow n 0 = (D : ℝ) * Delta ^ n / overhead := by
  simp [colourRow]

end PMFermionConstants.RowTemplate
