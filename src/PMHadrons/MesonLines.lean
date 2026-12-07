import PMHadrons.CompositeMasses
import PMHadrons.MesonMasses
import PMFermionConstants.RowRecord
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hadrons as lines: what a cell budget counts

At the physical tick one line holds at most `pi Delta` (about `135.09`) electron masses
(PMAction `ModeRecord.single_line_iff`); a mass `m` needs `lines m = ceil(m/(pi Delta))` lines
(FC `RowRecord.lines`). The hadron masses:

| Composite | Mass (electron units) | Lines | Cells in the ledger |
| --- | --- | --- | --- |
| `π⁰` | 264.1 .. 264.2 | 2 (`pion0_lines`) | `χ = 2` |
| `π⁺` | 273.1 .. 273.2 | 3 (`pionPlus_lines`) | `χ = 2` |
| `K⁺` | 966 .. 967 | 8 (`kaonPlus_lines`) | `σ + χ = 7` |
| `p`, `n` | 1836.15, 1838.68 | 14 (`proton_lines`, `neutron_lines`) | `Δ²` cone: 3 part lines + 11 binding lines (`nucleon_binding_lines`) |

**The cell budget is a full line plus its upkeep** (`cellBudget_split`): `α⁻¹ = pi Delta + u` with
`u = χ − 1/167 − 2/43 + toll + margin` between `1.947` and `1.948` (`upkeep_bounds`). So the meson
ledger `n α⁻¹ + residual` reads as `n` full lines (`n pi Delta`) plus an overhead `n u + residual`
carried by the binding. Where the overhead is positive (`π⁺`, `K⁺`) the lines are full, so it is
paid from cells of the binding's own (as the nucleon's is, `NucleonInterface`), one line more than
the ledger's cells; for `π⁰` the residual `−σχ` makes it negative and two lines are not full.
Leptons differ: their bindings fit their lines' slack (FC `RowRecord.muon_binding_holds`,
`tau_binding_holds`). Reading: one ledger cell is one line; the six-term sum is a full line's cost
per refresh with its upkeep (the old `Impedance` pillar reading, here as a line's cost, PMSubstrate
TODO).
-/

noncomputable section
namespace PMHadrons.MesonLines
open PMFermionConstants.RowRecord

private theorem line_pos : (0 : ℝ) < Real.pi * (PMSubstrate.E8Values.Delta : ℝ) := by
  rw [PMSubstrate.E8Values.Delta_eq]; positivity

private theorem delta_real : (PMSubstrate.E8Values.Delta : ℝ) = 43 := by
  rw [PMSubstrate.E8Values.Delta_eq]; norm_num

/-- `lines m = n` from `n - 1 < m/(pi Delta) <= n`. -/
private theorem lines_eq {m : ℝ} (n : ℕ) (h1 : ((n : ℝ) - 1) * (Real.pi * 43) < m)
    (h2 : m ≤ (n : ℝ) * (Real.pi * 43)) (hn : 1 ≤ n) : lines m = n := by
  unfold lines
  rw [delta_real]
  have hp : (0 : ℝ) < Real.pi * 43 := by positivity
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by rw [div_le_iff₀ hp]; exact h2)
  · have : ((n - 1 : ℕ) : ℝ) < m / (Real.pi * 43) := by
      rw [lt_div_iff₀ hp, Nat.cast_sub hn, Nat.cast_one]; exact h1
    have h := Nat.lt_ceil.mpr this
    omega

theorem pion0_lines : lines CompositeMasses.pion0 = 2 := by
  have h := CompositeMasses.pion0_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 2 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem pionPlus_lines : lines MesonMasses.pionPlus = 3 := by
  have h := MesonMasses.pionPlus_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 3 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem kaonPlus_lines : lines CompositeMasses.kaonPlus = 8 := by
  have h := CompositeMasses.kaonPlus_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 8 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem proton_lines : lines CompositeMasses.proton = 14 := by
  have h := CompositeMasses.proton_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 14 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem neutron_lines : lines CompositeMasses.neutron = 14 := by
  have h := CompositeMasses.neutron_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 14 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

/-- One cell's upkeep beyond its full line: `α⁻¹ - pi Delta`. -/
def upkeep : ℝ := PMSubstrate.geometricIndex - PMSubstrate.capacityTerm PMSubstrate.baseline

/-- **A cell budget is a full line plus its upkeep.** -/
theorem cellBudget_split :
    PMSubstrate.geometricIndex = Real.pi * (PMSubstrate.E8Values.Delta : ℝ) + upkeep := by
  unfold upkeep PMSubstrate.capacityTerm
  have h : ((PMSubstrate.baseline.period : ℕ) : ℝ) = (PMSubstrate.E8Values.Delta : ℝ) := rfl
  rw [h]
  ring

theorem upkeep_bounds : 1.947 < upkeep ∧ upkeep < 1.948 := by
  have h : ((PMSubstrate.baseline.period : ℕ) : ℝ) = 43 := by norm_num [PMSubstrate.baseline]
  unfold upkeep PMSubstrate.capacityTerm
  rw [PMSubstrate.geometricIndex_exact, h]
  constructor <;> linarith [Real.pi_pos]

/-- **The nucleon's line count two ways.** Its interface carries the cone's phase `Delta` per tick;
three part lines leave at most `3 pi` of slack, so the binding needs `ceil((Delta - 3 pi)/pi) = 11`
lines of its own (`NucleonInterface.nucleon_binding_capacity`): `3 + 11 = 14`, the line count of
its mass (`proton_lines`). -/
theorem nucleon_binding_lines :
    ⌈((PMSubstrate.E8Values.Delta : ℝ) - 3 * Real.pi) / Real.pi⌉₊ = 11 ∧
      3 + 11 = lines CompositeMasses.proton := by
  refine ⟨?_, by rw [proton_lines]⟩
  rw [delta_real]
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hp]
    push_cast
    linarith
  · have h : ((10 : ℕ) : ℝ) < (43 - 3 * Real.pi) / Real.pi := by
      rw [lt_div_iff₀ hp]
      push_cast
      linarith
    have := Nat.lt_ceil.mpr h
    omega

end PMHadrons.MesonLines
