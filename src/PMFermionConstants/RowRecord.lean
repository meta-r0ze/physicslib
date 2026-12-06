import PMFermionConstants.RowTemplate
import PMAction.Execution.MovingRecord
import PMSubstrate.ClockScale
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rows to records: line counts, and the electron's record

At the physical tick (`PMSubstrate.ClockScale.recordTick`, `1/Delta` electron time units) one mode
record holds at most `pi Delta` (about 135) electron masses (`PMAction.Execution.ModeRecord.single_line_iff`).
A row of mass `m` (electron units) therefore needs at least `lines m = ceil(m/(pi Delta))` lines
(KA `LineCount.electron_unit_line_count`):

| Row | Mass (electron units) | Lines |
| --- | --- | --- |
| e | 1 | 1 (`electron_lines`) |
| mu | 206.77 | 2 (`muon_lines`) |
| tau | 3477.37 | 26 (`tau_lines`) |

`electron_record_six_pillars`: the electron is one line. Its light record
(`PMAction.Execution.MovingRecord.lightRecord`) with light mass its row, at the physical tick, has all
six pillars while its energy stays within the line (`epsilon^2 + 1 <= (pi Delta)^2`). The muon and the
tau are not one mode record: each is a composite of its lines (`PMAction.Execution.CompositeExecution`),
open in PMAction TODO.
-/

noncomputable section
namespace PMFermionConstants.RowRecord
open PMFermionConstants.RowTemplate PMAction.Execution PMAction.Execution.MovingRecord
open PMSubstrate

/-- Lines a row of mass `m` needs at the physical tick. -/
def lines (m : ℝ) : ℕ := ⌈m / (Real.pi * (E8Values.Delta : ℝ))⌉₊

private theorem line_pos : (0 : ℝ) < Real.pi * (E8Values.Delta : ℝ) := by
  rw [E8Values.Delta_eq]; positivity

private theorem delta_real : (E8Values.Delta : ℝ) = 43 := by
  rw [E8Values.Delta_eq]; norm_num

theorem electron_row : leptonRowValue .e = 1 := row_e

theorem electron_row_ne : leptonRowValue .e ≠ 0 := by
  rw [electron_row]; norm_num

theorem electron_lines : lines (leptonRowValue .e) = 1 := by
  have hp1 := Real.pi_gt_d2
  unfold lines
  rw [electron_row]
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ line_pos, delta_real]
    push_cast
    linarith
  · show 0 < _
    exact Nat.ceil_pos.mpr (div_pos one_pos line_pos)

theorem muon_lines : lines (leptonRowValue .mu) = 2 := by
  have hb := row_bounds .mu
  norm_num [rowBounds] at hb
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  unfold lines
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.2]
  · show 1 < _
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.1]

theorem tau_lines : lines (leptonRowValue .tau) = 26 := by
  have hb := row_bounds .tau
  norm_num [rowBounds] at hb
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  unfold lines
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.2]
  · show 25 < _
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.1]

/-- **The electron's record has all six pillars.** Light mass its row (one electron mass), at the
physical tick, with energy within one line. -/
theorem electron_record_six_pillars (ε : ℝ) (hε : ε ≠ 0)
    (hfit : ε ^ 2 + 1 ≤ (Real.pi * (E8Values.Delta : ℝ)) ^ 2) :
    let r := (lightRecord ε (leptonRowValue .e) hε electron_row_ne
      ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    PersistenceMechanics.PillarNecessity.Capacity r ∧ PersistenceMechanics.PillarNecessity.Margin r ∧
      PersistenceMechanics.PillarNecessity.Map r ∧ PersistenceMechanics.PillarNecessity.Protocol r ∧
        PersistenceMechanics.PillarNecessity.Toll r ∧ PersistenceMechanics.PillarNecessity.Governor r := by
  have hle : lightEnergy ε (leptonRowValue .e) ≤ Real.pi * (E8Values.Delta : ℝ) := by
    unfold lightEnergy
    rw [electron_row]
    calc Real.sqrt (ε ^ 2 + 1 ^ 2) ≤ Real.sqrt ((Real.pi * (E8Values.Delta : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.pi * (E8Values.Delta : ℝ) := Real.sqrt_sq line_pos.le
  exact lightRecord_six_pillars ε _ hε electron_row_ne _ _ (ModeRecord.single_line_iff.mpr hle)

end PMFermionConstants.RowRecord
