import E8Substrate.E8Values
import E8Substrate.Impedance
import E8Substrate.ClockScale
import E8Action.Execution.DefectPrice
import Mathlib.Tactic

/-!
# Per-line and per-part units

The constants defined before any composite: one line, one cell's upkeep, the proposed strange
step and the singlet reference share. Their formulas use substrate terms; interpreting them as
composite occupation requires a separate execution and allocation.
-/

noncomputable section
namespace PMHadronConstants.Units
open E8Substrate.E8Values

/-- One line: `πΔ` electron masses, the phase budget of one record per refresh
(`E8Action.Execution.ModeRecord.single_line_iff`). -/
def line : ℝ := Real.pi * (Delta : ℝ)

/-- One cell's upkeep beyond its full line: `α⁻¹ - pi Delta`. -/
def upkeep : ℝ := E8Substrate.geometricIndex - E8Substrate.capacityTerm E8Substrate.baseline

/-- **A cell budget is a full line plus its upkeep.** -/
theorem cellBudget_split :
    E8Substrate.geometricIndex = Real.pi * (Delta : ℝ) + upkeep := by
  unfold upkeep E8Substrate.capacityTerm
  have h : ((Delta : ℕ) : ℝ) = (Delta : ℝ) := rfl
  rw [h]
  ring

theorem upkeep_bounds : 1.947 < upkeep ∧ upkeep < 1.948 := by
  have h : ((Delta : ℕ) : ℝ) = 43 := by norm_num [E8Substrate.baseline]
  unfold upkeep E8Substrate.capacityTerm
  rw [E8Substrate.geometricIndex_exact, h]
  constructor <;> linarith [Real.pi_pos]

/-- **Algebraic cell-budget decomposition and maximal line phase.** This does not construct a
persisting cell or a composite. A ledger cell's budget `α⁻¹` is the supplied six-term sum
(`E8Substrate.impedance`): its Capacity `capacityTerm baseline = pi Delta` is one line's largest
booking per cycle (E8Action `DefectPrice.line_capacity`, which also equals the Barbier maximum,
`DefectPrice.capacity_two_ways`), and its upkeep is the defect's other five terms (Map `chi`,
Protocol, Governor, Toll, Margin). -/
theorem cell_is_minimal_defect :
    E8Substrate.geometricIndex = E8Substrate.capacityTerm E8Substrate.baseline + upkeep ∧
    upkeep = E8Substrate.mapTerm E8Substrate.baseline + E8Substrate.protocolTerm E8Substrate.baseline +
      E8Substrate.governorTerm E8Substrate.baseline + E8Substrate.tollTerm E8Substrate.baseline +
      E8Substrate.marginTerm E8Substrate.baseline ∧
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * E8Substrate.ClockScale.recordTick.electronUnits ≤ Real.pi ∧
        m = E8Action.Execution.DefectPrice.lineEvents E}
      (E8Substrate.capacityTerm E8Substrate.baseline) := by
  refine ⟨by unfold upkeep; ring, ?_, E8Action.Execution.DefectPrice.line_capacity⟩
  unfold upkeep E8Substrate.geometricIndex E8Substrate.impedance
  ring

/-- Proposed strange-part step over the light part, `σ/2` cells (`(σ/2)α⁻¹`). Shared with
`SpinFlip` (`SpinFlip.kaon_eq`). Its coefficient and physical allocation are not derived here; its value is not an FC row. -/
def strangeStep : ℝ := (sigma : ℝ) / 2 * E8Substrate.geometricIndex

/-- `−1/D`: the singlet's reference share, one colour reference cell over `D` rows
(`SingletReference.singlet_reference_share`). -/
def inverseD : ℝ := -(1 / (D : ℝ))

end PMHadronConstants.Units
