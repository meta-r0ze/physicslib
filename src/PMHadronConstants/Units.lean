import PMSubstrate.E8Values
import PMSubstrate.Impedance
import PMSubstrate.ClockScale
import PMAction.Execution.DefectPrice
import Mathlib.Tactic

/-!
# Per-line and per-part units

The constants defined before any composite: one line, one cell's upkeep, the strange step and the
singlet reference share. They depend only on the substrate and the Pillar terms.
-/

noncomputable section
namespace PMHadronConstants.Units
open PMSubstrate.E8Values

/-- One line: `πΔ` electron masses, the phase budget of one record per refresh
(`PMAction.Execution.ModeRecord.single_line_iff`). -/
def line : ℝ := Real.pi * (Delta : ℝ)

/-- One cell's upkeep beyond its full line: `α⁻¹ - pi Delta`. -/
def upkeep : ℝ := PMSubstrate.geometricIndex - PMSubstrate.capacityTerm PMSubstrate.baseline

/-- **A cell budget is a full line plus its upkeep.** -/
theorem cellBudget_split :
    PMSubstrate.geometricIndex = Real.pi * (Delta : ℝ) + upkeep := by
  unfold upkeep PMSubstrate.capacityTerm
  have h : ((Delta : ℕ) : ℝ) = (Delta : ℝ) := rfl
  rw [h]
  ring

theorem upkeep_bounds : 1.947 < upkeep ∧ upkeep < 1.948 := by
  have h : ((Delta : ℕ) : ℝ) = 43 := by norm_num [PMSubstrate.baseline]
  unfold upkeep PMSubstrate.capacityTerm
  rw [PMSubstrate.geometricIndex_exact, h]
  constructor <;> linarith [Real.pi_pos]

/-- **One cell is one minimal defect.** A ledger cell's budget `α⁻¹` is the defect's six terms
(`PMSubstrate.impedance`): its Capacity `capacityTerm baseline = pi Delta` is one line's largest
booking per cycle (PMAction `DefectPrice.line_capacity`, which also equals the Barbier maximum,
`DefectPrice.capacity_two_ways`), and its upkeep is the defect's other five terms (Map `chi`,
Protocol, Governor, Toll, Margin). -/
theorem cell_is_minimal_defect :
    PMSubstrate.geometricIndex = PMSubstrate.capacityTerm PMSubstrate.baseline + upkeep ∧
    upkeep = PMSubstrate.mapTerm PMSubstrate.baseline + PMSubstrate.protocolTerm PMSubstrate.baseline +
      PMSubstrate.governorTerm PMSubstrate.baseline + PMSubstrate.tollTerm PMSubstrate.baseline +
      PMSubstrate.marginTerm PMSubstrate.baseline ∧
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * PMSubstrate.ClockScale.recordTick.electronUnits ≤ Real.pi ∧
        m = PMAction.Execution.DefectPrice.lineEvents E}
      (PMSubstrate.capacityTerm PMSubstrate.baseline) := by
  refine ⟨by unfold upkeep; ring, ?_, PMAction.Execution.DefectPrice.line_capacity⟩
  unfold upkeep PMSubstrate.geometricIndex PMSubstrate.impedance
  ring

/-- The strange part's step over the light part, `σ/2` cells (`(σ/2)α⁻¹`). Shared with
`SpinFlip` (`SpinFlip.kaon_eq`). It is a mass step, not a spin term. -/
def strangeStep : ℝ := (sigma : ℝ) / 2 * PMSubstrate.geometricIndex

/-- `−1/D`: the singlet's reference share, one colour reference cell over `D` rows
(`SingletReference.singlet_reference_share`). -/
def inverseD : ℝ := -(1 / (D : ℝ))

end PMHadronConstants.Units
