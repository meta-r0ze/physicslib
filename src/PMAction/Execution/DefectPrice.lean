import PMAction.Execution.ModeRecord
import PMSubstrate.CapacityBarbier

/-!
# Defect prices read from execution records

PM-1 System 2 prices a minimal defect with six terms, each an expected number of
transitions per cycle (`PersistenceMechanics.EventCount.expected_count_linear`). PMSubstrate
derives each term from E8 (`Impedance`, `CapacityBarbier`, `Descartes`, `TollFilters`,
`PersistenceEvents`, `PersistenceMaximin`). This module asks the other direction: does an
execution record, with the forced record tick `κ = 1/Δ`, book the same price?

| Term | Status here |
|---|---|
| Capacity `πΔ` | Agrees two ways (`capacity_two_ways`). |
| Map `χ`, Margin, Governor | Same objects on both sides (shared definitions). |
| Toll | Open. System 2: probability of a valid transition. Record: one flag per tick (`ModeRecord.recordBooking_toll`). The bridge between them is not proved. |
| Protocol | Open. System 2: one residual address in `167`. Record: the readout protocol. Different notions; no bridge yet. |

## Capacity two ways

* Geometric (System 2): a support of causal width `Δ` has integrated extent at most
  `capacityTerm baseline = πΔ`, attained (`Capacity.capacity_is_max`, Barbier).
* Execution: one record line turns phase `E·κ ≤ π` per record tick
  (`ModeRecord.single_line_iff`). Over one cycle it books `massEvents (E·κ) = E` events
  (`lineEvents_eq`). The largest booking is `πΔ` (`line_capacity`).

Both are the same number for the same reason: phase per tick is bounded by `π`, and a
cycle has `Δ` ticks.
-/

noncomputable section
namespace PMAction.Execution.DefectPrice
open PMSubstrate PMSubstrate.E8Values

/-- Events booked over one cycle by a record line with rest energy `E` at the record tick. -/
def lineEvents (E : ℝ) : ℝ :=
  OccupancyCost.massEvents (E * ClockScale.recordTick.electronUnits)

/-- At the record tick a line books its own rest energy as events. -/
theorem lineEvents_eq (E : ℝ) : lineEvents E = E := by
  have hD : (Delta : ℝ) ≠ 0 := by rw [Delta_eq]; norm_num
  unfold lineEvents
  rw [OccupancyCost.massEvents_eq]
  show (Delta : ℝ) * (E * (1 / (Delta : ℝ))) = E
  field_simp

theorem capacity_baseline : capacityTerm baseline = Real.pi * (Delta : ℝ) := by
  rw [Delta_eq]; rfl

/-- **One line books at most `πΔ` events per cycle**, and attains it. -/
theorem line_capacity :
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * ClockScale.recordTick.electronUnits ≤ Real.pi ∧ m = lineEvents E}
      (capacityTerm baseline) := by
  rw [capacity_baseline]
  constructor
  · refine ⟨Real.pi * (Delta : ℝ), by positivity,
      ModeRecord.single_line_iff.2 le_rfl, (lineEvents_eq _).symm⟩
  · rintro m ⟨E, _, h, rfl⟩
    rw [lineEvents_eq]
    exact ModeRecord.single_line_iff.1 h

/-- **Capacity agrees two ways.** The System-2 Capacity term is both the Barbier maximum of a
width-`Δ` support and the largest one-line booking of an execution record per cycle. -/
theorem capacity_two_ways :
    ((∀ h : ℝ → ℝ, Continuous h → (∀ θ, h θ + h (θ + Real.pi) ≤ baseline.period) →
        ∫ θ in (0)..(2 * Real.pi), h θ ≤ capacityTerm baseline) ∧
      ∃ h : ℝ → ℝ, Continuous h ∧ (∀ θ, h θ + h (θ + Real.pi) ≤ baseline.period) ∧
        ∫ θ in (0)..(2 * Real.pi), h θ = capacityTerm baseline) ∧
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * ClockScale.recordTick.electronUnits ≤ Real.pi ∧ m = lineEvents E}
      (capacityTerm baseline) :=
  ⟨Capacity.capacity_is_max baseline, line_capacity⟩

end PMAction.Execution.DefectPrice
