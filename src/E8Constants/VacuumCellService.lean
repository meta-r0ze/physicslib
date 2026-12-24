import E8Constants.GaugeLedgers
import E8Constants.BalancedAvailability
import E8Action.Execution.VacuumCell

/-!
# The vacuum cell's gauge service

The vacuum cell is a stationary record (E8Action `Execution.VacuumCell`): it owes only Capacity
(demand per tick within its lines' intake) and Toll (the physical tick). Its demand from the
requirement table: each refresh it services the three gauge ledgers (`GaugeLedgers`: one refresh
per distinct required resource), `43` (SU(2), the clock row), `129 + 5 + 16 eta` (hypercharge:
the spatial rows, the wires, every payload, `RequirementTable.hyper_column`) and `12 eta` (colour:
the coloured payloads, `RequirementTable.colour_column`). Spread over a refresh of `Delta` ticks
that is a phase per tick of

  `gauge_service = (43 + (129 + 5 + 16 eta) + 12 eta) / 43`, about `4.76`.

* `vacuum_cell_gauge_service`: on two lines (intake `2 pi`) the cell serving it persists.
* `gauge_service_needs_two_lines`: on one line it does not (`4.76 > pi`).
* `working_cell_serves`: the sixteen payload lines can carry the gauge service too.
* `gauge_lines_least`: the cell persists on `n` lines exactly when `n ≥ 2`, so Economy gives two.

The payload is different: a line keeps its internal label (KA `RecordLabels.species_conserved`,
`charge_conserved`), so a line serves one channel and the sixteen channels need sixteen lines, each
with demand `overhead < pi` per tick (`BalancedAvailability.vacuum_cell_serves`). The gauge ledgers
carry no channel label, so their lines are fixed by Economy alone.

The ledgers' refreshes are the cell's demand: every resource of the phase is refreshed once per
refresh (`RequirementComplement`: Conservation and Economy), one event per resource refresh in the
ledger units. With this the requirement rows (`RequirementTable`, `RequirementComplement`) give the
cell's demand per tick; the payload service is `BalancedAvailability.vacuum_cell_serves`.
-/

noncomputable section
namespace E8Constants.VacuumCellService
open E8Constants GaugeLedgers

/-- The cell's gauge demand per tick: the three ledgers per refresh, over `Delta`. -/
def gaugeService : ℝ := (ledger reqSU2 + ledger reqY + ledger reqColour) / 43

theorem gaugeService_eq :
    gaugeService = (43 + (129 + 5 + 16 * (171 / 172)) + 513 / 43) / 43 := by
  have hη : E8Constants.overhead = 171 / 172 := by norm_num [E8Constants.overhead]
  unfold gaugeService
  rw [su2_value, hyper_value, colour_value, ColourChannels.colour_ledger, hη]

/-- **The vacuum cell serves the three gauge ledgers on two lines and persists.** -/
theorem vacuum_cell_gauge_service :
    PersistenceMechanics.StationaryNecessity.Persists
      (E8Action.Execution.VacuumCell.model 2 gaugeService) := by
  apply E8Action.Execution.VacuumCell.service_persists
  rw [gaugeService_eq]
  push_cast
  linarith [Real.pi_gt_three]

/-- **One line is not enough** for the gauge service. -/
theorem gauge_service_needs_two_lines :
    ¬ PersistenceMechanics.StationaryNecessity.Persists
      (E8Action.Execution.VacuumCell.model 1 gaugeService) := by
  rw [E8Action.Execution.VacuumCell.persists_iff, gaugeService_eq]
  intro h
  push_cast at h
  linarith [Real.pi_le_four]

/-- **Two lines is the least gauge service** (Economy): the cell serving the gauge ledgers on `n`
lines persists exactly when `n ≥ 2`. -/
theorem gauge_lines_least (n : ℕ) :
    PersistenceMechanics.StationaryNecessity.Persists
      (E8Action.Execution.VacuumCell.model n gaugeService) ↔ 2 ≤ n := by
  rw [E8Action.Execution.VacuumCell.persists_iff, gaugeService_eq]
  constructor
  · intro h
    by_contra hn
    have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    nlinarith [Real.pi_le_four, Real.pi_pos]
  · intro hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_gt_three]

/-- **Sixteen lines carry both jobs.** The balanced payload and the gauge service together take about `20.7` per tick, and
sixteen lines take in `16 π`. So the gauge service needs no lines of its own. -/
theorem working_cell_serves (tgt : Fin 16 → General.ReferenceCapacity.Grid)
    (hb : BalancedAvailability.Balanced tgt) (o : General.ReferenceCapacity.Grid) :
    PersistenceMechanics.StationaryNecessity.Persists (E8Action.Execution.VacuumCell.model 16 (gaugeService +
      (∑ k : Fin E8Substrate.E8Values.Delta,
        BalancedAvailability.executed tgt (General.ReferenceCapacity.gridTick^[k.val] o)) / 43)) := by
  rw [BalancedAvailability.balanced_payload_mean tgt hb o, E8Action.Execution.VacuumCell.persists_iff, gaugeService_eq]
  norm_num [E8Constants.overhead]
  nlinarith [Real.pi_gt_three]

end E8Constants.VacuumCellService
