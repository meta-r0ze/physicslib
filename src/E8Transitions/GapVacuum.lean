import E8Transitions.GapToll
import E8Action.Execution.VacuumCell
import E8Action.Execution.ModeRecord
import E8Constants.VacuumCellService
import E8Constants.BalancedAvailability
import E8Substrate.ClockScale

/-!
# What a gap must receive: a concrete working vacuum cell

`Gap.fill` treats a site as an arbitrary `A`.  The existing vacuum-cell account
(`E8Action.Execution.VacuumCell`, `E8Constants.VacuumCellService`,
`E8Constants.BalancedAvailability`) gives its concrete content:

* a stationary zero-mode background (`ModeRecord.stationary_fixed`,
  `VacuumCell.reference_persists`), with no drift;
* Capacity: `lines` lines of intake `pi` per tick and a nonnegative reserve
  (`VacuumCell.persists_iff`; a line has principal-phase intake `pi`,
  `ModeRecord.single_line_iff`);
* Toll: the physical tick floor `E8Substrate.ClockScale.recordTick`
  (`VacuumCell.two_pillars`, `ClockScale.mass_reading_iff`);
* the three gauge service ledgers (`GaugeLedgers`), combined into
  `VacuumCellService.gaugeService`, needing two lines at least
  (`gauge_lines_least`);
* the balanced sixteen-channel payload workload, needing one line per channel
  and sixteen lines (`BalancedAvailability.vacuum_cell_serves`; the channel
  label conservation is cited from `ParticleSubstrate.RecordLabels`, outside
  this Foundation library);
* one trace bit, produced by the reversible fill together with the reference
  node (`Gap.fill_gap`, `Gap.no_silent_fill`, `GapToll.fill_event_count_one`).

The new result `working_vacuum_cell_serves` combines the gauge and payload
demands on sixteen lines.  The fill update itself is atomic: it supplies the
whole local reference content and trace in one event, reads no neighbour, and
has no probability/weight parameter.  Which parts must be handed over by a
neighbour, whether the sixteen channels already exist at an empty site, and
whether the local handoff carries the `HandoffAdmittance` through weight are
premises recorded in `SCOPE.md`; `GapToll` shows no such weight is assigned by
the fill update.
-/

noncomputable section
namespace E8Transitions.GapVacuum
open E8Constants
open E8Constants.General.ReferenceCapacity
open E8Action.Execution

/-- The balanced payload workload per tick: the sixteen-cycle average of the
executed payload targets. -/
def balancedDemand (tgt : Fin 16 → Grid) (o : Grid) : ℝ :=
  (∑ k : Fin E8Substrate.E8Values.Delta, BalancedAvailability.executed tgt (gridTick^[k.val] o)) /
    (E8Substrate.E8Values.Delta : ℝ)

theorem balancedDemand_eq (tgt : Fin 16 → Grid) (hb : BalancedAvailability.Balanced tgt) (o : Grid) :
    balancedDemand tgt o = 16 * E8Constants.overhead :=
  BalancedAvailability.balanced_payload_mean tgt hb o

/-- The combined working-cell demand per tick: the three gauge ledgers plus the
balanced payload workload. -/
def workingDemand (tgt : Fin 16 → Grid) (o : Grid) : ℝ :=
  VacuumCellService.gaugeService + balancedDemand tgt o

/-- **A working vacuum cell persists on sixteen lines**: the sixteen payload
lines also pay the three gauge ledgers from their combined intake. -/
theorem working_vacuum_cell_serves (tgt : Fin 16 → Grid)
    (hb : BalancedAvailability.Balanced tgt) (o : Grid) :
    PersistenceMechanics.StationaryNecessity.Persists
      (VacuumCell.model 16 (workingDemand tgt o)) := by
  rw [VacuumCell.persists_iff, workingDemand, balancedDemand_eq tgt hb o,
    VacuumCellService.gaugeService_eq]
  norm_num [E8Constants.overhead]
  nlinarith [Real.pi_gt_three]

/-- The gauge service alone needs at least two lines; the balanced payload alone
is served by sixteen.  The combined cell on sixteen lines need not add a
separate gauge budget beyond the same lines. -/
theorem working_vacuum_cell_components :
    PersistenceMechanics.StationaryNecessity.Persists
        (VacuumCell.model 2 VacuumCellService.gaugeService) ∧
      (∀ n : ℕ, PersistenceMechanics.StationaryNecessity.Persists
        (VacuumCell.model n VacuumCellService.gaugeService) ↔ 2 ≤ n) ∧
      ∀ (tgt : Fin 16 → Grid), BalancedAvailability.Balanced tgt → ∀ o : Grid,
        PersistenceMechanics.StationaryNecessity.Persists
          (VacuumCell.model 16 (balancedDemand tgt o)) := by
  refine ⟨VacuumCellService.vacuum_cell_gauge_service,
    VacuumCellService.gauge_lines_least, ?_⟩
  intro tgt hb o
  rw [balancedDemand_eq tgt hb o]
  have h := BalancedAvailability.vacuum_cell_serves tgt hb o
  have hd : (∑ k : Fin E8Substrate.E8Values.Delta,
      BalancedAvailability.executed tgt (gridTick^[k.val] o)) / 43 =
      16 * E8Constants.overhead := by
    simpa [balancedDemand, E8Substrate.E8Values.Delta] using
      balancedDemand_eq tgt hb o
  rwa [hd] at h

/-- The working cell on sixteen lines carries both stationary pillars:
Capacity (demand within intake) and Toll (the physical tick floor). -/
theorem working_vacuum_cell_two_pillars (tgt : Fin 16 → Grid)
    (hb : BalancedAvailability.Balanced tgt) (o : Grid) :
    PersistenceMechanics.StationaryNecessity.Capacity
        (VacuumCell.model 16 (workingDemand tgt o)) ∧
      PersistenceMechanics.StationaryNecessity.Toll
        (VacuumCell.model 16 (workingDemand tgt o)) :=
  VacuumCell.two_pillars 16 (workingDemand tgt o) (working_vacuum_cell_serves tgt hb o)

end E8Transitions.GapVacuum
