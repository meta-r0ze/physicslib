import PMAction.Execution.ModeRecord
import PersistenceMechanics.StationaryNecessity
import PMSubstrate.ClockScale

/-!
# The vacuum cell: a stationary record at the physical tick

The vacuum's reference background is a zero mode: the one-tick update fixes it
(`ModeRecord.stationary_fixed`), so it has no drift and nothing to keep coherent. It is a stationary
record (`PersistenceMechanics.StationaryNecessity`): it owes Capacity (its demand per tick within its
intake) and Toll (a positive tick floor), and with both it persists.

`model lines w`: `lines` lines, each with intake `pi` per tick (the principal branch,
`ModeRecord.principal_range`), demand `w` per tick (phase per tick; one event per refresh is a phase
of `1/Delta` per tick, `OccupancyCost.massEvents`), tick floor the physical tick
(`PMSubstrate.ClockScale.recordTick`, derived). The reserve starts empty.

* `persists_iff`: the cell persists exactly when `w <= lines * pi` (Toll is the physical tick).
* `reference_persists`: the reference background alone (one line, demand `0`) persists.
* `service_persists`: a cell that serves `w` phase per tick on `n` lines persists when
  `w <= n pi`. PMConstants `BalancedAvailability.vacuum_cell_serves` instantiates it with the
  sixteen-channel payload workload (`16 * overhead` per tick, about `15.9`, on `nu = 16` lines).

Not used: the six-term `PMSubstrate.Impedance` sum (an old reading of the vacuum's cost; its
pillar terms do not fit a stationary record).
-/

noncomputable section
namespace PMAction.Execution.VacuumCell
open PersistenceMechanics

/-- The vacuum cell: `lines` lines of intake `pi` per tick, demand `w` per tick, the physical tick. -/
def model (lines : ℕ) (w : ℝ) : StationaryNecessity.Model where
  reserve := fun t => (t : ℝ) * ((lines : ℝ) * Real.pi - w)
  intake := (lines : ℝ) * Real.pi
  demand := w
  reserve_step := by
    intro t
    push_cast
    ring
  tollFloor := PMSubstrate.ClockScale.recordTick.electronUnits
  toll_nonneg := PMSubstrate.ClockScale.recordTick.positive.le

/-- **The vacuum cell persists exactly when its demand fits its lines.** -/
theorem persists_iff (lines : ℕ) (w : ℝ) :
    PersistenceMechanics.StationaryNecessity.Persists (model lines w) ↔ w ≤ (lines : ℝ) * Real.pi :=
  StationaryNecessity.persists_iff _ (by show (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * _; simp)
    PMSubstrate.ClockScale.recordTick.positive

/-- **The reference background persists**: one line, no demand (a zero mode). -/
theorem reference_persists : PersistenceMechanics.StationaryNecessity.Persists (model 1 0) :=
  (persists_iff 1 0).mpr (by positivity)

/-- A cell that serves `w` per tick on `n` lines persists when `w <= n pi`. -/
theorem service_persists (n : ℕ) (w : ℝ) (h : w ≤ (n : ℝ) * Real.pi) : PersistenceMechanics.StationaryNecessity.Persists (model n w) :=
  (persists_iff n w).mpr h

/-- A persisting cell has Capacity and Toll (`StationaryNecessity.two_necessary`). -/
theorem two_pillars (n : ℕ) (w : ℝ) (hp : PersistenceMechanics.StationaryNecessity.Persists (model n w)) :
    StationaryNecessity.Capacity (model n w) ∧ StationaryNecessity.Toll (model n w) :=
  StationaryNecessity.two_necessary _ hp

end PMAction.Execution.VacuumCell
