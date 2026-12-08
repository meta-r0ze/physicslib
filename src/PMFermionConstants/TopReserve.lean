import PMFermionConstants.ColourRecord
import PMFermionConstants.TopReading

/-!
# The t row's reserve: the cells of the colour read that never completes (candidate)

The t row is at the budget level, `m_t = y v/√2`, with `y² = T` the transmitted share of the
interface (`MassInterface.coupling_bounds`; Rule 3). Both settings of the B reservation are
excluded by the data (FC TODO, e8p `TopReserve`), so the reserve has another source. This module
writes the cell reading in E8 terms.

* The record's grid is `D × Δ` cells, direction by tick (`PMConstants.General.ReferenceCapacity.Grid`,
  `ColourRecord.grid_card`: 172).
* A colour read takes one root update, one tick (`TopReading.colourReadTime = 1/Δ`); at that tick it
  uses one cell per direction (`readCells`, `readCells_card`).
* The time direction carries no event (the event law, `PMConstants.VevEvent.time_never_fires`;
  the same law gives the dressing's and the reactor's three spatial outlets), so the read's events
  are its `D − 1` spatial cells (`spatialReadCells_card`).
* Colour never reads the t (`TopReading.top_unread`), so those cells are never transmitted:
  reserve `(D − 1)/(D Δ) = 3/172`, transmitted share `169/172` (`reserve_eq`, `transmitted_eq`).

Premise (the reading to derive or refute): the cells of a read that never completes are reflected at
the interface, not held. Status: candidate; the competing decay reading (`2Γ/m`) is in the FC TODO.
e8p `TopReserve.three_cells_fit` compares `y² = 169/172` with the measured mass.
-/

namespace PMFermionConstants.TopReserve
open PMSubstrate.E8Values

abbrev Grid := PMConstants.General.ReferenceCapacity.Grid

/-- The cells one colour read uses: every direction at its one tick. -/
def readCells (t : Fin Delta) : Finset Grid := Finset.univ.filter fun c => c.2 = t

/-- The read's event cells: its spatial directions (direction `0` is time). -/
def spatialReadCells (t : Fin Delta) : Finset Grid :=
  Finset.univ.filter fun c => c.2 = t ∧ c.1 ≠ 0

theorem readCells_card (t : Fin Delta) : (readCells t).card = 4 := by
  revert t
  decide +kernel

theorem spatialReadCells_card (t : Fin Delta) : (spatialReadCells t).card = 3 := by
  revert t
  decide +kernel

/-- **The reserve is three of the grid's cells.** -/
theorem reserve_eq (t : Fin Delta) :
    ((spatialReadCells t).card : ℝ) / (Fintype.card Grid : ℝ) = 3 / 172 := by
  rw [spatialReadCells_card]
  simp [Grid, PMConstants.General.ReferenceCapacity.Grid, Delta_eq]
  norm_num

/-- **The transmitted share is `169/172`.** -/
theorem transmitted_eq (t : Fin Delta) :
    1 - ((spatialReadCells t).card : ℝ) / (Fintype.card Grid : ℝ) = 169 / 172 := by
  rw [reserve_eq]; norm_num

end PMFermionConstants.TopReserve
