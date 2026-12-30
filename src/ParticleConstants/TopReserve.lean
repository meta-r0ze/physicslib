import ParticleConstants.ColourRecord
import ParticleConstants.TopReading
import ParticleConstants.LinkBudget

/-!
# The t row's reserve: the cells of the colour read that never completes (candidate)

The t row is at the budget level, `m_t = y v/√2`, with `y² = T` the transmitted share of the
interface (`MassInterface.coupling_bounds`; Rule 3). The B reservation and a decay-based reserve are
alternative contracts. The following calculation assumes a spatial colour-read allocation.

* The record's grid is `D × Δ` cells, direction by tick (`E8Constants.General.ReferenceCapacity.Grid`,
  `ColourRecord.grid_card`: 172).
* A colour read takes one root update, one tick (`TopReading.colourReadTime = 1/Δ`); at that tick it
  uses one cell per direction (`readCells`, `readCells_card`).
* The time direction carries no event (the event law, `E8Constants.VevEvent.time_never_fires`;
  the same law gives the dressing's and the reactor's three spatial outlets), so the read's events
  are its `D − 1` spatial cells (`spatialReadCells_card`).
* Colour never reads the t (`TopReading.top_unread`), so those cells are never transmitted:
  reserve `(D − 1)/(D Δ) = 3/172`, transmitted share `169/172` (`reserve_eq`, `transmitted_eq`).

**Why the unfired cells reflect (`ledger` below).** The interface load is spread evenly over the
grid (Closure, `PersistenceMechanics.EventCount.prob`). A cell allocated to an event passes its load
on only when the event fires (Toll counts every transition as an event; no event, no advance,
`E8Constants.DepthEvents.no_event_no_advance`); a cell allocated to no event is plain payload. Rule 3
keeps every load (`PersistenceMechanics.ImpedanceMatching.ledger`: reflection is not erasure), so
an allocated cell whose event never fires is reflected (`ledger`). A coloured record allocates its
read tick's spatial cells to the colour read; a read row fires them (`read_row_reflects_none`); the
t never fires them (`unfired_of_unread`), so it reflects exactly three (`top_reflects_three`).

**The t row** (`top`, `top_value`): the link budget `v/√2` (`LinkBudget.linkBudget`) times the
transmitted amplitude `√(169/172) = 13/√172` (`MassInterface.coupling_from_response`: `y² = T`).
About 337728 electron masses, 172.578 GeV.

Premises (cited): Closure's even load, Toll's events, Rule 3's ledger, and the event law for the
time cell. `TopWidth.top_width_bound` supplies the width condition for `TopReading.top_unread` under the decay law. An unread
cell reflects only if it was allocated to the read in the first place. `blind_allocation`: it was, if cells
are allocated from what a record shows at that tick, its colour, and not from whether it will decay.
-/

namespace ParticleConstants.TopReserve
open E8Substrate.E8Values

abbrev Grid := E8Constants.General.ReferenceCapacity.Grid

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
  norm_num [Grid, E8Constants.General.ReferenceCapacity.Grid, Delta_eq]

/-- **The transmitted share is `169/172`.** -/
theorem transmitted_eq (t : Fin Delta) :
    1 - ((spatialReadCells t).card : ℝ) / (Fintype.card Grid : ℝ) = 169 / 172 := by
  rw [reserve_eq]; norm_num

/-! ## The cell ledger -/

/-- The share of the load a set of cells carries (even load over the grid). -/
noncomputable def share (S : Finset Grid) : ℝ := (S.card : ℝ) / (Fintype.card Grid : ℝ)

/-- Reflected: cells allocated to an event that did not fire. -/
noncomputable def reflected (alloc fired : Finset Grid) : ℝ := share (alloc \ fired)

/-- Transmitted: every other cell. -/
noncomputable def transmitted (alloc fired : Finset Grid) : ℝ := share (Finset.univ \ (alloc \ fired))

/-- **The ledger**: reflected plus transmitted is the whole load. -/
theorem ledger (alloc fired : Finset Grid) : reflected alloc fired + transmitted alloc fired = 1 := by
  unfold reflected transmitted share
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have h : (alloc \ fired).card ≤ Fintype.card Grid := Finset.card_le_univ _
  have hne : (Fintype.card Grid : ℝ) ≠ 0 := by
    norm_num [Grid, E8Constants.General.ReferenceCapacity.Grid, Delta_eq]
  rw [Nat.cast_sub h]
  field_simp
  ring

/-- The fired cells of a colour read: all of them when colour reads the record, none otherwise. -/
def firedCells (read : Bool) (t : Fin Delta) : Finset Grid := if read then spatialReadCells t else ∅

/-- **A read row reflects nothing.** -/
theorem read_row_reflects_none (t : Fin Delta) :
    reflected (spatialReadCells t) (firedCells true t) = 0 := by
  simp [reflected, share, firedCells]

/-- An unread record fires none of its read cells. This is the definition of `firedCells`. That colour does not read the t is `TopReading.top_unread`. -/
theorem unfired_of_unread (t : Fin Delta) :
    firedCells false t = ∅ := rfl

/-- **The t reflects three of the 172 cells**, so `y² = 169/172`. -/
theorem top_reflects_three (t : Fin Delta) :
    reflected (spatialReadCells t) (firedCells false t) = 3 / 172 ∧
      transmitted (spatialReadCells t) (firedCells false t) = 169 / 172 := by
  have hr : reflected (spatialReadCells t) (firedCells false t) = 3 / 172 := by
    simp only [reflected, firedCells, Bool.false_eq_true, ↓reduceIte, Finset.sdiff_empty, share]
    exact reserve_eq t
  refine ⟨hr, ?_⟩
  have hl := ledger (spatialReadCells t) (firedCells false t)
  rw [hr] at hl
  linarith

/-! ## Cells are allocated before the outcome is known -/

/-- **A blind allocation reserves the t's read too.** `seen r` is what a record shows when its read is
allocated. If the allocation uses only that, and the t then looks like a coloured row that is read, the
t gets the same three cells and reflects them. -/
theorem blind_allocation {Rec Seen : Type*} (seen : Rec → Seen) (alloc : Rec → Finset Grid)
    (blind : ∀ r r', seen r = seen r' → alloc r = alloc r') {row t : Rec} (alike : seen row = seen t)
    (tick : Fin Delta) (read : alloc row = spatialReadCells tick) :
    reflected (alloc t) (firedCells false tick) = 3 / 172 ∧
      transmitted (alloc t) (firedCells false tick) = 169 / 172 := by
  rw [← blind row t alike, read]
  exact top_reflects_three tick

/-- **No reserve needs foresight.** To give the t no cells (`y = 1`), the allocation must tell it from a row
that is read before either read has finished. -/
theorem no_reserve_needs_foresight {Rec Seen : Type*} (seen : Rec → Seen) (alloc : Rec → Finset Grid)
    (blind : ∀ r r', seen r = seen r' → alloc r = alloc r') {row t : Rec} (tick : Fin Delta)
    (read : alloc row = spatialReadCells tick) (none : alloc t = ∅) : seen row ≠ seen t := by
  intro h
  have := spatialReadCells_card tick
  rw [← read, blind row t h, none] at this
  simp at this

/-! ## The t row -/

/-- **The t row**, in electron masses: the link budget times `13/√172` (`y² = 169/172`). -/
noncomputable def top : ℝ := LinkBudget.linkBudget * 13 / Real.sqrt 172

/-- The transmitted amplitude squares to the transmitted share. -/
theorem top_amplitude_sq : (13 / Real.sqrt 172) ^ 2 = 169 / 172 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem top_value : (337725 : ℝ) < top ∧ top < 337731 := by
  have hb := LinkBudget.link_budget_bounds
  have hq : 0 < Real.sqrt 172 := by positivity
  have hl : (13.114877 : ℝ) < Real.sqrt 172 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hu : Real.sqrt 172 < 13.114878 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold top
  constructor
  · rw [lt_div_iff₀ hq]; nlinarith [hb.1]
  · rw [div_lt_iff₀ hq]; nlinarith [hb.2]

end ParticleConstants.TopReserve
