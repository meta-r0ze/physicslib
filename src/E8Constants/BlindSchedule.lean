import E8Constants.ContentWeight
import E8Constants.SelectedAvailability

/-!
# A schedule cannot skip a cell it has not read

`ContentWeight` leaves two weights for a unit of stored content. The unit is refreshed by comparing its cell
with the reference, and the reference does not compare with itself (`ExclusionLawAudit.relJob_self`). So
the weight is the share of visits that do not land on the reference's own cell.

* `blind_weight`: **if the visits do not depend on where the reference is, the share is `171/172`**, for any
  number of visits in any order. This is `overhead`.
* `full_weight_needs_foresight`: the other contract, weight `1`, needs visits that change with the
  reference's cell. A payload learns that cell only from the comparison it is about to make.
* `tick_meets_once`: on the lattice's own tick a channel meets the reference once in 43 slots if it runs in
  the reference's direction, and never otherwise.
* `skip_cuts_off`: a reversible update that never steps onto a cell leaves that cell out of the update.
* `ledgers_from_blind_schedule`: the footprint `172 + 16η + 5` and the colour ledger `12η` follow, both with
  the same weight. `ContentWeight.extensive_strong` is the value the other contract would give.

**Premises.** The payload's work is this comparison, once per visit. The ledger reads the average over the
reference's cell, since no cell is preferred (Closure).
-/

noncomputable section
namespace E8Constants.BlindSchedule
open Finset E8Constants.General.ReferenceCapacity

variable {ι : Type*} [Fintype ι]

/-- The visits that compare with the reference at `o`: all but those landing on `o` itself. -/
def served (visit : ι → Grid) (o : Grid) : ℕ := (univ.filter fun i => visit i ≠ o).card

/-- The share of visits served, averaged over the reference's cell. -/
def weight (visit : ι → Grid) : ℝ :=
  (∑ o, (served visit o : ℝ)) / (Fintype.card Grid * Fintype.card ι)

theorem grid_card : Fintype.card Grid = 172 := by
  simp [Grid, E8Substrate.E8Values.Delta_eq]

/-- Every visit lands on one cell, so over all places of the reference it is lost once. -/
theorem total_served (visit : ι → Grid) : ∑ o, served visit o = 171 * Fintype.card ι := by
  classical
  simp only [served, card_filter]
  rw [sum_comm]
  have h (i : ι) : ∑ o : Grid, (if visit i ≠ o then 1 else 0) = 171 := by
    rw [← card_filter, filter_ne, card_erase_of_mem (mem_univ _), card_univ, grid_card]
  rw [sum_congr rfl fun i _ => h i, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **A schedule blind to the reference has weight `171/172`**, whatever its order and length. -/
theorem blind_weight [Nonempty ι] (visit : ι → Grid) : weight visit = overhead := by
  have h : (∑ o, (served visit o : ℝ)) = 171 * Fintype.card ι := by
    exact_mod_cast total_served visit
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weight, h, grid_card]
  norm_num [overhead]
  field_simp

/-- **Full weight needs foresight.** If no visit is ever lost, wherever the reference is, then the visits
must differ from one place of the reference to another. -/
theorem full_weight_needs_foresight [Nonempty ι] (visit : Grid → ι → Grid)
    (full : ∀ o, served (visit o) o = Fintype.card ι) : ∃ o o', visit o ≠ visit o' := by
  by_contra h
  push Not at h
  obtain ⟨i⟩ := ‹Nonempty ι›
  let o := visit (0, 0) i
  have hall := (card_eq_iff_eq_univ _).mp (full o)
  have hi : i ∈ univ.filter fun j => visit o j ≠ o := by rw [hall]; exact mem_univ i
  exact (mem_filter.mp hi).2 (congrFun (h o (0, 0)) i)

/-- **The lattice's own tick meets the reference once a cycle**, in the reference's direction only. -/
theorem tick_meets_once (x o : Grid) :
    (univ.filter fun t : Fin E8Substrate.E8Values.Delta => gridTick^[t.val] x = o).card =
      if x.1 = o.1 then 1 else 0 := by
  have h (t : Fin E8Substrate.E8Values.Delta) :
      gridTick^[t.val] x = o ↔ x.1 = o.1 ∧ t = o.2 - x.2 := by
    rw [AvailabilityAudit.tick_iter, AvailabilityAudit.rot_add, Fin.cast_val_eq_self, Prod.ext_iff]
    simp only [eq_sub_iff_add_eq, add_comm]
  simp only [h]
  split_ifs with e
  · simp [e, filter_eq']
  · simp [e]

/-- **A reversible update cannot step around a cell** and still serve it: the skipped cell is fixed. -/
theorem skip_cuts_off (σ : Equiv.Perm Grid) (o : Grid) (skip : ∀ x, x ≠ o → σ x ≠ o) : σ o = o := by
  obtain ⟨x, hx⟩ := σ.surjective o
  by_cases h : x = o
  · rwa [h] at hx
  · exact absurd hx (skip x h)

/-- So the tick, which moves every cell, skips none. -/
theorem tick_skips_none (o : Grid) : ∃ x, x ≠ o ∧ gridTick x = o := by
  by_contra h
  push Not at h
  let σ : Equiv.Perm Grid := (Equiv.refl _).prodCongr (finRotate _)
  exact gridTick_moves o (skip_cuts_off σ o h)

/-- **Both ledgers from one blind schedule.** -/
theorem ledgers_from_blind_schedule [Nonempty ι] (visit : ι → Grid) :
    ContentWeight.footprintW (weight visit) = footprint ∧
      ContentWeight.colourW (weight visit) = ColourChannels.colourLedger := by
  rw [blind_weight]
  exact ContentWeight.ledgers_share_weight

end E8Constants.BlindSchedule
