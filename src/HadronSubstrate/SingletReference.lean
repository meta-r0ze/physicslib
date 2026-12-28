import ParticleConstants.ColourRecord
import ParticleConstants.LocalizationEconomy
import HadronSubstrate.Units
import PersistenceMechanics.CapacityPartitioning

/-!
# The singlet reference share

A closed composite is a colour singlet, and colour is read only through a reference (KA
`ColourMap`). The reference is in-band: no parent supplies the colour frame, and Economy keeps
exactly one reference cell in the colour record's `D × Δ` grid (FC
`ColourRecord.reference_cell_selected`).

The grid's `D` rows are the colour axes; each carries a copy of A's held cone (FC
`ColourLocalization`, `Localization.colour_row`). The one cell serves all `D` rows and is counted
once (Rule 1, `SectorMap.shared_once`). No row is distinguished, because a colour axis has no
invariant reading (`ColourMap`; `StateIdentity`: an unheld reading leaves every configuration valid).

* `cell_cost`: one reference cell costs one event (`Localization.unitEventCost`).
* `singlet_reference_share`: the singlet's reference, counted once over the `D` rows, leaves each
  row `1/D`; A's ledger is one row and carries `−1/D`, which is `Units.inverseD`.
-/

noncomputable section
namespace HadronSubstrate.SingletReference
open Finset E8Substrate.E8Values
open HadronSubstrate.Units

/-- One reference cell costs one event. -/
theorem cell_cost {α : Type*} [DecidableEq α] (r : α) :
    (ParticleConstants.Localization.unitEventCost (E := α)).value {r} = 1 := by
  simp [ParticleConstants.Localization.unitEventCost]

theorem D_pos : 0 < D := by simp [D_eq]

/-- The step from one direction to the next goes through all four rows (`AvailabilityAudit.dir_cycle_transitive`). -/
theorem rows_through (i j : Fin D) : ∃ k : ℕ, (finRotate D)^[k] i = j := E8Constants.AvailabilityAudit.dir_cycle_transitive i j

/-- **One step from row to row is enough** to share alike. It is the step `AvailabilityAudit.dirTick` of the same grid. -/
theorem rows_equal (f : Fin D → ℝ) (v : ℝ) (hsym : ∀ i, f (finRotate D i) = f i) (htot : ∑ i, f i = v) (i : Fin D) : f i = v / (D : ℝ) := by
  have : Nonempty (Fin D) := ⟨i⟩
  have := PersistenceMechanics.CapacityPartitioning.move_share (finRotate D) rows_through f v hsym htot i
  rwa [Fintype.card_fin] at this

/-- **The singlet reference share.** The colour record's one reference cell `r`, shared by the
`D` colour rows and counted once, allocated with no row distinguished, leaves each row `1/D`;
A's ledger (one row) carries it as the credit `Units.inverseD = −1/D`.
The premise is only that the step from one direction to the next does not change the allocation (`rows_equal`). -/
theorem singlet_reference_share (r : E8Constants.General.ReferenceCapacity.Grid) (f : Fin D → ℝ)
    (hsym : ∀ i, f (finRotate D i) = f i)
    (htot : ∑ i, f i = (ParticleConstants.Localization.unitEventCost).value
      ((univ : Finset (Fin D)).biUnion fun _ => {r}))
    (i : Fin D) : f i = 1 / (D : ℝ) ∧ -f i = inverseD := by
  rw [ParticleConstants.SectorMap.shared_once D D_pos ParticleConstants.Localization.unitEventCost r,
    cell_cost] at htot
  have h := rows_equal f 1 hsym htot i
  exact ⟨h, by rw [h]; rfl⟩

end HadronSubstrate.SingletReference
