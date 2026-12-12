import PMFermionConstants.ColourRecord
import PMFermionConstants.LocalizationEconomy
import PMHadronConstants.Units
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
namespace PMHadronConstants.SingletReference
open Finset PMSubstrate.E8Values
open PMHadronConstants.Units

/-- One reference cell costs one event. -/
theorem cell_cost {α : Type*} [DecidableEq α] (r : α) :
    (PMFermionConstants.Localization.unitEventCost (E := α)).value {r} = 1 := by
  simp [PMFermionConstants.Localization.unitEventCost]

theorem D_pos : 0 < D := by simp [D_eq]

/-- **The singlet reference share.** The colour record's one reference cell `r`, shared by the
`D` colour rows and counted once, allocated with no row distinguished, leaves each row `1/D`;
A's ledger (one row) carries it as the credit `Units.inverseD = −1/D`.
The row allocation uses `PersistenceMechanics.CapacityPartitioning.symmetric_share`. -/
theorem singlet_reference_share (r : PMConstants.General.ReferenceCapacity.Grid) (f : Fin D → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin D), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = (PMFermionConstants.Localization.unitEventCost).value
      ((univ : Finset (Fin D)).biUnion fun _ => {r}))
    (i : Fin D) : f i = 1 / (D : ℝ) ∧ -f i = inverseD := by
  rw [PMFermionConstants.SectorMap.shared_once D D_pos PMFermionConstants.Localization.unitEventCost r,
    cell_cost] at htot
  have h := PersistenceMechanics.CapacityPartitioning.symmetric_share D_pos f 1 hsym htot i
  exact ⟨h, by rw [h]; rfl⟩

end PMHadronConstants.SingletReference
