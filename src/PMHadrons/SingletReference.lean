import PMFermionConstants.ColourRecord
import PMFermionConstants.LocalizationEconomy
import PMHadrons.HadronRest

/-!
# The singlet reference: the nucleon's `−1/D` is the Map share of one colour reference

A closed composite is a colour singlet, and colour is read only through a reference (KA
`ColourMap`). The reference is in-band: no parent supplies the colour frame, and Economy keeps
exactly one reference cell in the colour record's `D × Δ` grid (FC
`ColourRecord.reference_cell_selected`). A colour record restores no boundary reference (FC
`BoundaryCredits.colour_requires_nothing`), so the composite has no parent boundary credit `χ`.

The grid's `D` rows are the colour axes; each carries a copy of A's held cone (FC
`ColourLocalization`, `Localization.colour_row`). The one cell serves all `D` rows and is counted
once (Rule 1, `SectorMap.shared_once`). No row is distinguished, because a colour axis has no
invariant reading (`ColourMap`; `StateIdentity`: an unheld reading leaves every configuration valid).

* `symmetric_share`: an allocation of one value over `N` rows that no row permutation changes gives
  every row `value / N`.
* `cell_cost`: one reference cell costs one event (`Localization.unitEventCost`).
* `singlet_reference_share`: the singlet's reference, counted once over the `D` rows, leaves each row
  `1/D`; A's ledger is one row and does not pay that share again (Rule 1), so it carries `−1/D`,
  which is `HadronRest.inverseD`, the unit in the nucleon base `Δ² − πD − 1/D`.

Premise (named, a reading of `ColourLocalization`): A's ledger books one row of B's grid. With it,
the nucleon's Map slot is `−1/D` and FC's row template value `−1 − χ` does not apply to a closed
singlet (in-band reference, no boundary credit). The proton ledger with `−1/D` matches CODATA
(`CompositeMasses.proton_ratio`); the row template would miss by about `2.7 mₑ`.
-/

noncomputable section
namespace PMHadrons.SingletReference
open Finset PMSubstrate.E8Values

/-- **Symmetric share.** If no permutation of the `N` rows changes an allocation, and the
allocation sums to `v`, each row gets `v / N`. -/
theorem symmetric_share {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (v : ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin N), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = v) (i : Fin N) : f i = v / N := by
  have hall : ∀ j, f j = f i := fun j => by
    simpa [Equiv.swap_apply_left] using hsym (Equiv.swap i j) i
  have hsum : ∑ j, f j = (N : ℝ) * f i := by
    rw [Finset.sum_congr rfl (fun j _ => hall j)]
    simp
  rw [htot] at hsum
  rw [eq_div_iff (by exact_mod_cast hN.ne')]
  linear_combination -hsum

/-- One reference cell costs one event. -/
theorem cell_cost {α : Type*} [DecidableEq α] (r : α) :
    (PMFermionConstants.Localization.unitEventCost (E := α)).value {r} = 1 := by
  simp [PMFermionConstants.Localization.unitEventCost]

theorem D_pos : 0 < D := by simp [D_eq]

/-- **The singlet reference share.** The colour record's one reference cell `r`, shared by the
`D` colour rows and counted once, allocated with no row distinguished, leaves each row `1/D`;
A's ledger (one row) carries it as the credit `HadronRest.inverseD = −1/D`. -/
theorem singlet_reference_share (r : PMConstants.General.ReferenceCapacity.Grid) (f : Fin D → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin D), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = (PMFermionConstants.Localization.unitEventCost).value
      ((univ : Finset (Fin D)).biUnion fun _ => {r}))
    (i : Fin D) : f i = 1 / (D : ℝ) ∧ -f i = HadronRest.inverseD := by
  rw [PMFermionConstants.SectorMap.shared_once D D_pos PMFermionConstants.Localization.unitEventCost r,
    cell_cost] at htot
  have h := symmetric_share D_pos f 1 hsym htot i
  exact ⟨h, by rw [h]; rfl⟩

/-- The nucleon base with its `−1/D` read as the singlet reference share. -/
theorem base_eq_share :
    CompositeMasses.base = (Delta : ℝ) ^ 2 - Real.pi * (D : ℝ) + HadronRest.inverseD := by
  unfold CompositeMasses.base HadronRest.inverseD
  ring

end PMHadrons.SingletReference
