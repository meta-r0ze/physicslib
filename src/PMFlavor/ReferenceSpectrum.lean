import PMFlavor.ReferenceFlavour

/-!
# The PMNS rows are not stationary references

Ray persistence and its single-eigenspace criterion are generic and live in
`PMAction.RayPersistence` (`Persists`, `persists_iff_single_energy`,
`full_support_iff_constant`, `one_tick_iff_of_band`). Here: every PMNS flavour
row has full support, so it is stationary only for equal energies.
-/

noncomputable section
namespace PMFlavor.ReferenceSpectrum
open Complex PMAction.RayPersistence

/-- Every charged-flavour row of the supplied PMNS matrix has full support.
It therefore cannot be a stationary reference unless the supplied energies are all equal. -/
theorem pmns_flavour_persists_iff (energy : Fin 3 → ℝ) (a : Fin 3) :
    Persists energy (fun i => star (PMNS.matrix a i)) ↔ ∃ E, ∀ i, energy i = E := by
  apply full_support_iff_constant
  intro i
  simpa using GenerationBreaking.pmns_all_nonzero a i

end PMFlavor.ReferenceSpectrum
