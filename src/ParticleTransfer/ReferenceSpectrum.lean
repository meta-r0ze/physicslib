import ParticleTransfer.ReferenceFlavor

/-!
# The PMNS rows are not stationary references

Ray persistence and its single-eigenspace criterion are generic and live in
`E8Action.RayPersistence` (`Persists`, `persists_iff_single_energy`,
`full_support_iff_constant`, `one_tick_iff_of_band`). Here: every PMNS flavor
row has full support, so it is stationary only for equal energies.
-/

noncomputable section
namespace ParticleTransfer.ReferenceSpectrum
open Complex E8Action.RayPersistence

/-- Every charged-flavor row of the supplied PMNS matrix has full support.
It therefore cannot be a stationary reference unless the supplied energies are all equal. -/
theorem pmns_flavor_persists_iff (energy : Fin 3 → ℝ) (a : Fin 3) :
    Persists energy (fun i => star (PMNS.matrix a i)) ↔ ∃ E, ∀ i, energy i = E := by
  apply full_support_iff_constant
  intro i
  simpa using GenerationBreaking.pmns_all_nonzero a i

end ParticleTransfer.ReferenceSpectrum
