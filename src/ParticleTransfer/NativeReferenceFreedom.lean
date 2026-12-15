import ParticleTransfer.ReferenceSelection

/-!
# The same native reference eigenstate survives distinct flavor links

The complementary rotations in `ReferenceSelection` fix not just a three-vector
or its readout. Every scalar wall eigenmode in the reference flavor slot lifts
to the same full wall state, and then to the same nonzero register configuration
amplitude, for all rotations. The link can still change. The scalar eigenmode,
flavor identification, coherent admission and physical reference remain inputs.
-/
noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
namespace ParticleTransfer.NativeReferenceFreedom
open Matrix E8Action ReferenceSelection

theorem wall_reference_fixed (U : M) (c s : ℝ) (v : WallDispersion.Ix → ℂ) :
    E8Action.FlavorWallReduction.basis (basis U c s) *ᵥ E8Action.FlavorWallReduction.inject 1 v =
      E8Action.FlavorWallReduction.basis U *ᵥ E8Action.FlavorWallReduction.inject 1 v := by
  have ht : E8Action.FlavorWallReduction.basis (turn c s) *ᵥ E8Action.FlavorWallReduction.inject 1 v =
      E8Action.FlavorWallReduction.inject 1 v := by
    ext (⟨a,i⟩ | ⟨a,i⟩) <;> fin_cases i <;>
      simp [E8Action.FlavorWallReduction.basis, E8Action.FlavorWallReduction.inject, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, turn,
        Matrix.one_apply, Matrix.kroneckerMap_apply]
  rw [basis, ← E8Action.FlavorWallReduction.basis_mul, ← mulVec_mulVec, ht]

theorem wall_reference_eigenstate (U : M) (hu : U * Uᴴ=1) (c s : ℝ)
    (h : c^2+s^2=1) (m : Fin 3 → ℝ) (k : Fin 3 → ℝ) (δ : ℝ)
    (v : WallDispersion.Ix → ℂ) (hv : v ≠ 0) (E : ℂ)
    (he : WallDispersion.Hy k δ (m 1) *ᵥ v = E • v) :
    let ψ := E8Action.FlavorWallReduction.basis U *ᵥ E8Action.FlavorWallReduction.inject 1 v
    ψ ≠ 0 ∧ WallExchange.H k δ (E8Action.FlavorEvolution.hamiltonian (basis U c s) m) *ᵥ ψ = E • ψ := by
  have hb := basis_unitary U hu c s h
  have hd : (basis U c s)ᴴ * E8Action.FlavorEvolution.hamiltonian (basis U c s) m * basis U c s =
      diagonal (fun j => (m j:ℂ)) := by
    simp [E8Action.FlavorEvolution.hamiltonian, Matrix.mul_assoc,
      ← Matrix.mul_assoc (basis U c s)ᴴ (basis U c s), mul_eq_one_comm.mp hb]
  have hh := E8Action.FlavorWallReduction.lift_eigenstate k δ _ (basis U c s)
    (mul_eq_one_comm.mp hb) hb m hd 1 v hv E he
  simpa only [wall_reference_fixed] using hh


end ParticleTransfer.NativeReferenceFreedom
