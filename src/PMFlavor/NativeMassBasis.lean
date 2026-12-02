import PMFlavor.NativeFlavourCurrent
import PMFlavor.MassMixing

/-! The current's complete mass frame also diagonalizes the actual constructed
up/down wall link. Its spectra can be held fixed while every unitary mixing
matrix is realized. This rules out inferring angle selection from the new native
representation alone; it does not impose a cost or breaking law. -/
noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
namespace PMFlavor.NativeMassBasis
open Matrix PMAction NativeFlavourCurrent
open scoped Kronecker

def link (Uu Ud : FlavourCurrent.M) (mu md : Fin 3 → ℝ) : Matrix F F ℂ :=
  fromBlocks (PMAction.FlavourEvolution.hamiltonian Uu mu) 0 0 (PMAction.FlavourEvolution.hamiltonian Ud md)
def spectrum (mu md : Fin 3 → ℝ) : F → ℝ := Sum.elim mu md

theorem link_hermitian (Uu Ud : FlavourCurrent.M) (mu md : Fin 3 → ℝ) :
    (link Uu Ud mu md).IsHermitian := by
  simp [IsHermitian, link, fromBlocks_conjTranspose, (MassMixing.mass_hermitian Uu mu).eq,
    (MassMixing.mass_hermitian Ud md).eq]

private theorem mass_diagonal (U : FlavourCurrent.M) (m : Fin 3 → ℝ) (hU : U * Uᴴ = 1) :
    Uᴴ * PMAction.FlavourEvolution.hamiltonian U m * U = PMAction.LinkExpansion.genDiag m := by
  rw [Matrix.mul_assoc, MassMixing.diagonalizes U m hU, ← Matrix.mul_assoc,
    mul_eq_one_comm.mp hU, Matrix.one_mul]

theorem diagonalizes_link (Uu Ud : FlavourCurrent.M) (mu md : Fin 3 → ℝ)
    (hu : Uu * Uuᴴ = 1) (hd : Ud * Udᴴ = 1) :
    (FlavourCurrent.basis Uu Ud)ᴴ * link Uu Ud mu md * FlavourCurrent.basis Uu Ud =
      diagonal (fun i => (spectrum mu md i : ℂ)) := by
  simp only [FlavourCurrent.basis, link, fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, mass_diagonal Uu mu hu,
    mass_diagonal Ud md hd]
  ext i j
  cases i <;> cases j <;> simp [PMAction.LinkExpansion.genDiag, spectrum, diagonal_apply, fromBlocks]


end PMFlavor.NativeMassBasis
