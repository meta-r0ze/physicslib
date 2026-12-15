import E8Action.FlavorWallReduction
import ParticleTransfer.FlavorCurrent

/-! Abstract spacetime spin/flavor currents. The internal-axis native realization is deleted; ParticleSubstrate TypedModes supplies the independent internal factor. -/
noncomputable section
namespace ParticleTransfer.NativeFlavorCurrent
open Matrix E8Action
open scoped Kronecker
variable {f : Type*} [Fintype f] [DecidableEq f]
abbrev Modes := FlavorWallReduction.Ix f
def spinProjector : ConcreteFermion.Spin := (1/2 : ℂ) • (1-ConcreteFermion.gamma)

def modelCurrent (G : Matrix f f ℂ) : Matrix (Modes (f := f)) (Modes (f := f)) ℂ :=
  fromBlocks (spinProjector ⊗ₖ G) 0 0 (spinProjector ⊗ₖ G)

abbrev F := Fin 3 ⊕ Fin 3
theorem charged_matrix (Uu Ud : FlavorCurrent.M) :
    (E8Action.FlavorWallReduction.basis (FlavorCurrent.basis Uu Ud))ᴴ *
      modelCurrent FlavorCurrent.raising *
      E8Action.FlavorWallReduction.basis (FlavorCurrent.basis Uu Ud) =
    modelCurrent (fromBlocks 0 (FlavorCurrent.mixing Uu Ud) 0 0) := by
  simp only [E8Action.FlavorWallReduction.basis, modelCurrent, fromBlocks_conjTranspose,
    fromBlocks_multiply, conjTranspose_zero, conjTranspose_kronecker, conjTranspose_one,
    mul_zero, zero_mul, zero_add, add_zero, ← mul_kronecker_mul, one_mul, mul_one,
    FlavorCurrent.charged_in_mass_basis]

end ParticleTransfer.NativeFlavorCurrent
