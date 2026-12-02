import PMAction.FlavourWallReduction
import PMFlavor.FlavourCurrent

/-! Abstract spacetime spin/flavour currents. The internal-axis native realization is deleted; KA TypedModes supplies the independent internal factor. -/
noncomputable section
namespace PMFlavor.NativeFlavourCurrent
open Matrix PMAction
open scoped Kronecker
variable {f : Type*} [Fintype f] [DecidableEq f]
abbrev Modes := FlavourWallReduction.Ix f
def spinProjector : ConcreteFermion.Spin := (1/2 : ℂ) • (1-ConcreteFermion.gamma)

def modelCurrent (G : Matrix f f ℂ) : Matrix (Modes (f := f)) (Modes (f := f)) ℂ :=
  fromBlocks (spinProjector ⊗ₖ G) 0 0 (spinProjector ⊗ₖ G)

abbrev F := Fin 3 ⊕ Fin 3
theorem charged_matrix (Uu Ud : FlavourCurrent.M) :
    (PMAction.FlavourWallReduction.basis (FlavourCurrent.basis Uu Ud))ᴴ *
      modelCurrent FlavourCurrent.raising *
      PMAction.FlavourWallReduction.basis (FlavourCurrent.basis Uu Ud) =
    modelCurrent (fromBlocks 0 (FlavourCurrent.mixing Uu Ud) 0 0) := by
  simp only [PMAction.FlavourWallReduction.basis, modelCurrent, fromBlocks_conjTranspose,
    fromBlocks_multiply, conjTranspose_zero, conjTranspose_kronecker, conjTranspose_one,
    mul_zero, zero_mul, zero_add, add_zero, ← mul_kronecker_mul, one_mul, mul_one,
    FlavourCurrent.charged_in_mass_basis]

end PMFlavor.NativeFlavourCurrent
