import E8Action.FlavorWallReduction
import E8Action.FlavorEvolution
import ParticleTransfer.MassMixing
import E8Action.IsometricDynamics

/-! Abstract wall-eigenmode preparation with an independent record amplitude. The obsolete encoded internal-axis evolution is deleted. Generic IsometricDynamics and FlavorEvolution remain canonical. -/
noncomputable section
namespace ParticleTransfer.NativeFlavorPropagation
open Matrix E8Action
variable {f r : Type*} [Fintype f] [DecidableEq f] [Fintype r] [DecidableEq r]
abbrev Modes := FlavorWallReduction.Ix f
def preparation (Ψ : Matrix (Modes (f := f)) (Fin 3) ℂ) (ρ : r → ℂ) :
    Matrix (Modes (f := f) × r) (Fin 3) ℂ := fun q j => Ψ q.1 j * ρ q.2

omit [DecidableEq f] [DecidableEq r] in
theorem preparation_isometry (Ψ : Matrix (Modes (f := f)) (Fin 3) ℂ) (ρ : r → ℂ)
    (hΨ : Ψᴴ * Ψ = 1) (hρ : ∑ j, star (ρ j) * ρ j = 1) :
    (preparation Ψ ρ)ᴴ * preparation Ψ ρ = 1 := by
  ext i j
  have he : ((preparation Ψ ρ)ᴴ * preparation Ψ ρ) i j =
      (Ψᴴ * Ψ) i j * (∑ k, star (ρ k) * ρ k) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, preparation, Fintype.sum_prod_type,
      star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he, hΨ, hρ, mul_one]

end ParticleTransfer.NativeFlavorPropagation
