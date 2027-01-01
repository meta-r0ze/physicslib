import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dirichlet cube eigenvalue

The separable Dirichlet eigenvalue of the `n×n×n` cube, `λ_{abc} = 6 − 2cos(πa/(n+1)) −
2cos(πb/(n+1)) − 2cos(πc/(n+1))`. The finite beta spectral rate
(`ParticleTransitions.BetaLattice`) uses it as the mode
energy.
-/

noncomputable section
namespace ParticleTransitions

/-- Dirichlet eigenvalue of the `n×n×n` cube. -/
def dirichletEigenvalue (n a b c : Nat) : ℝ :=
  6
    - 2 * Real.cos (Real.pi * a / (n + 1))
    - 2 * Real.cos (Real.pi * b / (n + 1))
    - 2 * Real.cos (Real.pi * c / (n + 1))

end ParticleTransitions
