import E8Substrate.TranslationD
import E8Substrate.E8Unique
import E8Substrate.PhysicalBridge

/-!
# When is a lattice E8?

A lattice is E8 if a change of basis takes its table of pairings to that of E8. The rank is not put in.
Which postulates lead to it is in `Vacuum.geometric_selects_e8`.
-/
noncomputable section
namespace E8Substrate.ClaimBoundary
open Matrix

/-- Integral equivalence, allowing the rank to be determined by constraints. -/
def IsE8 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ e : Fin 8 ≃ Fin n, ∃ P : Matrix (Fin 8) (Fin 8) ℤ,
    IsUnit P.det ∧ Pᵀ * A.submatrix e e * P = Lattices.gram

end E8Substrate.ClaimBoundary
