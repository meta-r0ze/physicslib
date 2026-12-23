import E8Constants.InterfaceCorrection
import E8Constants.CertifiedConstants

/-! Constant effective weights. A count must come from a specified response model.
-/

noncomputable section
namespace E8Constants.InterfaceWeightWindow

open E8Constants

/-- `Δr` for a constant effective spectral weight. -/
def deltaRWeight (N : ℕ) : ℝ :=
  (E8Substrate.causalCoupling * N) / (1 + E8Substrate.causalCoupling * N)

/-- The five-mode count is the embedding dimension `σ = 5`. -/
theorem effective_weight_eq_sigma : (5 : ℕ) = E8Substrate.E8Values.sigma := by
  rw [E8Substrate.E8Values.sigma_eq]

end E8Constants.InterfaceWeightWindow
