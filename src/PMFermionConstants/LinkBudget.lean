import PMConstants.GaugeSpectrum
import PMConstants.JointConstants

/-!
# The link budget in event units

`linkScale a = vevRatio a / sqrt 2` is the unsuppressed scalar-link budget at coupling `a`, read in
canonical events (`OccupancyCost`). `linkBudget` is its value at the derived coupling
`causalCoupling`; it is the t row's budget level (`Coefficients`, `ReadoutScale`).
`link_budget_bounds` gives rational PM bounds, no measured data.
-/
noncomputable section
namespace PMFermionConstants.LinkBudget
open PMSubstrate PMConstants PMConstants.ElectroweakE8

/-- Unsuppressed link budget in event units, for any coupling. -/
abbrev linkScale (a : ℝ) : ℝ := vevRatio a/Real.sqrt 2
/-- The link budget at the derived coupling. -/
abbrev linkBudget : ℝ := linkScale causalCoupling

theorem link_budget_bounds : (340710:ℝ)<linkBudget ∧ linkBudget<340715 := by
 have hv := JointConstants.vev_ratio_bounds
 have hs := JointConstants.sqrt_two_bounds
 have hp : 0<Real.sqrt (2:ℝ) := by positivity
 constructor
 · apply (lt_div_iff₀ hp).2; nlinarith [hv.1,hs.2]
 · apply (div_lt_iff₀ hp).2; nlinarith [hv.2,hs.1]

end PMFermionConstants.LinkBudget
