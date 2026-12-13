import E8Constants.ElectroweakBounds
import E8Constants.ContentWeight

/-! The VEV as a function of the subtracted frame footprint. -/

noncomputable section
namespace E8Constants.VevAccounting
open E8Constants ElectroweakE8 CertifiedConstants ElectroweakBounds

/-- The formula with a general subtraction `L`. -/
def vevWith (L : ℝ) : ℝ := vev E8Substrate.causalCoupling electronGeV * ((2 * 43^2 - L) / 3510)

theorem frame_is_paper : vevWith 188 = vev E8Substrate.causalCoupling electronGeV := by
  unfold vevWith; norm_num

end E8Constants.VevAccounting
