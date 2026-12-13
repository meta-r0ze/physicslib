import E8Constants.VevAccounting
import E8Constants.PersistenceClosures
import E8Constants.RequirementRows

/-! VEV correction forms and certified substrate enclosures. -/

noncomputable section
namespace E8Constants.VevCorrections
open E8Constants ElectroweakE8 CertifiedConstants ElectroweakBounds

def V : ℝ := vev E8Substrate.causalCoupling electronGeV
def Y : ℝ := bareYukawa
def x : ℝ := E8Substrate.causalCoupling / effectiveDimension

lemma V_bounds : (246.2196381 : ℝ) < V ∧ V < 246.2196382 := vev_bounds

lemma Y_val : Y = 1 / (31 * 6 * 43 ^ 2) := by
  unfold Y bareYukawa
  rw [E8Substrate.E8Values.embeddingLoad_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.Delta_eq]
  norm_num

lemma x_bounds : (0.0017545277 : ℝ) < x ∧ x < 0.0017545279 := by
  have ha := alpha_bounds
  have hd := JointConstants.inverse_dimension_bounds
  have : x = E8Substrate.causalCoupling * (1 / effectiveDimension) := by unfold x; ring
  rw [this]; constructor <;> nlinarith [ha.1, ha.2, hd.1, hd.2]

/-- The formula with noise divisor `k`. -/
def withDivisor (k : ℝ) : ℝ := V * (1 - Y / k) / (1 - Y / 3)

/-- The formula with effective dimension `Dp` in place of `D_eff`. -/
def withDimension (Dp : ℝ) : ℝ := V * (1 + E8Substrate.causalCoupling / Dp) / (1 + x)

end E8Constants.VevCorrections
