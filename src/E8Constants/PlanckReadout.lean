import E8Constants.GravityAccounting
import E8Constants.Depth
import E8Substrate.SIUnits

/-!
**Comparison / unit conversion.**

# Planck mass from the certified gravitational coupling

`m_P = m_e/√α_G`. The E8 content is the enclosure of `α_G` in
`GravityAccounting.channels_as_frame`; the electron mass is the CODATA unit input, as in
`PMElementaryParticles.PhysicalUnits`. Reported by `e8p` as `planck_mass`.
-/

noncomputable section
namespace E8Constants.PlanckReadout

open E8Constants
open E8Constants.CertifiedConstants

/-- Planck mass in GeV read out from the certified `α_G`, with the electron mass in GeV
(`E8Substrate.SIUnits`, CODATA 2022) as the supplied unit. -/
def planckMass : ℝ := E8Constants.Depth.planck E8Substrate.SIUnits.electronMassGeV (E8Constants.Depth.gravity E8Substrate.causalCoupling)

theorem planckMass_bounds :
    (1.22089354e19 : ℝ) < planckMass ∧ planckMass < 1.22089358e19 := by
  have hg := E8Constants.GravityAccounting.channels_as_frame
  have hs1 : (4.1854503939e-23 : ℝ) < Real.sqrt (E8Constants.Depth.gravity E8Substrate.causalCoupling) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [hg.1]
  have hs2 : Real.sqrt (E8Constants.Depth.gravity E8Substrate.causalCoupling) < (4.1854505134e-23 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [hg.2]
  have hpos : 0 < Real.sqrt (E8Constants.Depth.gravity E8Substrate.causalCoupling) := by linarith
  unfold planckMass E8Constants.Depth.planck E8Substrate.SIUnits.electronMassGeV
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith [hs2]
  · rw [div_lt_iff₀ hpos]
    nlinarith [hs1]

end E8Constants.PlanckReadout
