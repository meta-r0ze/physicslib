import E8Substrate.E8Values
import ParticleTransfer.CKM
import ParticleAction.Transfer.FlavorConstants
import ParticleTransfer.PMNS

/-!
# The canonical comparison formulas evaluated on substrate invariants

CKM and PMNS own the formula definitions. E8Values owns D, nu, sigma and chi.
This module contains arithmetic identities only: no second formula ledger and
no local constant aliases. The identities do not derive the functional forms.
The aperture, transfer readout, atmospheric strain and CP branch still need
their stated application inputs; the CKM phase is the removal corner (`CKM.δ`). The solar angle is the in-cycle share
`π/10` over the ten type-preserving lepton channels (`ConductionRule.lepton_rule`).
The reference outlet deficit is upstream in E8Constants.FlavorDressing;
its physical charged-current inheritance remains conditional. Comparisons
with measured entries live in tools/e8p, not here.
-/
noncomputable section
namespace ParticleTransfer.FlavorInvariants
open E8Substrate.E8Values

theorem s12_eq : CKM.s12 = Real.pi / ((nu : ℝ)-chi) := by
  rw [nu_eq,chi_eq]; norm_num [CKM.s12]
theorem s13_eq : CKM.s13 = 1 / ((chi : ℝ)*E8Substrate.geometricIndex+Real.pi) := by
  rw [chi_eq]; rfl
theorem vcb_eq_ : CKM.vcb = (Real.pi+chi) / (E8Substrate.geometricIndex-(D : ℝ)*Real.pi) := by
  rw [chi_eq,D_eq]; rfl
theorem solar_eq : PMNS.sineSquared 0 = Real.pi / 10 := rfl
theorem atmos_eq : PMNS.sineSquared 1 = (1/(chi : ℝ))*(1+Real.pi/((nu : ℝ)+sigma)) := by
  rw [nu_eq,sigma_eq,chi_eq]
  norm_num [PMNS.sineSquared]; ring
theorem reactor_eq : PMNS.sineSquared 2 = ((sigma : ℝ)-chi)/E8Substrate.geometricIndex := by
  rw [sigma_eq,chi_eq]; norm_num [PMNS.sineSquared]

theorem nu_minus_chi_eq : (nu : ℝ)-chi=14 := by rw [nu_eq,chi_eq]; norm_num
theorem nu_plus_sigma_eq : (nu : ℝ)+sigma=21 := by rw [nu_eq,sigma_eq]; norm_num
theorem sigma_minus_chi_eq : (sigma : ℝ)-chi=3 := by rw [sigma_eq,chi_eq]; norm_num

end ParticleTransfer.FlavorInvariants
