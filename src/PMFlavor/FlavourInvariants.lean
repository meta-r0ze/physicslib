import PMSubstrate.E8Values
import PMFlavor.CKM
import PMFlavor.FlavourConstants
import PMFlavor.PMNS

/-!
# The canonical comparison formulas evaluated on substrate invariants

CKM and PMNS own the formula definitions. E8Values owns D, nu, sigma and chi.
This module contains arithmetic identities only: no second formula ledger and
no local constant aliases. The identities do not derive the functional forms.
The aperture, transfer readout, atmospheric strain, phase and CP branch still
need their stated application inputs. The golden ratio is derived by
GoldenGeometry/SixHundredCell; choosing the solar function of it is supplied.
The reference outlet deficit is upstream in PMConstants.FlavourDressing;
its physical charged-current inheritance remains conditional. Comparisons
with measured entries live in tools/e8p, not here.
-/
noncomputable section
namespace PMFlavor.FlavourInvariants
open PMSubstrate.E8Values

theorem s12_eq : CKM.s12 = Real.pi / ((nu : ℝ)-chi) := by
  rw [nu_eq,chi_eq]; norm_num [CKM.s12]
theorem s13_eq : CKM.s13 = 1 / ((chi : ℝ)*PMSubstrate.geometricIndex+Real.pi) := by
  rw [chi_eq]; rfl
theorem vcb_eq_ : CKM.vcb = (Real.pi+chi) / (PMSubstrate.geometricIndex-(D : ℝ)*Real.pi) := by
  rw [chi_eq,D_eq]; rfl
theorem delta_eq_ : CKM.δ = Real.arctan ((sigma : ℝ)/chi) := by
  rw [sigma_eq,chi_eq]; rfl
theorem solar_eq : PMNS.sineSquared 0 = 1 / (2*FlavourConstants.φ) := rfl
theorem atmos_eq : PMNS.sineSquared 1 = (1/(chi : ℝ))*(1+Real.pi/((nu : ℝ)+sigma)) := by
  rw [nu_eq,sigma_eq,chi_eq]
  norm_num [PMNS.sineSquared]; ring
theorem reactor_eq : PMNS.sineSquared 2 = ((sigma : ℝ)-chi)/PMSubstrate.geometricIndex := by
  rw [sigma_eq,chi_eq]; norm_num [PMNS.sineSquared]

theorem nu_minus_chi_eq : (nu : ℝ)-chi=14 := by rw [nu_eq,chi_eq]; norm_num
theorem nu_plus_sigma_eq : (nu : ℝ)+sigma=21 := by rw [nu_eq,sigma_eq]; norm_num
theorem sigma_minus_chi_eq : (sigma : ℝ)-chi=3 := by rw [sigma_eq,chi_eq]; norm_num

end PMFlavor.FlavourInvariants
