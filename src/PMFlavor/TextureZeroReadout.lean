import PMSubstrate.E8Values
import PMAction.TextureZero
import PMFlavor.CKM

/-!
# Conditional GST readout of the aperture

DownSectorCarriesCabibbo supplies a physical texture-frame identification,
zero up-side rotation at this order, and the identification of the charged
angle with the literal aperture pi/(nu-chi). ReferenceWallRotation proves
Gram-entry factors, but its hierarchy-angle estimate is explicitly outside
Lean and supplies no numerical up-rotation bound. It is not used to assert
that this hypothesis holds for either species.

CKM.s12 is the SIN entry pi/14 in the existing CKM convention. Treating that
same aperture as the ANGLE is an additional input of this comparison; no CKM
value is changed. The resulting value is dimensionless and is independent
of the mass-unit fork. Its enclosure is arithmetic, not an experimental error.
-/
noncomputable section
namespace PMFlavor.TextureZeroReadout
open PMAction

def msOverMd : ℝ := 1/(Real.tan CKM.s12)^2

/-- The literal aperture already present in the flavour library. Its CKM
name denotes a sine entry; the readout premise below treats it as an angle. -/
theorem aperture_value : CKM.s12=Real.pi/((PMSubstrate.E8Values.nu:ℝ)-PMSubstrate.E8Values.chi) := by
 rw [PMSubstrate.E8Values.nu_eq,PMSubstrate.E8Values.chi_eq]
 norm_num [CKM.s12]

/-- Named physical readout premise. The exact texture itself and its frame
are additional to Economy's determinant-zero condition. A nonzero up angle
would need its own propagated error; no such bound is selected here. -/
structure DownSectorCarriesCabibbo (q upAngle : ℝ) : Prop where
 negligible_up : upAngle=0
 charged_angle : TextureZero.angle q-upAngle=CKM.s12

theorem conditional_ratio (M q upAngle : ℝ) (hM : 0<M) (hq : 0<q)
 (h : DownSectorCarriesCabibbo q upAngle) :
 TextureZero.heavy M q/TextureZero.light M q=msOverMd := by
 have hang : CKM.s12=TextureZero.angle q := by
  have hc := h.charged_angle
  rw [h.negligible_up,sub_zero] at hc
  exact hc.symm
 exact TextureZero.inverse_ratio M q CKM.s12 hM hq hang

/-- Certified enclosure of the literal-angle candidate. -/
theorem msOverMd_bounds : (19.195 : ℝ)<msOverMd ∧ msOverMd<19.197 := by
 have hlo : (0.22439947:ℝ)<CKM.s12 := by
  unfold CKM.s12
  linarith [Real.pi_gt_d20]
 have hhi : CKM.s12<(0.22439948:ℝ) := by
  unfold CKM.s12
  linarith [Real.pi_lt_d20]
 have hp : 0<CKM.s12 := by linarith
 have h3lo := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.22439947) hlo.le 3
 have h3hi := pow_le_pow_left₀ hp.le hhi.le 3
 have h5hi := pow_le_pow_left₀ hp.le hhi.le 5
 have hs := Real.sin_bound (show |CKM.s12|≤1 by rw [abs_of_pos hp];linarith)
 rw [abs_of_pos hp] at hs
 have hslo : (0.2225161:ℝ)<Real.sin CKM.s12 := by
  have h := Real.sin_gt_sub_cube hp
  nlinarith [h3hi]
 have hshi : Real.sin CKM.s12<(0.2225219:ℝ) := by
  have hb := (abs_le.mp hs).2
  nlinarith [h3lo,h5hi]
 have hsn : Real.sin CKM.s12≠0 := by linarith
 have hspos : 0<(Real.sin CKM.s12)^2 := sq_pos_of_ne_zero hsn
 have hsql : (0.2225161:ℝ)^2<(Real.sin CKM.s12)^2 := by nlinarith
 have hsqu : (Real.sin CKM.s12)^2<(0.2225219:ℝ)^2 := by nlinarith
 unfold msOverMd
 rw [Real.tan_eq_sin_div_cos,div_pow,one_div_div,Real.cos_sq']
 constructor
 · apply (lt_div_iff₀ hspos).mpr
   nlinarith
 · apply (div_lt_iff₀ hspos).mpr
   nlinarith

end PMFlavor.TextureZeroReadout
