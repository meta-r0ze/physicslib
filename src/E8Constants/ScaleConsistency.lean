import E8Constants.ElectroweakBounds

/-! A common interface factor preserves the mass ratio (`ratio_every_scale`).
The separate electron closure condition excludes a 5/4 coefficient
(`closure_coefficient`, `stated_dressing_excluded`). No anchor selects a factor here.
-/

noncomputable section
namespace E8Constants.ScaleConsistency
open ElectroweakE8 CertifiedConstants JointConstants GaugeSpectrum ElectroweakBounds

/-! ## Gauge readouts with one interface factor -/

theorem ratio_every_scale (k : ℝ) :
    k * wMassSquared E8Substrate.causalCoupling electronGeV = (1 - clockRatio) * (k * zMassSquared E8Substrate.causalCoupling electronGeV) := by
  rw [mass_split]; ring

/-! ## Electron relation: the Yukawa fixed by the VEV -/

def closureYukawa : ℝ := Real.sqrt 2 / vevRatio E8Substrate.causalCoupling

theorem closure_exact {me : ℝ} (hme : me ≠ 0) :
    closureYukawa * vev E8Substrate.causalCoupling me / Real.sqrt 2 = me := by
  have hr : vevRatio E8Substrate.causalCoupling ≠ 0 := (vev_ratio_bounds.1.trans' (by norm_num)).ne'
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  unfold closureYukawa vev; field_simp

def closureCoefficient : ℝ := (closureYukawa / bareYukawa - 1) / E8Substrate.causalCoupling

theorem closure_ratio_bounds :
    (1.009397379 : ℝ) < closureYukawa / bareYukawa ∧ closureYukawa / bareYukawa < 1.0093973793 := by
  have hr := vev_ratio_bounds
  have hs := sqrt_two_bounds
  have hr0 : 0 < vevRatio E8Substrate.causalCoupling := by linarith [hr.1]
  have heq : closureYukawa / bareYukawa = Real.sqrt 2 * 343914 / vevRatio E8Substrate.causalCoupling := by
    unfold closureYukawa bareYukawa; field_simp; norm_num
  rw [heq]
  constructor
  · rw [lt_div_iff₀ hr0]; nlinarith [hr.1, hr.2, hs.1, hs.2]
  · rw [div_lt_iff₀ hr0]; nlinarith [hr.1, hr.2, hs.1, hs.2]

theorem closure_coefficient :
    (1.28777 : ℝ) < closureCoefficient ∧ closureCoefficient < 1.28779 := by
  have hq := closure_ratio_bounds
  have ha := alpha_bounds
  have ha0 : 0 < E8Substrate.causalCoupling := by linarith [ha.1]
  unfold closureCoefficient
  constructor
  · rw [lt_div_iff₀ ha0]; nlinarith [hq.1, ha.2]
  · rw [div_lt_iff₀ ha0]; nlinarith [hq.2, ha.1]

theorem stated_dressing_excluded : closureCoefficient ≠ 5/4 := by
  have := closure_coefficient.1; intro h; rw [h] at this; norm_num at this

end E8Constants.ScaleConsistency
