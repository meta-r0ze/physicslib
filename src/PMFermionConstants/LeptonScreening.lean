import PMFermionConstants.RowTemplate
import PMConstants.ElectroweakBounds
import PMConstants.WZOnShell
import PMConstants.CertifiedConstants
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Leptonic screening of the electric read, from the lepton rows

The W and Z execute their reads at their own mass (PMConstants `ReadScale`), so the electric
coupling in their masses is screened by the charged records lighter than them. For the three
charged leptons, with masses their rows times the electron unit, the one-loop screening between
`0` and the Z is

  `Delta alpha_lept = alpha/(3 pi) * sum_l (2 log(mZ/m_l) - 5/3)`

(`deltaAlphaLept`). `deltaAlphaE8`: with the substrate's `alpha`, the tree Z (`89.57 .. 89.58`
GeV, `ElectroweakBounds.z_mass_bounds`) and the rows (`RowTemplate.row_bounds`), the value lies in
`0.0312 .. 0.0315` (`deltaAlphaE8_bounds`; standard leptonic value `0.0315`). It is the leptonic
part of `Delta r` in PMConstants `WZOnShell.on_shell_relation`.

Log certificates: `log_between` turns `exp` bounds (`Real.exp_one_gt_d9`, `exp_one_lt_d9`, and
`(1 + x/32)^32 <= exp x <= (1 - x/32)^(-32)`) into bounds on `log`.
-/

noncomputable section
namespace PMFermionConstants.LeptonScreening
open PMFermionConstants.RowTemplate

/-- Leptonic screening at scale `mZ`: `alpha/(3 pi) sum_l (2 log(mZ/m_l) - 5/3)`, `m_l` the rows
times `me`. -/
def deltaAlphaLept (a mZ me : ℝ) : ℝ :=
  a / (3 * Real.pi) *
    ((2 * Real.log (mZ / (leptonRowValue .e * me)) - 5 / 3) +
      (2 * Real.log (mZ / (leptonRowValue .mu * me)) - 5 / 3) +
        (2 * Real.log (mZ / (leptonRowValue .tau * me)) - 5 / 3))

/-- The E8 value: the substrate's `alpha`, the tree Z, the electron unit in GeV. -/
def deltaAlphaE8 : ℝ :=
  deltaAlphaLept PMSubstrate.causalCoupling
    (Real.sqrt (PMConstants.GaugeSpectrum.zMassSquared PMSubstrate.causalCoupling
      PMConstants.ElectroweakBounds.electronGeV))
    PMConstants.ElectroweakBounds.electronGeV

/-! ## Log certificates -/

private theorem exp_upper (x : ℝ) (k : ℕ) (hk : 0 < k) (hx : x / k < 1) :
    Real.exp x ≤ (1 / (1 - x / k)) ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hpos : 0 < 1 - x / k := by linarith
  have he := Real.exp_pos (x / k)
  have h1 : Real.exp (x / k) ≤ 1 / (1 - x / k) := by
    have h := Real.add_one_le_exp (-(x / k))
    rw [Real.exp_neg] at h
    rw [le_div_iff₀ hpos]
    calc Real.exp (x / k) * (1 - x / k) ≤ Real.exp (x / k) * (Real.exp (x / k))⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = 1 := mul_inv_cancel₀ he.ne'
  calc Real.exp x = Real.exp (x / k) ^ k := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
    _ ≤ (1 / (1 - x / k)) ^ k := pow_le_pow_left₀ he.le h1 k

private theorem exp_lower (x : ℝ) (k : ℕ) (hk : 0 < k) (hx : 0 ≤ 1 + x / k) :
    (1 + x / k) ^ k ≤ Real.exp x := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h1 : 1 + x / k ≤ Real.exp (x / k) := by linarith [Real.add_one_le_exp (x / k)]
  calc (1 + x / k) ^ k ≤ Real.exp (x / k) ^ k := pow_le_pow_left₀ hx h1 k
    _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- `log X` between `n + fa` and `n + fb`, from `exp` bounds. -/
private theorem log_between {X : ℝ} (n : ℕ) (fa fb : ℝ) (hX : 0 < X) (hfa : fa / 32 < 1)
    (hfb : 0 ≤ 1 + fb / 32)
    (ha : (2.7182818286 : ℝ) ^ n * (1 / (1 - fa / 32)) ^ 32 < X)
    (hb : X < (2.7182818283 : ℝ) ^ n * (1 + fb / 32) ^ 32) :
    (n : ℝ) + fa < Real.log X ∧ Real.log X < (n : ℝ) + fb := by
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  have hup := exp_upper fa 32 (by norm_num) (by exact_mod_cast hfa)
  have hlo := exp_lower fb 32 (by norm_num) (by exact_mod_cast hfb)
  push_cast at hup hlo
  constructor
  · rw [Real.lt_log_iff_exp_lt hX, Real.exp_add, ← Real.exp_one_pow]
    calc Real.exp 1 ^ n * Real.exp fa ≤ (2.7182818286 : ℝ) ^ n * (1 / (1 - fa / 32)) ^ 32 :=
          mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le n) hup (Real.exp_pos _).le
            (by positivity)
      _ < X := ha
  · rw [Real.log_lt_iff_lt_exp hX, Real.exp_add, ← Real.exp_one_pow]
    calc X < (2.7182818283 : ℝ) ^ n * (1 + fb / 32) ^ 32 := hb
      _ ≤ Real.exp 1 ^ n * Real.exp fb :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) he2.le n) hlo (by positivity)
            (by positivity)

/-- `log (mZ/(r me))` bounds from bounds on `mZ` and `r`. -/
private theorem log_ratio_bounds {mZ r me : ℝ} (n : ℕ) (fa fb rl rh : ℝ)
    (hr : rl ≤ r ∧ r ≤ rh) (hrl : 0 < rl) (hme : 0 < me) (hmZ : 89.57 < mZ ∧ mZ < 89.58)
    (hfa : fa / 32 < 1) (hfb : 0 ≤ 1 + fb / 32)
    (ha : (2.7182818286 : ℝ) ^ n * (1 / (1 - fa / 32)) ^ 32 * (rh * me) < 89.57)
    (hb : 89.58 < (2.7182818283 : ℝ) ^ n * (1 + fb / 32) ^ 32 * (rl * me)) :
    (n : ℝ) + fa < Real.log (mZ / (r * me)) ∧ Real.log (mZ / (r * me)) < (n : ℝ) + fb := by
  have hr0 : 0 < r * me := mul_pos (by linarith [hr.1]) hme
  have hca : 0 ≤ (2.7182818286 : ℝ) ^ n * (1 / (1 - fa / 32)) ^ 32 := by positivity
  have hcb : 0 ≤ (2.7182818283 : ℝ) ^ n * (1 + fb / 32) ^ 32 := by positivity
  apply log_between n fa fb (div_pos (by linarith [hmZ.1]) hr0) hfa hfb
  · rw [lt_div_iff₀ hr0]
    have : (2.7182818286 : ℝ) ^ n * (1 / (1 - fa / 32)) ^ 32 * (r * me) ≤
        (2.7182818286 : ℝ) ^ n * (1 / (1 - fa / 32)) ^ 32 * (rh * me) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.2 hme.le) hca
    linarith [hmZ.1]
  · rw [div_lt_iff₀ hr0]
    have : (2.7182818283 : ℝ) ^ n * (1 + fb / 32) ^ 32 * (rl * me) ≤
        (2.7182818283 : ℝ) ^ n * (1 + fb / 32) ^ 32 * (r * me) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.1 hme.le) hcb
    linarith [hmZ.2]

/-! ## The value -/

private theorem scale_bounds {A S : ℝ} (hA : 0.007297352562 < A ∧ A < 0.007297352563)
    (hS : 40.4 < S ∧ S < 40.58) :
    0.0312 < A / (3 * Real.pi) * S ∧ A / (3 * Real.pi) * S < 0.0315 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have h3p : 0 < 3 * Real.pi := by positivity
  have hA0 : 0 ≤ A := by linarith [hA.1]
  have hS0 : 0 ≤ S := by linarith [hS.1]
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ h3p]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.1.le) (sub_nonneg.mpr hS.1.le)]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h3p]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.2.le) hS0, mul_nonneg hA0 (sub_nonneg.mpr hS.2.le)]

/-- **The leptonic screening from the rows lies in `0.0312 .. 0.0315`.** -/
theorem deltaAlphaE8_bounds : 0.0312 < deltaAlphaE8 ∧ deltaAlphaE8 < 0.0315 := by
  have hme : PMConstants.ElectroweakBounds.electronGeV = 51099895069 / 10 ^ 14 := by
    rw [PMConstants.ElectroweakBounds.electronGeV, PMSubstrate.SIUnits.electronMassGeV_eq,
      ← PMSubstrate.SIUnits.electronMassMeVRat_cast]
    norm_num [PMSubstrate.SIUnits.electronMassMeVRat]
  have hme0 : 0 < PMConstants.ElectroweakBounds.electronGeV := by rw [hme]; norm_num
  have hmZ := PMConstants.ElectroweakBounds.z_mass_bounds
  have hmu := row_bounds .mu
  have hta := row_bounds .tau
  norm_num [rowBounds] at hmu hta
  have he : leptonRowValue .e = 1 := row_e
  have Le := log_ratio_bounds (r := leptonRowValue .e) 12 (6 / 100) (9 / 100) 1 1
    ⟨he.ge, he.le⟩ one_pos hme0 hmZ (by norm_num) (by norm_num)
    (by rw [hme]; norm_num) (by rw [hme]; norm_num)
  have Lm := log_ratio_bounds (r := leptonRowValue .mu) 7 (-27 / 100) (-24 / 100)
    206.76827223 206.76827224 ⟨by linarith [hmu.1], by linarith [hmu.2]⟩ (by norm_num) hme0 hmZ
    (by norm_num) (by norm_num) (by rw [hme]; norm_num) (by rw [hme]; norm_num)
  have Lt := log_ratio_bounds (r := leptonRowValue .tau) 4 (-9 / 100) (-6 / 100)
    3477.36754979 3477.36754981 ⟨by linarith [hta.1], by linarith [hta.2]⟩ (by norm_num) hme0 hmZ
    (by norm_num) (by norm_num) (by rw [hme]; norm_num) (by rw [hme]; norm_num)
  push_cast at Le Lm Lt
  unfold deltaAlphaE8 deltaAlphaLept
  exact scale_bounds PMConstants.CertifiedConstants.alpha_bounds
    ⟨by linarith [Le.1, Lm.1, Lt.1], by linarith [Le.2, Lm.2, Lt.2]⟩

end PMFermionConstants.LeptonScreening
