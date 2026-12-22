import E8Constants.CurrentConstants
import ParticleConstants.RowTemplate
import E8Action.LoopSeries

/-!
# Strong dressing of the tau hadronic width

Comparison only. Lean bounds a polynomial with supplied QCD coefficients and
a supplied running interval for α_s(m_τ). The inclusive massless quark-pair rate at the tau mass is

`h = S_EW (1 + δ_QCD)`, `δ_QCD = Σ c_n a^n`, `a = α_s^(3)(m_τ)/π`.

* `rtauCoeff` is the fixed-order (FOPT) series in `a`: `c1 = 1`, `c2 = 5.20232`,
  `c3 = 26.3659`, `c4 = 127.079` (Baikov-Chetyrkin-Kühn, PRL 101 (2008) 012002).
* The fifth coefficient is not known. `c5Estimate = 283` is the Beneke-Jamin
  estimate (JHEP 0809:044, eq. `c51`); `c5Max = 566 = 2 c5Estimate` is the model bound.
* `sEW α L = 1 + (2α/π)L + 5α/(12π)`, `L = ln(M_Z/m_τ)`. The additional model
  allowance `[0, 0.001]` covers the resummed remainder (Erler hep-ph/0211345 quotes `1.0201`).
* `asMtau_lo` and `asMtau_hi` enclose the four-loop RGE flow from the E8 `α_s(M_Z)`.
  The interval comes from the comparison flow in
  `tools/strong_running_check.py`. The E8 rows give the quark thresholds at one common
  scale `μ*`; `μ*` itself is the open model item.

`h_bounds` is the interval used by the decay registry.  The chain is E8 for `α_s(M_Z)`,
the tree `M_Z`, `α`, and the colour rows; supplied inputs for the series coefficients, the
RGE-flow interval and `L`; model for `μ*`, the fifth-order bound and the `S_EW` remainder.
-/

noncomputable section
namespace HadronConstants.StrongDressing
open E8Action.LoopSeries

/-- Supplied order 2 massless FOPT coefficient (Baikov–Chetyrkin–Kühn, PRL 101, 012002). -/
def fopt2 : ℝ := 5.20232

/-- Supplied order 3 massless FOPT coefficient (Baikov–Chetyrkin–Kühn, PRL 101, 012002). -/
def fopt3 : ℝ := 26.3659

/-- Supplied order 4 massless FOPT coefficient (Baikov–Chetyrkin–Kühn, PRL 101, 012002). -/
def fopt4 : ℝ := 127.079

/-- The FOPT coefficients of the massless quark-pair rate; order five is left to `c5`. -/
def rtauCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => fopt2
  | 3 => fopt3
  | 4 => fopt4
  | _ => 0

theorem rtau_truncate_eq (a : ℝ) :
    truncate rtauCoeff a 5 =
      a + 5.20232 * a ^ 2 + 26.3659 * a ^ 3 + 127.079 * a ^ 4 := by
  rw [truncate]
  norm_num [rtauCoeff, fopt2, fopt3, fopt4, Finset.sum_range_succ]

/-- Beneke-Jamin five-loop estimate, JHEP 0809:044 eq. `c51`. -/
def c5Estimate : ℝ := 283

/-- The model bound on the fifth coefficient: `[0, 2 × estimate]`. -/
def c5Max : ℝ := 2 * c5Estimate

/-- The electroweak factor `S_EW(α,L)`. -/
def sEW (α L : ℝ) : ℝ := 1 + (2 * α / Real.pi) * L + 5 * α / (12 * Real.pi)

/-- `L = ln(M_Z/m_τ)` with the E8 tree `M_Z` and the E8 tau row. -/
def LzTau : ℝ :=
  Real.log (Real.sqrt (E8Constants.GaugeSpectrum.zMassSquared E8Substrate.causalCoupling
      E8Constants.ElectroweakBounds.electronGeV) /
    (ParticleConstants.RowTemplate.tau * E8Constants.ElectroweakBounds.electronGeV))

/-- The `S_EW` interval including the model remainder allowance. -/
def sEW_lo : ℝ := 1.01917
def sEW_hi : ℝ := 1.02028

/-- The four-loop three-flavor RGE-flow interval at `m_τ` (tool output, rounded outward). -/
def asMtau_lo : ℝ := 0.308
def asMtau_hi : ℝ := 0.318

/-- The dressed hadronic width factor.  The fifth-order term is explicit. -/
def h (a S c5 : ℝ) : ℝ := S * (1 + truncate rtauCoeff a 5 + c5 * a ^ 5)

/-- **The strong dressing interval.**  For `a` in the RGE-flow interval divided by `π`,
`S` in the `S_EW` interval, and `c5` in `[0, c5Max]`, the factor lies in
`[1.207, 1.226]`. -/
theorem h_bounds {a S c5 : ℝ}
    (ha1 : asMtau_lo / Real.pi < a) (ha2 : a < asMtau_hi / Real.pi)
    (hS1 : sEW_lo < S) (hS2 : S < sEW_hi)
    (hc5lo : 0 ≤ c5) (hc5hi : c5 ≤ c5Max) :
    (1.207 : ℝ) < h a S c5 ∧ h a S c5 < 1.226 := by
  unfold asMtau_lo asMtau_hi c5Max c5Estimate sEW_lo sEW_hi at *
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have ha1' : (0.098 : ℝ) < a := by
    have h : (0.098 : ℝ) < 0.308 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      nlinarith
    linarith
  have ha2' : a < (0.1013 : ℝ) := by
    have h : 0.318 / Real.pi < (0.1013 : ℝ) := by
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    linarith
  have hapos : 0 < a := by linarith [ha1']
  have hSpos : 0 < S := by linarith [hS1]
  have h2lo : (0.098 : ℝ) ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (by norm_num) ha1'.le 2
  have h3lo : (0.098 : ℝ) ^ 3 ≤ a ^ 3 :=
    pow_le_pow_left₀ (by norm_num) ha1'.le 3
  have h4lo : (0.098 : ℝ) ^ 4 ≤ a ^ 4 :=
    pow_le_pow_left₀ (by norm_num) ha1'.le 4
  have h2hi : a ^ 2 ≤ (0.1013 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hapos.le ha2'.le 2
  have h3hi : a ^ 3 ≤ (0.1013 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hapos.le ha2'.le 3
  have h4hi : a ^ 4 ≤ (0.1013 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hapos.le ha2'.le 4
  have h5hi : a ^ 5 ≤ (0.1013 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hapos.le ha2'.le 5
  have hc5nonneg : (0 : ℝ) ≤ c5 := hc5lo
  have hc5term_nonneg : (0 : ℝ) ≤ c5 * a ^ 5 :=
    mul_nonneg hc5nonneg (pow_nonneg hapos.le 5)
  have hc5hi' : c5 ≤ 566 := by linarith [hc5hi]
  have hc5term : c5 * a ^ 5 ≤ 566 * (0.1013 : ℝ) ^ 5 :=
    mul_le_mul hc5hi' h5hi (pow_nonneg hapos.le 5) (by norm_num)
  have hPlo : (1.1844 : ℝ) < 1 + truncate rtauCoeff a 5 + c5 * a ^ 5 := by
    rw [rtau_truncate_eq]
    nlinarith [ha1', h2lo, h3lo, h4lo, hc5term_nonneg]
  have hPhi : 1 + truncate rtauCoeff a 5 + c5 * a ^ 5 < (1.2016 : ℝ) := by
    rw [rtau_truncate_eq]
    nlinarith [ha2', h2hi, h3hi, h4hi, h5hi, hc5term]
  have hfacpos : (0 : ℝ) < 1 + truncate rtauCoeff a 5 + c5 * a ^ 5 := by linarith [hPlo]
  unfold h
  constructor
  · have hprod : sEW_lo * 1.1844 < S * (1 + truncate rtauCoeff a 5 + c5 * a ^ 5) :=
      mul_lt_mul'' hS1 hPlo (by norm_num [sEW_lo]) (by norm_num)
    norm_num [sEW_lo] at hprod ⊢
    linarith
  · have hprod : S * (1 + truncate rtauCoeff a 5 + c5 * a ^ 5) < sEW_hi * 1.2016 :=
      mul_lt_mul'' hS2 hPhi hSpos.le hfacpos.le
    norm_num [sEW_hi] at hprod ⊢
    linarith

end HadronConstants.StrongDressing
