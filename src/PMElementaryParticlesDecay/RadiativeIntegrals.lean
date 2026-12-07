import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-!
# The logarithmic integral for the one-loop radiative calculation

On `[0, 1]` the real dilogarithm series agrees with the integral of
`−log(1 − x)/x`. The logarithm series gives the kernel on the open
interval. The integrated monomials are dominated by the Basel series,
which justifies integrating the series through the endpoint.
-/

noncomputable section
namespace PMElementaryParticlesDecay.RadiativeIntegrals

open MeasureTheory Set
open scoped Interval

/-- The real dilogarithm series, used on the unit interval. -/
def dilog (z : ℝ) : ℝ := ∑' n : ℕ, z ^ (n + 1) / (n + 1 : ℝ) ^ 2

private def term (n : ℕ) (x : ℝ) : ℝ := x ^ n / (n + 1 : ℝ)

private theorem term_hasSum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n => term n x) (-Real.log (1 - x) / x) := by
  have habs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  convert (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const x using 1
  funext n
  simp only [term, pow_succ]
  field_simp [hx.1.ne']

private theorem term_integral {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (∫ x in Ioo (0 : ℝ) z, term n x) = z ^ (n + 1) / (n + 1 : ℝ) ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz]
  simp [term, integral_pow, div_div, pow_two]

private theorem basel_succ :
    HasSum (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

/-- The series is the logarithmic kernel's interval integral, including at one. -/
theorem dilog_eq_integral {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    dilog z = ∫ x in (0 : ℝ)..z, -Real.log (1 - x) / x := by
  let μ := volume.restrict (Ioo (0 : ℝ) z)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) z := ae_restrict_mem measurableSet_Ioo
  have hi (n : ℕ) : Integrable (term n) μ := by
    have hc : Continuous (term n) := by unfold term; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnorm (n : ℕ) : (∫ x, ‖term n x‖ ∂μ) = ∫ x, term n x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with x hx
    exact Real.norm_of_nonneg (div_nonneg (pow_nonneg hx.1.le _) (by positivity))
  have hs : Summable (fun n => ∫ x, ‖term n x‖ ∂μ) := by
    simp_rw [hnorm]
    dsimp only [μ]
    simp_rw [term_integral hz₀]
    refine basel_succ.summable.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    exact div_le_div_of_nonneg_right (pow_le_one₀ hz₀ hz₁) (by positivity)
  have hk : ∀ᵐ x ∂μ, (∑' n, term n x) = -Real.log (1 - x) / x := by
    filter_upwards [hmem] with x hx
    exact (term_hasSum ⟨hx.1, hx.2.trans_le hz₁⟩).tsum_eq
  calc
    dilog z = ∑' n, ∫ x, term n x ∂μ := by
      unfold dilog
      dsimp only [μ]
      simp_rw [term_integral hz₀]
    _ = ∫ x, (∑' n, term n x) ∂μ := integral_tsum_of_summable_integral_norm hi hs
    _ = ∫ x, -Real.log (1 - x) / x ∂μ := integral_congr_ae hk
    _ = ∫ x in (0 : ℝ)..z, -Real.log (1 - x) / x := by
      rw [intervalIntegral.integral_of_le hz₀, integral_Ioc_eq_integral_Ioo]

theorem dilog_one : dilog 1 = Real.pi ^ 2 / 6 := by
  simpa [dilog] using basel_succ.tsum_eq

theorem integral_neg_log_one_sub_div :
    (∫ x in (0 : ℝ)..1, -Real.log (1 - x) / x) = Real.pi ^ 2 / 6 := by
  rw [← dilog_eq_integral zero_le_one le_rfl, dilog_one]

theorem intervalIntegrable_neg_log_one_sub_div :
    IntervalIntegrable (fun x : ℝ => -Real.log (1 - x) / x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn]
  apply Integrable.of_integral_ne_zero
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_neg_log_one_sub_div]
  positivity

/-- The reflected form, under the substitution `x ↦ 1 − x`. -/
theorem integral_neg_log_div_one_sub :
    (∫ x in (0 : ℝ)..1, -Real.log x / (1 - x)) = Real.pi ^ 2 / 6 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun x => -Real.log (1 - x) / x) 1
  simpa only [sub_sub_cancel, sub_self, sub_zero, integral_neg_log_one_sub_div] using h

/-- Angular factor of the two external soft-photon legs in the parent
rest frame, with daughter speed `β` and photon angle cosine `x`. -/
def softAngularKernel (β x : ℝ) : ℝ :=
  2 / (1 - β * x) - 1 - (1 - β ^ 2) / (1 - β * x) ^ 2

/-- The soft angular average at nonzero daughter mass. This fixes the
angular factor multiplying the soft radial integral. -/
theorem softAngular_average {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, softAngularKernel β x) =
      Real.log ((1 + β) / (1 - β)) / β - 2 := by
  let F := fun x : ℝ => -(2 / β) * Real.log (1 - β * x) - x -
    ((1 - β ^ 2) / β) / (1 - β * x)
  have hn (x : ℝ) (hx : x ∈ uIcc (-1 : ℝ) 1) : 1 - β * x ≠ 0 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact (show 0 < 1 - β * x by nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hx.2)]).ne'
  have hderiv (x : ℝ) (hx : x ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt F (softAngularKernel β x) x := by
    have hd : HasDerivAt (fun t : ℝ => 1 - β * t) (-β) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul β) using 1 <;>
        first | rfl | simp
    have hl := (Real.hasDerivAt_log (hn x hx)).comp x hd
    have hq := (hasDerivAt_const x ((1 - β ^ 2) / β)).div hd (hn x hx)
    convert ((hl.const_mul (-(2 / β))).sub (hasDerivAt_id x)).sub hq using 1
    · rfl
    · unfold softAngularKernel
      field_simp [hβ.ne', hn x hx]
      ring
  have hd : ContinuousOn (fun x : ℝ => 1 - β * x) (uIcc (-1) 1) := by fun_prop
  have hi : IntervalIntegrable (softAngularKernel β) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_const.div hd hn).sub continuousOn_const).sub
      (continuousOn_const.div (hd.pow 2) (fun x hx => pow_ne_zero 2 (hn x hx)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  have hp : (1 + β) ≠ 0 := by linarith
  have hm : (1 - β) ≠ 0 := by linarith
  have hrat : ((1 - β ^ 2) / β) / (1 + β) -
      ((1 - β ^ 2) / β) / (1 - β) = -2 := by
    field_simp [hβ.ne', hp, hm]
    ring
  rw [Real.log_div hp hm]
  dsimp only [F]
  simp only [mul_one, mul_neg_one, sub_neg_eq_add]
  linear_combination hrat / 2

/-! ## Regulated self-energy piece of the F1 rebuild

These scalar kernels transcribe `virtual` in `tools/radiative_f1_from_integrands.py`
(parent mass one, Feynman gauge, photon mass `lam`). They are definitions of the
numerical tool's continuum integrands, not a derivation of their physical use from E8.
The tool's muon kernel includes the finite local term `2 (1-x)`; the electron
self-energy is `log(lam^2) + 1/2`. The virtual correction uses half the sum of the
two self-energies. Only the muon piece is integrated here.

At every positive regulator the muon denominator is positive on the closed
parameter interval, and the kernel is continuous and integrable. Its local
term contributes exactly one. This does NOT establish photon-mass cancellation:
the vertex trace, the real-photon trace and measure, their inclusive sum, the
`lam -> 0` limit and its equality to `RadiativeFactor.F1` remain open. In
particular no separate limit of the divergent pieces is asserted and no
uncertified quadrature error is promoted to a bound.
-/

/-- Photon-mass-regulated denominator in the tool's muon self-energy. -/
def muonSelfEnergyDenominator (lam x : ℝ) : ℝ := x ^ 2 + (1 - x) * lam ^ 2

/-- The exact muon self-energy integrand used by the numerical rebuild. -/
def muonSelfEnergyKernel (lam x : ℝ) : ℝ :=
  2 * (1 - x) * Real.log (muonSelfEnergyDenominator lam x) + 2 * (1 - x) +
    2 * (2 * (1 - x) - 4) * (x ^ 2 - x) / muonSelfEnergyDenominator lam x

/-- Regulated muon self-energy, before combining it with the other diagrams. -/
def muonSelfEnergy (lam : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, muonSelfEnergyKernel lam x

/-- No pole occurs on the muon Feynman-parameter interval at positive photon mass. -/
theorem muonSelfEnergyDenominator_pos {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < muonSelfEnergyDenominator lam x := by
  unfold muonSelfEnergyDenominator
  by_cases h : x = 0
  · subst x
    simpa using sq_pos_of_pos hlam
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hxpos)
      (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg lam))

/-- The tool's numerator can be written without a subtraction of two negative factors. -/
theorem muonSelfEnergyKernel_eq (lam x : ℝ) :
    muonSelfEnergyKernel lam x =
      2 * (1 - x) * Real.log (muonSelfEnergyDenominator lam x) + 2 * (1 - x) +
        4 * x * (1 - x) * (1 + x) / muonSelfEnergyDenominator lam x := by
  unfold muonSelfEnergyKernel
  ring

/-- Positive regulator makes the full muon self-energy integrand continuous. -/
theorem muonSelfEnergyKernel_continuousOn {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (muonSelfEnergyKernel lam) (Icc 0 1) := by
  have hd : ContinuousOn (muonSelfEnergyDenominator lam) (Icc 0 1) := by
    unfold muonSelfEnergyDenominator
    fun_prop
  have hn : ∀ x ∈ Icc (0 : ℝ) 1, muonSelfEnergyDenominator lam x ≠ 0 :=
    fun x hx => (muonSelfEnergyDenominator_pos hlam hx).ne'
  have hc : ContinuousOn (fun x : ℝ => 2 * (1 - x)) (Icc 0 1) := by fun_prop
  have hr : ContinuousOn (fun x : ℝ => 2 * (2 * (1 - x) - 4) * (x ^ 2 - x))
      (Icc 0 1) := by fun_prop
  exact ((hc.mul (hd.log hn)).add hc).add (hr.div hd hn)

/-- The regulated self-energy is an actual interval-integrable kernel. -/
theorem muonSelfEnergyKernel_intervalIntegrable {lam : ℝ} (hlam : 0 < lam) :
    IntervalIntegrable (muonSelfEnergyKernel lam) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le zero_le_one] using muonSelfEnergyKernel_continuousOn hlam

/-- Exact contribution of the muon self-energy's finite local term. -/
theorem muonSelfEnergy_local_integral :
    (∫ x in (0 : ℝ)..1, 2 * (1 - x)) = 1 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 * (1 - x)) x := by
    intro x _
    convert ((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_pow 2 x) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun x : ℝ => 2 * (1 - x))).intervalIntegrable 0 1)]
  norm_num

end PMElementaryParticlesDecay.RadiativeIntegrals
