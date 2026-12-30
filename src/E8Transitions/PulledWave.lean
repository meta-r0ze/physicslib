import E8Transitions.HowFast
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# How much higher is a wave at a charge that pulls it?

A free wave of the momentum `p` has one height everywhere. If a charge pulls it, the wave is higher at the place of the charge. An open state gives its products off at this place, so the height sets how fast it goes (`HowFast`).

**The wave** (`wave`). Let the pull go as one over the distance. Then the wave with no turn around the charge, times the distance `r`, follows `y'' + (p² + 2ηp/r) y = 0`. `η` is the strength of the pull at this momentum. There is such a wave with
* `y = 0` at the charge, with the slope `p √F`,
* the size `1` far away: there it is `sin(p r + η log(2 p r) + σ)`.

A free wave is `sin(p r)`, with the slope `p`. **So at the charge the square of the wave is `F` times that of a free one**, and

`F = 2πη/(1 − exp(−2πη))` (`height`).

Nothing is put in but the pull. The proof writes the wave as one sum over `s` from `0` to `1`. At the charge the sum is a product of two Γ, and far away only the two ends count.

**Limits.** This is the wave for one charge at one place that does not move, and for a pull of `1/r` down to the charge. The square of the pull is left out, and the spin.
-/

noncomputable section
namespace E8Transitions.PulledWave
open Filter Topology MeasureTheory Complex HowFast

/-! ## Turns -/

/-- A turn that goes with the logarithm. -/
def twist (κ s : ℝ) : ℂ := Complex.exp (((κ * Real.log s : ℝ) : ℂ) * I)

theorem twist_norm (κ s : ℝ) : ‖twist κ s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem twist_conj (κ s : ℝ) : (starRingEnd ℂ) (twist κ s) = twist (-κ) s := by
  rw [twist, twist, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]; congr 1; push_cast; ring

theorem twist_measurable (κ : ℝ) : Measurable (twist κ) := by unfold twist; fun_prop

theorem twist_deriv (κ : ℝ) {s : ℝ} (hs : s ≠ 0) : HasDerivAt (twist κ) (twist κ s * (κ / s * I)) s := by
  have a : HasDerivAt (fun s : ℝ => ((κ * Real.log s : ℝ) : ℂ) * I) (((κ * s⁻¹ : ℝ) : ℂ) * I) s := (((Real.hasDerivAt_log hs).const_mul κ).ofReal_comp).mul_const I
  exact a.cexp.congr_deriv (by rw [twist]; push_cast; ring)

theorem twist_deriv' (κ : ℝ) {s : ℝ} (hs : 1 - s ≠ 0) : HasDerivAt (fun s => twist κ (1 - s)) (-(twist κ (1 - s) * (κ / (1 - s) * I))) s := by
  have := (twist_deriv κ hs).scomp s ((hasDerivAt_id s).const_sub 1)
  exact this.congr_deriv (by rw [neg_smul, one_smul]; push_cast; ring)

theorem twist_continuousAt (κ : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (twist κ) s := (twist_deriv κ hs).continuousAt

/-- The weight of the sum. -/
def weight (κ s : ℝ) : ℂ := twist κ s * twist (-κ) (1 - s)

theorem weight_norm (κ s : ℝ) : ‖weight κ s‖ = 1 := by rw [weight, norm_mul, twist_norm, twist_norm, one_mul]
theorem weight_measurable (κ : ℝ) : Measurable (weight κ) := (twist_measurable κ).mul ((twist_measurable (-κ)).comp (measurable_const.sub measurable_id))

theorem weight_deriv (κ : ℝ) {s : ℝ} (h0 : s ≠ 0) (h1 : 1 - s ≠ 0) : HasDerivAt (weight κ) (weight κ s * (κ / s * I + κ / (1 - s) * I)) s :=
  ((twist_deriv κ h0).mul (twist_deriv' (-κ) h1)).congr_deriv (by rw [weight]; push_cast; ring)

/-! ## The wave as a sum -/

section sum
variable (p κ : ℝ)

/-- One term. -/
def term (r s : ℝ) : ℂ := Complex.exp (((p * r * (1 - 2 * s) : ℝ) : ℂ) * I) * weight κ s

theorem term_norm (r s : ℝ) : ‖term p κ r s‖ = 1 := by rw [term, norm_mul, Complex.norm_exp_ofReal_mul_I, weight_norm, one_mul]
theorem term_measurable (r : ℝ) : Measurable (term p κ r) := (by fun_prop : Measurable fun s : ℝ => Complex.exp (((p * r * (1 - 2 * s) : ℝ) : ℂ) * I)).mul (weight_measurable κ)

/-- The sum with a factor `c`. -/
def sumOf (c : ℝ → ℂ) (r : ℝ) : ℂ := ∫ s in (0 : ℝ)..1, c s * term p κ r s

theorem sums {c : ℝ → ℂ} (cc : Continuous c) (r : ℝ) : IntervalIntegrable (fun s => c s * term p κ r s) volume 0 1 := by
  refine (cc.norm.intervalIntegrable 0 1).mono_fun (cc.measurable.mul (term_measurable p κ r)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  change ‖c s * term p κ r s‖ ≤ ‖‖c s‖‖
  rw [norm_mul, term_norm, mul_one, norm_norm]

theorem sum_deriv {c : ℝ → ℂ} (cc : Continuous c) (r : ℝ) : HasDerivAt (sumOf p κ c) (sumOf p κ (fun s => c s * ((p * (1 - 2 * s) : ℝ) * I)) r) r := by
  have cc' : Continuous fun s : ℝ => c s * (((p * (1 - 2 * s) : ℝ) : ℂ) * I) := by fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := Set.univ) (bound := fun s => ‖c s * (((p * (1 - 2 * s) : ℝ) : ℂ) * I)‖) (F' := fun r s => c s * (((p * (1 - 2 * s) : ℝ) : ℂ) * I) * term p κ r s) univ_mem
    (.of_forall fun r => (cc.measurable.mul (term_measurable p κ r)).aestronglyMeasurable) (sums p κ cc r) (cc'.measurable.mul (term_measurable p κ r)).aestronglyMeasurable
    (ae_of_all _ fun s _ r _ => by rw [norm_mul, term_norm, mul_one]) (cc'.norm.intervalIntegrable _ _) (ae_of_all _ fun s _ r _ => ?_)).2
  have a : HasDerivAt (fun r : ℝ => ((p * r * (1 - 2 * s) : ℝ) : ℂ) * I) (((p * (1 - 2 * s) : ℝ) : ℂ) * I) r := by
    have : HasDerivAt (fun r : ℝ => p * r * (1 - 2 * s)) (p * (1 - 2 * s)) r := by simpa using ((hasDerivAt_id r).const_mul p).mul_const (1 - 2 * s)
    exact this.ofReal_comp.mul_const I
  exact ((a.cexp.mul_const (weight κ s)).const_mul (c s)).congr_deriv (by rw [term]; ring)

theorem ends_quiet : Continuous fun s : ℝ => ((s * (1 - s) : ℝ) : ℂ) * weight κ s := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases h : s = 0 ∨ 1 - s = 0
  · have z : ((s * (1 - s) : ℝ) : ℂ) * weight κ s = 0 := by rcases h with h | h <;> simp [h]
    rw [ContinuousAt, z]
    refine squeeze_zero_norm (a := fun s : ℝ => |s * (1 - s)|) (fun s => by rw [norm_mul, weight_norm, mul_one, norm_real, Real.norm_eq_abs]) ?_
    have : Tendsto (fun s : ℝ => |s * (1 - s)|) (𝓝 s) (𝓝 |s * (1 - s)|) := Continuous.tendsto (by fun_prop) s
    rwa [show |s * (1 - s)| = 0 by rcases h with h | h <;> simp [h]] at this
  · push Not at h
    exact (Continuous.continuousAt (by fun_prop)).mul (weight_deriv κ h.1 h.2).continuousAt

/-- What a step in `s` adds up to is zero, since both ends are quiet. -/
theorem balance (r : ℝ) : ∫ s in (0 : ℝ)..1, ((4 * p ^ 2 * r * (s * (1 - s)) - 2 * p * κ : ℝ) + 2 * p * (1 - 2 * s) * I) * term p κ r s = 0 := by
  let K : ℝ → ℂ := fun s => 2 * p * I * (Complex.exp (((p * r * (1 - 2 * s) : ℝ) : ℂ) * I) * (((s * (1 - s) : ℝ) : ℂ) * weight κ s))
  have cK : Continuous K := by
    have := ends_quiet κ
    fun_prop
  have d : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt K (((4 * p ^ 2 * r * (s * (1 - s)) - 2 * p * κ : ℝ) + 2 * p * (1 - 2 * s) * I) * term p κ r s) s := fun s hs => by
    have h0 : s ≠ 0 := hs.1.ne'
    have h1 : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
    have a : HasDerivAt (fun s : ℝ => ((p * r * (1 - 2 * s) : ℝ) : ℂ) * I) (((p * r * (-2) : ℝ) : ℂ) * I) s := by
      have : HasDerivAt (fun s : ℝ => p * r * (1 - 2 * s)) (p * r * (-2)) s := by simpa using (((hasDerivAt_id s).const_mul 2).const_sub 1).const_mul (p * r)
      exact this.ofReal_comp.mul_const I
    have b : HasDerivAt (fun s : ℝ => ((s * (1 - s) : ℝ) : ℂ)) ((1 - 2 * s : ℝ) : ℂ) s := by
      have : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * s) s := ((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)).congr_deriv (by simp only [id]; ring)
      exact this.ofReal_comp
    have w : HasDerivAt (fun s : ℝ => ((s * (1 - s) : ℝ) : ℂ) * weight κ s) (((1 - 2 * s : ℝ) + κ * I) * weight κ s) s := by
      refine (b.mul (weight_deriv κ h0 h1)).congr_deriv ?_
      have n0 : (s : ℂ) ≠ 0 := by exact_mod_cast h0
      have n1 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast h1
      push_cast
      field_simp
      ring
    refine ((a.cexp.mul w).const_mul (2 * p * I)).congr_deriv ?_
    rw [term]
    push_cast
    linear_combination (Complex.exp (p * r * (1 - 2 * s) * I) * weight κ s * (-4 * p ^ 2 * r * (s * (1 - s)) + 2 * p * κ)) * I_sq
  have int : IntervalIntegrable (fun s : ℝ => ((4 * p ^ 2 * r * (s * (1 - s)) - 2 * p * κ : ℝ) + 2 * p * (1 - 2 * s) * I) * term p κ r s) volume 0 1 := sums p κ (by fun_prop) r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cK.continuousOn d int]
  simp [K]

/-- The wave times the distance. -/
def raw (r : ℝ) : ℂ := r * sumOf p κ (fun _ => 1) r

theorem raw_deriv (r : ℝ) : HasDerivAt (raw p κ) (sumOf p κ (fun _ => 1) r + r * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I)) r) r :=
  (ofRealCLM.hasDerivAt.mul (sum_deriv p κ continuous_const r)).congr_deriv (by simp)

theorem raw_deriv2 (r : ℝ) : HasDerivAt (fun r : ℝ => sumOf p κ (fun _ => 1) r + r * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I)) r)
    (2 * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I)) r + r * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I) * ((p * (1 - 2 * s) : ℝ) * I)) r) r :=
  ((sum_deriv p κ continuous_const r).add (ofRealCLM.hasDerivAt.mul (sum_deriv p κ (by fun_prop) r))).congr_deriv (by simp; ring)

/-- **It follows the law of the pulled wave.** -/
theorem raw_law {r : ℝ} (hr : r ≠ 0) : 2 * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I)) r + r * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I) * ((p * (1 - 2 * s) : ℝ) * I)) r =
    -((p ^ 2 - 2 * κ * p / r : ℝ) : ℂ) * raw p κ r := by
  have n : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have b := balance p κ r
  have split : ∀ s : ℝ, ((4 * p ^ 2 * r * (s * (1 - s)) - 2 * p * κ : ℝ) + 2 * p * (1 - 2 * s) * I) * term p κ r s = 2 * (1 * ((p * (1 - 2 * s) : ℝ) * I) * term p κ r s) + (r * (1 * ((p * (1 - 2 * s) : ℝ) * I) * ((p * (1 - 2 * s) : ℝ) * I) * term p κ r s) + ((p ^ 2 * r - 2 * κ * p : ℝ) : ℂ) * (1 * term p κ r s)) := fun s => by
    push_cast; linear_combination (-(r * (p * (1 - 2 * s)) ^ 2 * term p κ r s : ℂ)) * I_sq
  simp only [split] at b
  have i1 := sums p κ (c := fun s : ℝ => 1 * (((p * (1 - 2 * s) : ℝ) : ℂ) * I)) (by fun_prop) r
  have i2 := sums p κ (c := fun s : ℝ => 1 * (((p * (1 - 2 * s) : ℝ) : ℂ) * I) * (((p * (1 - 2 * s) : ℝ) : ℂ) * I)) (by fun_prop) r
  have i3 := sums p κ (c := fun _ : ℝ => (1 : ℂ)) continuous_const r
  rw [intervalIntegral.integral_add (i1.const_mul 2) ((i2.const_mul _).add (i3.const_mul _)), intervalIntegral.integral_add (i2.const_mul _) (i3.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at b
  simp only [raw, sumOf]
  generalize (∫ s in (0 : ℝ)..1, 1 * (((p * (1 - 2 * s) : ℝ) : ℂ) * I) * term p κ r s) = A₁ at b ⊢
  generalize (∫ s in (0 : ℝ)..1, 1 * (((p * (1 - 2 * s) : ℝ) : ℂ) * I) * (((p * (1 - 2 * s) : ℝ) : ℂ) * I) * term p κ r s) = A₂ at b ⊢
  generalize (∫ s in (0 : ℝ)..1, 1 * term p κ r s) = A₃ at b ⊢
  push_cast at b ⊢
  field_simp
  linear_combination b
end sum

/-! ## At the charge -/

/-- The size of the sum far away. -/
def big (κ : ℝ) : ℂ := Complex.Gamma (1 + κ * I)

theorem big_ne (κ : ℝ) : big κ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp)

/-- **At the charge the sum is a product of two Γ.** -/
theorem at_charge (p κ : ℝ) : sumOf p κ (fun _ => 1) 0 = ((‖big κ‖ ^ 2 : ℝ) : ℂ) := by
  have b := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 + κ * I) (t := 1 - κ * I) (by simp) (by simp)
  rw [show (1 + κ * I + (1 - κ * I) : ℂ) = 1 + 1 by ring, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one, one_mul] at b
  have c : Complex.Gamma (1 - κ * I) = (starRingEnd ℂ) (big κ) := by
    rw [big, ← Complex.Gamma_conj, map_add, map_mul, map_one, conj_ofReal, conj_I]; congr 1; ring
  rw [c, ← big, Complex.mul_conj, Complex.normSq_eq_norm_sq] at b
  rw [b, sumOf, Complex.betaIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  have ne : ∀ᵐ s : ℝ, s ≠ 1 := Measure.ae_ne volume 1
  filter_upwards [ne] with s h1 hs
  rw [Set.uIoc_of_le zero_le_one] at hs
  have p0 : 0 < s := hs.1
  have p1 : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs.2 h1)
  have e1 : (s : ℂ) ^ (1 + κ * I - 1) = twist κ s := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p0.ne'), ← Complex.ofReal_log p0.le, twist]; congr 1; push_cast; ring
  have e2 : (1 - s : ℂ) ^ (1 - κ * I - 1) = twist (-κ) (1 - s) := by
    rw [show (1 - s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring, Complex.cpow_def_of_ne_zero (by exact_mod_cast p1.ne'), ← Complex.ofReal_log p1.le, twist]; congr 1; push_cast; ring
  rw [e1, e2, term, weight]; simp

/-- The square of its size. -/
theorem big_square {κ : ℝ} (hκ : κ ≠ 0) : ‖big κ‖ ^ 2 = Real.pi * κ / Real.sinh (Real.pi * κ) := by
  have k : (κ * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hκ) I_ne_zero
  have a := Complex.Gamma_add_one (κ * I) k
  have b := Complex.Gamma_mul_Gamma_one_sub (κ * I)
  have c : Complex.Gamma (1 - κ * I) = (starRingEnd ℂ) (big κ) := by
    rw [big, ← Complex.Gamma_conj, map_add, map_mul, map_one, conj_ofReal, conj_I]; congr 1; ring
  have s : Complex.sin (Real.pi * (κ * I)) = ((Real.sinh (Real.pi * κ) : ℝ) : ℂ) * I := by rw [← mul_assoc, Complex.sin_mul_I]; push_cast; rfl
  have sn : ((Real.sinh (Real.pi * κ) : ℝ) : ℂ) ≠ 0 := by
    have : Real.sinh (Real.pi * κ) ≠ 0 := fun h => mul_ne_zero Real.pi_ne_zero hκ (Real.sinh_eq_zero.1 h)
    exact_mod_cast this
  have e : (((‖big κ‖ ^ 2 : ℝ)) : ℂ) = ((Real.pi * κ / Real.sinh (Real.pi * κ) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← c, big, add_comm (1 : ℂ), a, mul_assoc, b, s]
    push_cast at sn ⊢
    field_simp
  exact_mod_cast e

/-! ## Far away -/

/-- Near an end the weight is the turn of this end alone. -/
theorem near_end (κ : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ‖twist κ (1 - s) - Real.exp (-s)‖ ≤ (2 * |κ| + 4) * s := by
  have e1 : |1 - Real.exp (-s)| ≤ s := by
    rw [abs_of_nonneg (by have := Real.exp_le_one_iff.2 (neg_nonpos.2 h0.le); linarith)]
    have := Real.add_one_le_exp (-s); linarith
  rcases le_total s (1 / 2) with h | h
  · have l : |Real.log (1 - s)| ≤ 2 * s := by
      have p1 : 0 < 1 - s := by linarith
      rw [abs_of_nonpos (Real.log_nonpos p1.le (by linarith))]
      have a := Real.one_sub_inv_le_log_of_pos p1
      have b : (1 - s)⁻¹ ≤ 1 + 2 * s := by rw [inv_le_iff_one_le_mul₀ p1]; nlinarith
      linarith
    have t : ‖twist κ (1 - s) - 1‖ ≤ |κ| * (2 * s) := by
      rw [twist, mul_comm]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left l (abs_nonneg _)
    calc _ = ‖(twist κ (1 - s) - 1) + ((1 - Real.exp (-s) : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
      _ ≤ |κ| * (2 * s) + s := (norm_add_le _ _).trans (add_le_add t (by rw [norm_real, Real.norm_eq_abs]; exact e1))
      _ ≤ _ := by nlinarith [abs_nonneg κ]
  · have : ‖twist κ (1 - s) - Real.exp (-s)‖ ≤ 1 + 1 := (norm_sub_le _ _).trans (add_le_add (twist_norm _ _).le (by rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.2 (by linarith)))
    nlinarith [abs_nonneg κ, mul_nonneg (abs_nonneg κ) h0.le]

/-- The turn of one end, that fades. -/
def one (κ s : ℝ) : ℂ := twist κ s * Real.exp (-s)

theorem one_deriv (κ : ℝ) {s : ℝ} (hs : s ≠ 0) : HasDerivAt (one κ) (one κ s * (κ / s * I - 1)) s := by
  have e : HasDerivAt (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ)) ((-Real.exp (-s) : ℝ) : ℂ) s := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s) |>.congr_deriv (by ring)).ofReal_comp
  exact ((twist_deriv κ hs).mul e).congr_deriv (by rw [one]; push_cast; ring)

theorem one_measurable (κ : ℝ) : Measurable (one κ) := (twist_measurable κ).mul (by fun_prop)

theorem one_norm (κ s : ℝ) : ‖one κ s‖ = Real.exp (-s) := by rw [one, norm_mul, twist_norm, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The weight less the two ends. -/
def rest (κ s : ℝ) : ℂ := weight κ s - one κ s - one (-κ) (1 - s)

def restSlope (κ s : ℝ) : ℂ := κ / s * I * (weight κ s - one κ s) + κ / (1 - s) * I * (weight κ s - one (-κ) (1 - s)) + one κ s - one (-κ) (1 - s)

theorem rest_deriv (κ : ℝ) {s : ℝ} (h0 : s ≠ 0) (h1 : 1 - s ≠ 0) : HasDerivAt (rest κ) (restSlope κ s) s := by
  have b := (one_deriv (-κ) h1).scomp s ((hasDerivAt_id s).const_sub 1)
  exact (((weight_deriv κ h0 h1).sub (one_deriv κ h0)).sub b).congr_deriv (by rw [restSlope, neg_smul, one_smul]; push_cast; ring)

theorem near0 (κ : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ‖weight κ s - one κ s‖ ≤ (2 * |κ| + 4) * s := by
  rw [weight, one, ← mul_sub, norm_mul, twist_norm, one_mul]; simpa using near_end (-κ) h0 h1

theorem near1 (κ : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ‖weight κ s - one (-κ) (1 - s)‖ ≤ (2 * |κ| + 4) * (1 - s) := by
  rw [weight, one, mul_comm (twist κ s), ← mul_sub, norm_mul, twist_norm, one_mul]
  simpa using near_end κ (s := 1 - s) (by linarith) (by linarith)

theorem restSlope_small (κ : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ‖restSlope κ s‖ ≤ 2 * |κ| * (2 * |κ| + 4) + 2 := by
  have p1 : 0 < 1 - s := by linarith
  have a : ‖(κ / s * I * (weight κ s - one κ s) : ℂ)‖ ≤ |κ| * (2 * |κ| + 4) := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
    calc _ ≤ |κ| / s * ((2 * |κ| + 4) * s) := by gcongr; exact near0 κ h0 h1
      _ = _ := by field_simp
  have b : ‖(κ / (1 - s) * I * (weight κ s - one (-κ) (1 - s)) : ℂ)‖ ≤ |κ| * (2 * |κ| + 4) := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_div, norm_real, Real.norm_eq_abs, show (1 - s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg p1.le]
    calc _ ≤ |κ| / (1 - s) * ((2 * |κ| + 4) * (1 - s)) := by gcongr; exact near1 κ h0 h1
      _ = _ := by field_simp
  have c : ‖one κ s‖ ≤ 1 := by rw [one_norm]; exact Real.exp_le_one_iff.2 (by linarith)
  have d : ‖one (-κ) (1 - s)‖ ≤ 1 := by rw [one_norm]; exact Real.exp_le_one_iff.2 (by linarith)
  calc _ ≤ |κ| * (2 * |κ| + 4) + |κ| * (2 * |κ| + 4) + 1 + 1 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a b)) c)) d)
    _ = _ := by ring

theorem restSlope_measurable (κ : ℝ) : Measurable (restSlope κ) := by
  have a := weight_measurable κ
  have b := one_measurable κ
  have c : Measurable fun s : ℝ => one (-κ) (1 - s) := (one_measurable (-κ)).comp (measurable_const.sub measurable_id)
  unfold restSlope; fun_prop

/-- The turn at the wait `r`. -/
def ph (r s : ℝ) : ℂ := Complex.exp (-(s * r) * I)

theorem ph_norm (r s : ℝ) : ‖ph r s‖ = 1 := by rw [ph, show -((s : ℂ) * r) * I = ((-(s * r) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
theorem ph_measurable (r : ℝ) : Measurable (ph r) := by unfold ph; fun_prop
theorem ph_deriv (r s : ℝ) : HasDerivAt (ph r) (ph r s * (-r * I)) s := by
  have a : HasDerivAt (fun s : ℝ => -((s : ℂ) * r) * I) (-(1 * r) * I) s := (ofRealCLM.hasDerivAt.mul_const (r : ℂ)).neg.mul_const I
  exact a.cexp.congr_deriv (by rw [ph]; ring)

/-- One end alone. -/
def half (κ r : ℝ) : ℂ := ∫ s in Set.Ioi (0 : ℝ), ph r s * one κ s

theorem exp_sums (n : ℕ) (a : ℝ) (ha : 0 ≤ a) : IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-s)) (Set.Ioi a) := by
  have g := Real.GammaIntegral_convergent (s := n + 1) (by positivity)
  refine (g.mono_set (Set.Ioi_subset_Ioi ha)).congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]; ring

theorem fine_sums {f : ℝ → ℂ} (mf : Measurable f) {a : ℝ} (ha : 0 ≤ a) {C : ℝ} (n : ℕ) (le : ∀ s, a < s → ‖f s‖ ≤ C * (s ^ n * Real.exp (-s))) (r : ℝ) : IntegrableOn (fun s => ph r s * f s) (Set.Ioi a) := by
  refine Integrable.mono' ((exp_sums n a ha).const_mul C) ((ph_measurable r).mul mf).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
  rw [norm_mul, ph_norm, one_mul]; exact le s hs

/-- One end follows a law in the wait. -/
theorem half_deriv (κ r : ℝ) : HasDerivAt (half κ) (-I * ((1 + κ * I) / (1 + r * I)) * half κ r) r := by
  have m := one_measurable κ
  have m1 : Measurable fun s : ℝ => (s : ℂ) * one κ s := by fun_prop
  have b0 : ∀ s : ℝ, 0 < s → ‖one κ s‖ ≤ 1 * (s ^ 0 * Real.exp (-s)) := fun s _ => by rw [one_norm]; simp
  have b1 : ∀ s : ℝ, 0 < s → ‖(s : ℂ) * one κ s‖ ≤ 1 * (s ^ 1 * Real.exp (-s)) := fun s hs => by rw [norm_mul, one_norm, norm_real, Real.norm_of_nonneg hs.le]; simp
  have i0 := fine_sums m le_rfl 0 b0
  have i1 := fine_sums m1 le_rfl 1 b1
  -- the slope in the wait
  have d : HasDerivAt (half κ) (∫ s in Set.Ioi (0 : ℝ), ph r s * ((s : ℂ) * one κ s) * (-I)) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := Set.univ) (bound := fun s : ℝ => 1 * (s ^ 1 * Real.exp (-s))) (F := fun r s => ph r s * one κ s) (F' := fun r s => ph r s * ((s : ℂ) * one κ s) * (-I)) univ_mem
      (.of_forall fun r => ((ph_measurable r).mul m).aestronglyMeasurable) (i0 r) (((ph_measurable r).mul m1).mul_const _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs r _ => by rw [norm_mul, norm_mul, ph_norm, norm_neg, norm_I, one_mul, mul_one]; exact b1 s hs)) ((exp_sums 1 0 le_rfl).const_mul 1) (ae_of_all _ fun s r _ => ?_)).2
    have a : HasDerivAt (fun r : ℝ => -((s : ℂ) * r) * I) (-((s : ℂ) * 1) * I) r := (ofRealCLM.hasDerivAt.const_mul (s : ℂ)).neg.mul_const I
    exact (a.cexp.mul_const (one κ s)).congr_deriv (by rw [ph]; ring)
  -- one step in `s` adds up to zero
  have z : ∫ s in Set.Ioi (0 : ℝ), ((1 + κ * I) * (ph r s * one κ s) - (1 + r * I) * (ph r s * ((s : ℂ) * one κ s))) = 0 := by
    let f : ℝ → ℂ := fun s => (s : ℂ) * (ph r s * one κ s)
    have fn : ∀ s : ℝ, 0 ≤ s → ‖f s‖ = s * Real.exp (-s) := fun s hs => by simp only [f]; rw [norm_mul, norm_mul, ph_norm, one_norm, one_mul, norm_real, Real.norm_of_nonneg hs]
    have c0 : ContinuousWithinAt f (Set.Ici 0) 0 := by
      have f0 : f 0 = 0 := by simp [f]
      rw [ContinuousWithinAt, f0, tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun s : ℝ => s * Real.exp (-s)) (𝓝[≥] 0) (𝓝 (0 * Real.exp (-0))) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (fn s hs).symm
    have far : Tendsto f atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [fn s hs, pow_one]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := f) (f' := fun s => (1 + κ * I) * (ph r s * one κ s) - (1 + r * I) * (ph r s * ((s : ℂ) * one κ s))) c0 (fun s hs => ?_) (((i0 r).const_mul _).sub ((i1 r).const_mul _)) far
    · rw [h]; simp [f]
    · have n : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs : s ≠ 0)
      refine (ofRealCLM.hasDerivAt.mul ((ph_deriv r s).mul (one_deriv κ (ne_of_gt hs)))).congr_deriv ?_
      simp only [ofRealCLM_apply, ofReal_one, Pi.mul_apply]
      field_simp
      ring
  rw [integral_sub ((i0 r).const_mul _) ((i1 r).const_mul _), integral_const_mul, integral_const_mul] at z
  have n : (1 + r * I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  refine d.congr_deriv ?_
  rw [integral_mul_const]
  change _ = -I * ((1 + κ * I) / (1 + r * I)) * ∫ s in Set.Ioi (0 : ℝ), ph r s * one κ s
  have q : (1 + κ * I) / (1 + r * I) * ∫ s in Set.Ioi (0 : ℝ), ph r s * one κ s = ∫ s in Set.Ioi (0 : ℝ), ph r s * ((s : ℂ) * one κ s) := by
    rw [div_mul_eq_mul_div, div_eq_iff n]; linear_combination z
  rw [mul_assoc, q, mul_comm]

/-- **One end alone, worked out.** -/
theorem half_is (κ r : ℝ) : half κ r = big κ * Complex.exp (-(1 + κ * I) * Complex.log (1 + r * I)) := by
  have d : ∀ r : ℝ, HasDerivAt (fun r : ℝ => half κ r * Complex.exp ((1 + κ * I) * Complex.log (1 + r * I))) 0 r := fun r => by
    have n : (1 + r * I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
    have l : HasDerivAt (fun r : ℝ => (1 + r * I : ℂ)) I r := ((ofRealCLM.hasDerivAt.mul_const I).const_add 1).congr_deriv (by simp)
    have sl : (1 + r * I : ℂ) ∈ slitPlane := Or.inl (by simp)
    refine ((half_deriv κ r).mul ((l.clog_real sl).const_mul (1 + κ * I)).cexp).congr_deriv ?_
    field_simp
    ring
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) r 0
  have h0 : half κ 0 = big κ := by
    rw [big, Complex.Gamma_eq_integral (by simp), Complex.GammaIntegral, half]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have p0 : (0 : ℝ) < s := hs
    simp only [ph, one, twist]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p0.ne'), ← Complex.ofReal_log p0.le]
    simp only [ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [mul_comm]; congr 2; push_cast; ring
  simp only [h0, ofReal_zero, zero_mul, add_zero, Complex.log_one, mul_zero, Complex.exp_zero, mul_one] at c
  rw [← c, mul_assoc, ← Complex.exp_add]
  rw [show (1 + κ * I) * Complex.log (1 + r * I) + -(1 + κ * I) * Complex.log (1 + r * I) = 0 by ring, Complex.exp_zero, mul_one]

/-- For a long wait one end goes as one over the wait, with a turn. -/
theorem half_far (κ : ℝ) : Tendsto (fun r : ℝ => r * half κ r * twist κ r) atTop (𝓝 (-I * big κ * Real.exp (κ * (Real.pi / 2)))) := by
  have lim : Tendsto (fun r : ℝ => big κ * Complex.exp (-(1 + κ * I) * Complex.log (((r⁻¹ : ℝ) : ℂ) + I))) atTop (𝓝 (big κ * Complex.exp (-(1 + κ * I) * Complex.log (((0 : ℝ) : ℂ) + I)))) := by
    have a : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) + I) atTop (𝓝 (((0 : ℝ) : ℂ) + I)) := ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).add_const I
    have b : ContinuousAt Complex.log (((0 : ℝ) : ℂ) + I) := continuousAt_clog (Or.inr (by simp))
    exact ((Complex.continuous_exp.tendsto _).comp ((b.tendsto.comp a).const_mul _)).const_mul _
  have e : big κ * Complex.exp (-(1 + κ * I) * Complex.log (((0 : ℝ) : ℂ) + I)) = -I * big κ * Real.exp (κ * (Real.pi / 2)) := by
    rw [ofReal_zero, zero_add, Complex.log_I, show -(1 + κ * I) * (Real.pi / 2 * I) = ((κ * (Real.pi / 2) : ℝ) : ℂ) + -(Real.pi / 2 * I) by push_cast; linear_combination (-(κ * (Real.pi / 2)) : ℂ) * I_sq,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, ofReal_exp]; ring
  rw [← e]
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have n : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have n2 : (((r⁻¹ : ℝ) : ℂ) + I) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  have f : (1 + r * I : ℂ) = (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) + I) := by push_cast; field_simp
  rw [half_is, f, Complex.log_ofReal_mul hr n2, twist]
  have g : (r : ℂ) = Complex.exp (Real.log r) := by rw [← ofReal_exp, Real.exp_log hr]
  have h : ∀ X Y : ℂ, (r : ℂ) * (big κ * X) * Y = big κ * (Complex.exp (Real.log r) * X * Y) := fun X Y => by rw [← g]; ring
  rw [h, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The slope of one end. -/
def oneSlope (κ s : ℝ) : ℂ := one κ s * (κ / s * I - 1)

theorem oneSlope_measurable (κ : ℝ) : Measurable (oneSlope κ) := by have := one_measurable κ; unfold oneSlope; fun_prop

theorem one_at_one (κ : ℝ) : one κ 1 = Real.exp (-1) := by simp [one, twist]

/-- **Far away only the two ends count.** The rest falls off faster than one over the wait. -/
theorem only_ends (κ : ℝ) : Tendsto (fun r : ℝ => (r : ℂ) * ((∫ s in (0 : ℝ)..1, ph r s * weight κ s) - half κ r - Complex.exp (-r * I) * (starRingEnd ℂ) (half κ r))) atTop (𝓝 0) := by
  let Q : ℝ → ℂ := fun r => ∫ s in (0 : ℝ)..1, ph r s * restSlope κ s
  let T : ℝ → ℂ := fun r => ∫ s in Set.Ioi (1 : ℝ), ph r s * one κ s
  let D : ℝ → ℂ := fun r => ∫ s in Set.Ioi (1 : ℝ), ph r s * oneSlope κ s
  have m := one_measurable κ
  have m' : Measurable fun s : ℝ => one (-κ) (1 - s) := (one_measurable (-κ)).comp (measurable_const.sub measurable_id)
  have mw := weight_measurable κ
  have mr : Measurable (rest κ) := (mw.sub m).sub m'
  -- on `[0, 1]` all is bounded
  have fin : ∀ {f : ℝ → ℂ} {C : ℝ} (r : ℝ), Measurable f → (∀ s, 0 < s → s < 1 → ‖f s‖ ≤ C) → IntervalIntegrable (fun s => ph r s * f s) volume 0 1 := fun {f C} r mf le => by
    refine (intervalIntegrable_const (c := C)).mono_fun' ((ph_measurable r).mul mf).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s h1 hs
    rw [norm_mul, ph_norm, one_mul]; exact le s hs.1 (lt_of_le_of_ne hs.2 h1)
  have one1 : ∀ (κ s : ℝ), 0 < s → ‖one κ s‖ ≤ 1 := fun κ s hs => by rw [one_norm]; exact Real.exp_le_one_iff.2 (by linarith)
  have iw := fun r => fin (f := weight κ) (C := 1) r mw fun s _ _ => (weight_norm κ s).le
  have i1 := fun r => fin (f := one κ) (C := 1) r m fun s h _ => one1 κ s h
  have i2 := fun r => fin (f := fun s => one (-κ) (1 - s)) (C := 1) r m' fun s _ h => one1 _ _ (by linarith)
  have iR := fun r => fin (f := rest κ) (C := 3) r mr fun s h0 h1 => by
    calc _ ≤ 1 + 1 + 1 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (weight_norm κ s).le (one1 κ s h0))) (one1 _ _ (by linarith)))
      _ = 3 := by norm_num
  have iS := fun r => fin (f := restSlope κ) r (restSlope_measurable κ) fun s h0 h1 => restSlope_small κ h0 h1
  have j1 : ∀ r, IntegrableOn (fun s => ph r s * one κ s) (Set.Ioi 1) := fine_sums m zero_le_one 0 (C := 1) fun s hs => by rw [one_norm]; simp
  have jD : ∀ r, IntegrableOn (fun s => ph r s * oneSlope κ s) (Set.Ioi 1) := fine_sums (oneSlope_measurable κ) zero_le_one 0 (C := |κ| + 1) fun s hs => by
    have s0 : 0 < s := zero_lt_one.trans hs
    rw [oneSlope, norm_mul, one_norm, pow_zero, one_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ (by simp))) (Real.exp_pos _).le
    rw [norm_mul, norm_I, mul_one, norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg s0.le]
    exact div_le_self (abs_nonneg _) hs.le
  -- both parts by one step in `s`
  have small : ∀ {f : ℝ → ℂ} {l : Filter ℝ} {g : ℝ → ℝ}, Tendsto g l (𝓝 0) → (∀ᶠ s in l, ‖f s‖ ≤ g s) → Tendsto f l (𝓝 0) := fun h1 h2 => squeeze_zero_norm' h2 h1
  have A : ∀ r : ℝ, (∫ s in (0 : ℝ)..1, ph r s * rest κ s) * (-r * I) + Q r = ph r 1 * (-Real.exp (-1)) - ph r 0 * (-Real.exp (-1)) := fun r => by
    have d : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => ph r s * rest κ s) (ph r s * rest κ s * (-r * I) + ph r s * restSlope κ s) s := fun s hs =>
      ((ph_deriv r s).mul (rest_deriv κ hs.1.ne' (sub_pos.2 hs.2).ne')).congr_deriv (by ring)
    have t0 : Tendsto (rest κ) (𝓝[>] 0) (𝓝 (0 - Real.exp (-1))) := by
      have a : Tendsto (fun s => weight κ s - one κ s) (𝓝[>] 0) (𝓝 0) := by
        refine small (g := fun s => (2 * |κ| + 4) * s) ?_ ?_
        · have : Tendsto (fun s : ℝ => (2 * |κ| + 4) * s) (𝓝[>] 0) (𝓝 ((2 * |κ| + 4) * 0)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
          rwa [mul_zero] at this
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using near0 κ hs.1 hs.2
      have b : ContinuousAt (fun s : ℝ => one (-κ) (1 - s)) 0 := ((one_deriv (-κ) (by norm_num : (1 : ℝ) - 0 ≠ 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)).continuousAt
      have b' : Tendsto (fun s : ℝ => one (-κ) (1 - s)) (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
        have := b.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); rwa [sub_zero, one_at_one] at this
      exact a.sub b'
    have t1 : Tendsto (rest κ) (𝓝[<] 1) (𝓝 (0 - Real.exp (-1))) := by
      have a : Tendsto (fun s => weight κ s - one (-κ) (1 - s)) (𝓝[<] 1) (𝓝 0) := by
        refine small (g := fun s => (2 * |κ| + 4) * (1 - s)) ?_ ?_
        · have : Tendsto (fun s : ℝ => (2 * |κ| + 4) * (1 - s)) (𝓝[<] 1) (𝓝 ((2 * |κ| + 4) * (1 - 1))) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
          rwa [sub_self, mul_zero] at this
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs using near1 κ hs.1 hs.2
      have b' : Tendsto (one κ) (𝓝[<] 1) (𝓝 (Real.exp (-1))) := by
        have := (one_deriv κ one_ne_zero).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)); rwa [one_at_one] at this
      exact (a.sub b').congr fun s => by rw [rest]; ring
    have cp : ∀ s, ContinuousAt (ph r) s := fun s => (ph_deriv r s).continuousAt
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one d (((iR r).mul_const _).add (iS r)) (((cp 0).tendsto.mono_left nhdsWithin_le_nhds).mul t0) (((cp 1).tendsto.mono_left nhdsWithin_le_nhds).mul t1)
    rw [intervalIntegral.integral_add ((iR r).mul_const _) (iS r), intervalIntegral.integral_mul_const] at i
    simp only [zero_sub] at i; exact i
  have B : ∀ r : ℝ, T r * (-r * I) + D r = 0 - ph r 1 * Real.exp (-1) := fun r => by
    have d : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => ph r s * one κ s) (ph r s * one κ s * (-r * I) + ph r s * oneSlope κ s) s := fun s hs =>
      ((ph_deriv r s).mul (one_deriv κ hs.ne')).congr_deriv (by rw [oneSlope]; ring)
    have far : Tendsto (fun s => ph r s * one κ s) atTop (𝓝 0) := by
      refine small (g := fun s => Real.exp (-s)) Real.tendsto_exp_neg_atTop_nhds_zero (.of_forall fun s => ?_)
      rw [norm_mul, ph_norm, one_norm, one_mul]
    have i := integral_Ioi_of_hasDerivAt_of_tendsto (a := 1) (d 1 one_pos).continuousAt.continuousWithinAt (fun s hs => d s (zero_lt_one.trans hs)) (((j1 r).mul_const _).add (jD r)) far
    rw [integral_add ((j1 r).mul_const _) (jD r), integral_mul_const, one_at_one] at i; exact i
  -- the sum is the rest and the two tails
  have pc : ∀ r s : ℝ, Complex.exp (-r * I) * (starRingEnd ℂ) (ph r s) = ph r (1 - s) := fun r s => by
    rw [ph, ← Complex.exp_conj, ph, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, conj_ofReal, conj_I]; push_cast; ring
  have oc : ∀ s, (starRingEnd ℂ) (one κ s) = one (-κ) s := fun s => by rw [one, one, map_mul, twist_conj, conj_ofReal]
  have parts : ∀ r : ℝ, (∫ s in (0 : ℝ)..1, ph r s * weight κ s) - half κ r - Complex.exp (-r * I) * (starRingEnd ℂ) (half κ r) = (∫ s in (0 : ℝ)..1, ph r s * rest κ s) - T r - Complex.exp (-r * I) * (starRingEnd ℂ) (T r) := fun r => by
    have h : half κ r = (∫ s in (0 : ℝ)..1, ph r s * one κ s) + T r := by
      rw [half, intervalIntegral.integral_of_le zero_le_one, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (i1 r)) (j1 r), Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    have o : Complex.exp (-r * I) * (starRingEnd ℂ) (∫ s in (0 : ℝ)..1, ph r s * one κ s) = ∫ s in (0 : ℝ)..1, ph r s * one (-κ) (1 - s) := by
      have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun s => ph r (1 - s) * one (-κ) s) 1
      simp only [sub_sub_cancel, sub_self, sub_zero] at e
      rw [e, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [map_mul, oc]
      rw [← mul_assoc, pc]
    have s : (∫ s in (0 : ℝ)..1, ph r s * rest κ s) = (∫ s in (0 : ℝ)..1, ph r s * weight κ s) - (∫ s in (0 : ℝ)..1, ph r s * one κ s) - ∫ s in (0 : ℝ)..1, ph r s * one (-κ) (1 - s) := by
      rw [← intervalIntegral.integral_sub (iw r) (i1 r), ← intervalIntegral.integral_sub ((iw r).sub (i1 r)) (i2 r)]
      exact intervalIntegral.integral_congr fun s _ => by simp only [rest]; ring
    rw [h, map_add, mul_add, o, s]; ring
  have whole : ∀ r : ℝ, (r : ℂ) * ((∫ s in (0 : ℝ)..1, ph r s * weight κ s) - half κ r - Complex.exp (-r * I) * (starRingEnd ℂ) (half κ r)) = I * (-Q r + D r - Complex.exp (-r * I) * (starRingEnd ℂ) (D r)) := fun r => by
    have a := A r
    have b := B r
    have c := congrArg (starRingEnd ℂ) b
    simp only [map_add, map_mul, map_sub, map_neg, map_zero, conj_ofReal, conj_I] at c
    have p1 := pc r 1
    have p0 : ph r 0 = 1 := by simp [ph]
    have p1' : ph r 1 = Complex.exp (-r * I) := by simp [ph]
    rw [sub_self, p0] at p1
    rw [p0, p1'] at a
    rw [p1'] at b
    rw [parts]
    linear_combination (I) * a - I * b + (I * Complex.exp (-r * I)) * c - (I * Real.exp (-1)) * p1 + (r * ((∫ s in (0 : ℝ)..1, ph r s * rest κ s) - T r - Complex.exp (-r * I) * (starRingEnd ℂ) (T r))) * I_sq
  simp only [whole]
  -- and each of these fades
  have fQ : Tendsto Q atTop (𝓝 0) := by
    refine (fades (Set.indicator (Set.Ioc 0 1) (restSlope κ))).congr fun r => ?_
    simp only [Q]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h : s ∈ Set.Ioc (0 : ℝ) 1 <;> simp [h, ph]
  have fD : Tendsto D atTop (𝓝 0) := by
    refine (fades (Set.indicator (Set.Ioi 1) (oneSlope κ))).congr fun r => ?_
    simp only [D]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h : s ∈ Set.Ioi (1 : ℝ) <;> simp [h, ph]
  have fD' : Tendsto (fun r : ℝ => Complex.exp (-r * I) * (starRingEnd ℂ) (D r)) atTop (𝓝 0) := by
    refine small (g := fun r => ‖D r‖) (by simpa using fD.norm) (.of_forall fun r => ?_)
    rw [norm_mul, RCLike.norm_conj, show (-r * I : ℂ) = ((-r : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  simpa using ((fQ.neg.add fD).sub fD').const_mul I

/-! ## The pulled wave -/

/-- **How much higher the square of the wave is at the charge**, for a pull of the strength `η`. -/
def height (η : ℝ) : ℝ := 2 * Real.pi * η / (1 - Real.exp (-(2 * Real.pi * η)))

theorem height_is {η : ℝ} (hη : η ≠ 0) : (‖big (-η)‖ * Real.exp (η * (Real.pi / 2))) ^ 2 = height η := by
  rw [mul_pow, big_square (neg_ne_zero.2 hη), height, mul_neg, Real.sinh_neg, neg_div_neg_eq, Real.sinh_eq, ← Real.exp_nat_mul]
  have e : Real.exp (-(Real.pi * η)) = (Real.exp (Real.pi * η))⁻¹ := Real.exp_neg _
  have e2 : Real.exp (((2 : ℕ) : ℝ) * (η * (Real.pi / 2))) = Real.exp (Real.pi * η) := by congr 1; push_cast; ring
  have e3 : Real.exp (-(2 * Real.pi * η)) = (Real.exp (Real.pi * η))⁻¹ * (Real.exp (Real.pi * η))⁻¹ := by rw [← e, ← Real.exp_add]; congr 1; ring
  have x0 := Real.exp_pos (Real.pi * η)
  have x1 : Real.exp (Real.pi * η) ≠ 1 := fun h => mul_ne_zero Real.pi_ne_zero hη (Real.exp_eq_one_iff _ |>.1 h)
  have x2 : Real.exp (Real.pi * η) ^ 2 - 1 ≠ 0 := fun h => by
    have k : (Real.exp (Real.pi * η) - 1) * (Real.exp (Real.pi * η) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 k with k | k
    · exact x1 (by linarith)
    · linarith
  rw [e2, e, e3]
  generalize Real.exp (Real.pi * η) = x at *
  have x3 : 1 - x⁻¹ * x⁻¹ ≠ 0 := by
    intro h; apply x2; field_simp at h; linarith
  have x4 : x - x⁻¹ ≠ 0 := by
    intro h; apply x2; field_simp at h; linarith
  field_simp

/-- **The pulled wave.** It is `0` at the charge with the slope `p √F`, follows the law of the pull, and has the size `1` far away. A free wave `sin(p r)` has the slope `p`. -/
theorem wave {p : ℝ} (hp : 0 < p) {η : ℝ} (hη : η ≠ 0) : ∃ y y₁ : ℝ → ℝ, y 0 = 0 ∧ y₁ 0 = p * √(height η) ∧ (∀ r, HasDerivAt y (y₁ r) r) ∧ (∀ r, 0 < r → HasDerivAt y₁ (-(p ^ 2 + 2 * η * p / r) * y r) r) ∧
    ∃ σ : ℝ, Tendsto (fun r => y r - Real.sin (p * r + η * Real.log (2 * p * r) + σ)) atTop (𝓝 0) := by
  set κ := -η with hκ
  set M : ℂ := -I * big κ * Real.exp (κ * (Real.pi / 2)) with hM
  set N : ℝ := ‖big κ‖ * Real.exp (κ * (Real.pi / 2)) with hN
  have b0 : 0 < ‖big κ‖ := norm_pos_iff.2 (big_ne κ)
  have N0 : 0 < N := by positivity
  have MN : ‖M‖ = N := by rw [hM, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have re_deriv : ∀ {f : ℝ → ℂ} {f' : ℂ} {r : ℝ}, HasDerivAt f f' r → HasDerivAt (fun r => p / N * (f r).re) (p / N * f'.re) r := fun h => (reCLM.hasFDerivAt.comp_hasDerivAt _ h).const_mul _
  refine ⟨fun r => p / N * (raw p κ r).re, fun r => p / N * (sumOf p κ (fun _ => 1) r + r * sumOf p κ (fun s => 1 * ((p * (1 - 2 * s) : ℝ) * I)) r).re, by simp [raw], ?_, fun r => re_deriv (raw_deriv p κ r), fun r hr => ?_, M.arg + Real.pi / 2, ?_⟩
  · simp only [ofReal_zero, zero_mul, add_zero, at_charge, ofReal_re]
    have h := height_is hη
    have e : Real.exp (κ * (Real.pi / 2)) * Real.exp (η * (Real.pi / 2)) = 1 := by rw [← Real.exp_add, hκ]; simp
    rw [← h, Real.sqrt_sq (by positivity), ← hκ, hN]
    have x := Real.exp_pos (κ * (Real.pi / 2))
    generalize Real.exp (κ * (Real.pi / 2)) = a at *
    generalize Real.exp (η * (Real.pi / 2)) = b at *
    field_simp
    linear_combination -e
  · refine (re_deriv (raw_deriv2 p κ r)).congr_deriv ?_
    rw [raw_law p κ hr.ne', ← ofReal_neg, re_ofReal_mul, hκ]; ring
  · -- far away
    have l : Tendsto (fun r : ℝ => 2 * p * r) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    have t1 := (only_ends κ).comp l
    have t2 := ((half_far κ).comp l).sub_const M
    rw [← hM, sub_self] at t2
    have g : Tendsto (fun r : ℝ => 1 / (2 * N) * (‖((2 * p * r : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ph (2 * p * r) s * weight κ s) - half κ (2 * p * r) - Complex.exp (-(2 * p * r : ℝ) * I) * (starRingEnd ℂ) (half κ (2 * p * r)))‖ +
        2 * ‖((2 * p * r : ℝ) : ℂ) * half κ (2 * p * r) * twist κ (2 * p * r) - M‖)) atTop (𝓝 0) := by
      have := (t1.norm.add (t2.norm.const_mul 2)).const_mul (1 / (2 * N))
      simpa using this
    refine squeeze_zero_norm (fun r => ?_) g
    set L := 2 * p * r with hL
    set P := ∫ s in (0 : ℝ)..1, ph L s * weight κ s
    set H := half κ L
    set θ : ℝ := p * r + η * Real.log L with hθ
    -- the wave in the three parts
    have sm : raw p κ r = r * (Complex.exp ((p * r : ℝ) * I) * P) := by
      rw [raw, sumOf]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [term, ph]
      rw [one_mul, ← mul_assoc, ← Complex.exp_add]; congr 2; rw [hL]; push_cast; ring
    have tw : twist κ L * twist (-κ) L = 1 := by rw [twist, twist, ← Complex.exp_add]; simp
    have eθ : Complex.exp ((p * r : ℝ) * I) * twist (-κ) L = Complex.exp (θ * I) := by rw [twist, ← Complex.exp_add]; congr 1; rw [hθ, hκ]; push_cast; ring
    have half2 : Complex.exp ((p * r : ℝ) * I) * Complex.exp (-(L : ℝ) * I) = (starRingEnd ℂ) (Complex.exp ((p * r : ℝ) * I)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1; rw [map_mul, conj_ofReal, conj_I, hL]; push_cast; ring
    have key : (2 * p : ℂ) * raw p κ r = Complex.exp ((p * r : ℝ) * I) * (L * (P - H - Complex.exp (-(L : ℝ) * I) * (starRingEnd ℂ) H)) + (Complex.exp (θ * I) * (L * H * twist κ L) + (starRingEnd ℂ) (Complex.exp (θ * I) * (L * H * twist κ L))) := by
      have a1 : Complex.exp (θ * I) * (L * H * twist κ L) = Complex.exp ((p * r : ℝ) * I) * (L * H) := by rw [← eθ]; linear_combination (Complex.exp ((p * r : ℝ) * I) * L * H) * tw
      rw [a1, map_mul, map_mul, conj_ofReal, ← half2, sm]
      have : (L : ℂ) = 2 * p * r := by rw [hL]; push_cast; ring
      rw [this]; ring
    have re2 : ∀ z : ℂ, (z + (starRingEnd ℂ) z).re = 2 * z.re := fun z => by simp; ring
    have k := congrArg Complex.re key
    rw [show (2 * p : ℂ) = ((2 * p : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, add_re, re2] at k
    have sn : Real.sin (θ + (M.arg + Real.pi / 2)) = (Complex.exp (θ * I) * M).re / N := by
      rw [← add_assoc, Real.sin_add_pi_div_two, eq_div_iff N0.ne']
      have pol : M = N * Complex.exp (M.arg * I) := by rw [← MN]; exact (norm_mul_exp_arg_mul_I M).symm
      conv_rhs => rw [pol]
      rw [show Complex.exp (θ * I) * (N * Complex.exp (M.arg * I)) = N * Complex.exp (((θ + M.arg : ℝ) : ℂ) * I) by push_cast; rw [add_mul, Complex.exp_add]; ring, re_ofReal_mul, exp_ofReal_mul_I_re, mul_comm]
    have fin : p / N * (raw p κ r).re - Real.sin (p * r + η * Real.log (2 * p * r) + (M.arg + Real.pi / 2)) = 1 / (2 * N) * ((Complex.exp ((p * r : ℝ) * I) * (L * (P - H - Complex.exp (-(L : ℝ) * I) * (starRingEnd ℂ) H))).re + 2 * (Complex.exp (θ * I) * (L * H * twist κ L - M)).re) := by
      rw [← hL, ← hθ, sn, mul_sub (Complex.exp (θ * I)), sub_re]
      generalize (Complex.exp ((p * r : ℝ) * I) * (L * (P - H - Complex.exp (-(L : ℝ) * I) * (starRingEnd ℂ) H))).re = X at k ⊢
      generalize (Complex.exp (θ * I) * (L * H * twist κ L)).re = Y at k ⊢
      field_simp
      linear_combination k
    rw [fin, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * N))]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · refine (abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    · rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans_eq ?_) two_pos.le
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

end E8Transitions.PulledWave
