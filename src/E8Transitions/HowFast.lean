import E8Transitions.OpenOrClosed
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.ODE.Gronwall

/-!
# How fast does an open state go?

`OpenOrClosed` says that a state with an open way out is not held. This module has the time. The world is the same: one state with the bill `ε`, products with the bills `e`, and one pulse for all.

**1. The state remembers** (`memory`). What is left of the state in the pulse, `left`, follows from its own past alone: `b(T) = 1 − ∫ W(T − s) b(s) ds`. `W` is a sum over the products (`Wait`). This is exact.

**2. Weak coupling** (`law`). Take the coupling `f h`, and wait for the time `τ/f²`. If `W` goes to a number `w` after a long wait, then **what is left goes to `exp(−w τ)` as `f` goes to zero**. So no law of decay is put in. It comes from one pulse that loses nothing.

**3. The number** (`wait_ends`). Let `ρ` be how dense the products are, counted with `|h|²`, by how much their bill is above `ε`. Then the real part of `w` is `π ρ(0)`. **So only the products with the bill of the state count.** The products with other bills give a phase, a shift of the bill.

**4. Together** (`decays`): the part that is left, squared, goes to `exp(−2π ρ(0) τ)`. This is the golden rule, with the exponential, and at `ρ(0) > 0` **all of the state goes**.

**Limits.** This is the limit of a weak coupling. At a fixed coupling the law has corrections, at very short and very long times too, and they are not bounded here. The density has to be smooth enough at the bill of the state.
-/

noncomputable section
namespace E8Transitions.HowFast
open Filter Topology MeasureTheory OutForGood OpenOrClosed

/-! ## 1. The state remembers -/

section abstract
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The way out, added up over the wait `r`. -/
def gathered (A : K →L[ℂ] K) (h : K) (r : ℝ) : K := ∫ s in (0 : ℝ)..r, turn A (-s) h

theorem turn_continuous (A : K →L[ℂ] K) (h : K) : Continuous fun s : ℝ => turn A s h := continuous_iff_continuousAt.2 fun s => (path_deriv A h s).continuousAt

theorem gathered_deriv (A : K →L[ℂ] K) (h : K) (r : ℝ) : HasDerivAt (gathered A h) (turn A (-r) h) r :=
  (((turn_continuous A h).comp continuous_neg).integral_hasStrictDerivAt 0 r).hasDerivAt

theorem back_deriv (A : K →L[ℂ] K) (h : K) (s : ℝ) : HasDerivAt (fun s : ℝ => turn A (-s) h) (Complex.I • A (turn A (-s) h)) s := by
  have := (path_deriv A h (-s)).scomp s (hasDerivAt_neg s)
  exact this.congr_deriv (by rw [neg_smul, neg_smul, one_smul, neg_neg])

/-- What is gathered makes up for the turn. -/
theorem gathered_is (A : K →L[ℂ] K) (h : K) (r : ℝ) : turn A (-r) h = h + Complex.I • A (gathered A h r) := by
  have i : ∫ s in (0 : ℝ)..r, Complex.I • A (turn A (-s) h) = turn A (-r) h - turn A (-0) h :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => back_deriv A h s) ((((A.continuous.comp ((turn_continuous A h).comp continuous_neg)).const_smul Complex.I)).intervalIntegrable _ _)
  rw [neg_zero, turn_zero, intervalIntegral.integral_smul] at i
  have c := A.intervalIntegral_comp_comm (((turn_continuous A h).comp continuous_neg).intervalIntegrable (μ := volume) 0 r)
  simp only [Function.comp_def] at c
  rw [c] at i
  rw [gathered, i]; simp

/-- **The state remembers.** Let `b` be the part of the state and `ξ` the products, in one pulse with the bill of the state at zero. Then `b` follows from its own past. -/
theorem memory {A : K →L[ℂ] K} (hA : IsSelfAdjoint A) {h : K} {b : ℝ → ℂ} {ξ : ℝ → K} (db : ∀ s, HasDerivAt b (-Complex.I * inner ℂ h (ξ s)) s) (dξ : ∀ s, HasDerivAt ξ (-Complex.I • (A (ξ s) + b s • h)) s)
    (b0 : b 0 = 1) (ξ0 : ξ 0 = 0) (T : ℝ) : b T = 1 - ∫ s in (0 : ℝ)..T, inner ℂ (gathered A h (T - s)) h * b s := by
  have cb : Continuous b := continuous_iff_continuousAt.2 fun s => (db s).continuousAt
  have cG : Continuous (gathered A h) := continuous_iff_continuousAt.2 fun s => (gathered_deriv A h s).continuousAt
  have d : ∀ s, HasDerivAt (fun s => b s - Complex.I * inner ℂ (gathered A h (T - s)) (ξ s)) (-(inner ℂ (gathered A h (T - s)) h * b s)) s := fun s => by
    have g : HasDerivAt (fun s => gathered A h (T - s)) (-turn A (-(T - s)) h) s := by
      have := (gathered_deriv A h (T - s)).scomp s ((hasDerivAt_id s).const_sub T)
      exact this.congr_deriv (by rw [neg_smul, one_smul])
    refine ((db s).sub ((g.inner ℂ (dξ s)).const_mul Complex.I)).congr_deriv ?_
    rw [gathered_is]
    have sym : inner ℂ (A (gathered A h (T - s))) (ξ s) = inner ℂ (gathered A h (T - s)) (A (ξ s)) := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) _ _
    rw [inner_neg_left, inner_add_left, inner_smul_left, sym, inner_smul_right, inner_add_right, inner_smul_right, Complex.conj_I]
    linear_combination (-(inner ℂ h (ξ s)) + inner ℂ h (ξ s) + b s * inner ℂ (gathered A h (T - s)) h) * Complex.I_mul_I
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun s _ => d s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e0 : gathered A h (T - T) = 0 := by simp [gathered]
  rw [intervalIntegral.integral_neg] at i
  simp only [e0, inner_zero_left, ξ0, inner_zero_right, b0, mul_zero, sub_zero] at i
  linear_combination -i
end abstract

/-! ## 2. Weak coupling -/

/-- A mean over a long time goes where the values go. -/
theorem long_mean {φ : ℝ → ℝ} (cφ : Continuous φ) (pos : ∀ r, 0 ≤ φ r) (lim : Tendsto φ atTop (𝓝 0)) (τ : ℝ) (hτ : 0 ≤ τ) : Tendsto (fun F : ℝ => F * ∫ r in (0 : ℝ)..τ / F, φ r) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨R, hR⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show 0 < η / (2 * (τ + 1)) by positivity)))
  set R' := max R 0
  set C := ∫ r in (0 : ℝ)..R', φ r with hC
  have C0 : 0 ≤ C := intervalIntegral.integral_nonneg (le_max_right _ _) fun r _ => pos r
  refine ⟨η / (2 * (C + 1)), by positivity, fun {F} hF near => ?_⟩
  have F0 : 0 < F := hF
  rw [Real.dist_eq, sub_zero, abs_of_pos F0] at near
  have T0 : 0 ≤ τ / F := by positivity
  have ii : ∀ a b, IntervalIntegrable φ volume a b := fun a b => cφ.intervalIntegrable a b
  have le : ∫ r in (0 : ℝ)..τ / F, φ r ≤ C + η / (2 * (τ + 1)) * (τ / F) := by
    have t0 : 0 ≤ η / (2 * (τ + 1)) * (τ / F) := by positivity
    rcases le_total (τ / F) R' with h | h
    · have := intervalIntegral.integral_mono_interval (c := 0) (d := R') le_rfl T0 h (ae_of_all _ pos) (ii _ _)
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 R') (ii R' (τ / F))]
      have := intervalIntegral.integral_mono_on h (ii R' (τ / F)) (intervalIntegrable_const (c := η / (2 * (τ + 1)))) fun r hr => (hR r ((le_max_left _ _).trans hr.1)).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have k : (τ / F - R') * (η / (2 * (τ + 1))) ≤ η / (2 * (τ + 1)) * (τ / F) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [le_max_right R 0]) (by positivity)
      linarith
  have ge : 0 ≤ ∫ r in (0 : ℝ)..τ / F, φ r := intervalIntegral.integral_nonneg T0 fun r _ => pos r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have s1 : F * C < η / 2 := by
    rw [lt_div_iff₀ (by positivity)] at near
    nlinarith
  have s2 : F * (η / (2 * (τ + 1)) * (τ / F)) ≤ η / 2 := by
    rw [show F * (η / (2 * (τ + 1)) * (τ / F)) = η / 2 * (τ / (τ + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  calc F * _ ≤ F * (C + η / (2 * (τ + 1)) * (τ / F)) := mul_le_mul_of_nonneg_left le F0.le
    _ < η := by rw [mul_add]; linarith

/-- How far `b` is from the exponential, for one coupling `F = f²`. -/
theorem near_law {W : ℝ → ℂ} (cW : Continuous W) {w : ℂ} {F : ℝ} (hF : 0 < F) {b : ℝ → ℂ} (cb : Continuous b) (small : ∀ s, ‖b s‖ ≤ 1) (mem : ∀ T, b T = 1 - F * ∫ s in (0 : ℝ)..T, W (T - s) * b s) {S : ℝ} (hS : 0 ≤ S) :
    ‖b S - Complex.exp (-(w * F) * S)‖ ≤ (F * ∫ r in (0 : ℝ)..S, ‖W r - w‖) * Real.exp (F * (‖w‖ + 1) * S) := by
  set β : ℝ → ℂ := fun T => Complex.exp (-(w * F) * T) with hβ
  have cβ : Continuous β := by fun_prop
  set D : ℝ → ℂ := fun T => b T - β T with hD
  have cD : Continuous D := cb.sub cβ
  have memβ : ∀ T, β T = 1 - F * ∫ s in (0 : ℝ)..T, w * β s := fun T => by
    have dβ : ∀ s, HasDerivAt β (-(F * (w * β s))) s := fun s => by
      have a : HasDerivAt (fun s : ℝ => -(w * F) * (s : ℂ)) (-(w * F) * 1) s := Complex.ofRealCLM.hasDerivAt.const_mul _
      exact a.cexp.congr_deriv (by simp only [hβ]; ring)
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun s _ => dβ s) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at i
    have : β 0 = 1 := by simp [hβ]
    rw [this] at i; linear_combination -i
  set δ := F * ∫ r in (0 : ℝ)..S, ‖W r - w‖ with hδ
  have δ0 : 0 ≤ δ := mul_nonneg hF.le (intervalIntegral.integral_nonneg hS fun _ _ => norm_nonneg _)
  set k := F * (‖w‖ + 1) with hk
  have k0 : 0 < k := by positivity
  set Y : ℝ → ℝ := fun T => ∫ s in (0 : ℝ)..T, ‖D s‖ with hY
  have dY : ∀ T, HasDerivAt Y ‖D T‖ T := fun T => (cD.norm.integral_hasStrictDerivAt 0 T).hasDerivAt
  have Y0 : ∀ T, 0 ≤ T → 0 ≤ Y T := fun T hT => intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  have step : ∀ T, 0 ≤ T → T ≤ S → ‖D T‖ ≤ δ + k * Y T := fun T hT hTS => by
    have e : D T = -(F * ((∫ s in (0 : ℝ)..T, (W (T - s) - w) * b s) + ∫ s in (0 : ℝ)..T, w * D s)) := by
      rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have s1 : ∀ s, (W (T - s) - w) * b s + w * D s = W (T - s) * b s - w * β s := fun s => by simp only [hD]; ring
      simp only [s1]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      change b T - β T = _
      rw [mem T, memβ T]; ring
    have p1 : ‖∫ s in (0 : ℝ)..T, (W (T - s) - w) * b s‖ ≤ ∫ r in (0 : ℝ)..S, ‖W r - w‖ := by
      calc _ ≤ ∫ s in (0 : ℝ)..T, ‖W (T - s) - w‖ := by
            refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun s _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
            rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (small s)
        _ = ∫ r in (0 : ℝ)..T, ‖W r - w‖ := by
            have := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) (fun r => ‖W r - w‖) T
            rw [this]; simp
        _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hT hTS (ae_of_all _ fun _ => norm_nonneg _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have p2 : ‖∫ s in (0 : ℝ)..T, w * D s‖ ≤ ‖w‖ * Y T := by
      rw [intervalIntegral.integral_const_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hT) (norm_nonneg _)
    rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hF.le]
    calc _ ≤ F * ((∫ r in (0 : ℝ)..S, ‖W r - w‖) + ‖w‖ * Y T) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add p1 p2)) hF.le
      _ ≤ δ + k * Y T := by rw [hδ, hk]; nlinarith [mul_nonneg hF.le (Y0 T hT)]
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := Y) (f' := fun T => ‖D T‖) (δ := 0) (K := k) (ε := δ) (a := 0) (b := S) (fun T _ => (dY T).continuousAt.continuousWithinAt)
    (fun T _ => (dY T).hasDerivWithinAt) (by simp [hY]) (fun T hT => by rw [norm_norm, Real.norm_of_nonneg (Y0 T hT.1), add_comm]; exact step T hT.1 hT.2.le) S ⟨hS, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 k0.ne', Real.norm_of_nonneg (Y0 S hS)] at g
  simp only [zero_mul, zero_add, sub_zero] at g
  calc ‖D S‖ ≤ δ + k * Y S := step S hS le_rfl
    _ ≤ δ + k * (δ / k * (Real.exp (k * S) - 1)) := by gcongr
    _ = _ := by field_simp; ring

/-- **The law.** What is left after the time `τ/f²` goes to `exp(−w τ)`. -/
theorem law {W : ℝ → ℂ} (cW : Continuous W) {w : ℂ} (ends : Tendsto W atTop (𝓝 w)) {b : ℝ → ℝ → ℂ} (cb : ∀ f, Continuous (b f)) (small : ∀ f s, ‖b f s‖ ≤ 1)
    (mem : ∀ f T, b f T = 1 - ((f ^ 2 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..T, W (T - s) * b f s) {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun f => b f (τ / f ^ 2)) (𝓝[≠] 0) (𝓝 (Complex.exp (-w * τ))) := by
  have sq : Tendsto (fun f : ℝ => f ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun f : ℝ => f ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with f hf; exact sq_pos_of_ne_zero hf
  have z : Tendsto (fun r => ‖W r - w‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 ends
  have m := ((long_mean (φ := fun r => ‖W r - w‖) (by fun_prop) (fun _ => norm_nonneg _) z τ hτ).comp sq).mul_const (Real.exp ((‖w‖ + 1) * τ))
  rw [zero_mul] at m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ m
  filter_upwards [self_mem_nhdsWithin] with f hf
  have F0 : 0 < f ^ 2 := sq_pos_of_ne_zero hf
  have n := near_law cW (w := w) F0 (cb f) (small f) (mem f) (S := τ / f ^ 2) (by positivity)
  have e1 : -(w * ((f ^ 2 : ℝ) : ℂ)) * ((τ / f ^ 2 : ℝ) : ℂ) = -w * τ := by
    have : ((f ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast F0.ne'
    rw [Complex.ofReal_div]; field_simp
  have e2 : f ^ 2 * (‖w‖ + 1) * (τ / f ^ 2) = (‖w‖ + 1) * τ := by rw [mul_comm (f ^ 2), mul_assoc, mul_div_cancel₀ _ F0.ne']
  rwa [e1, e2] at n

/-! ## 3. The number -/

/-- The products far from the bill of the state fade. -/
theorem fades (g : ℝ → ℂ) : Tendsto (fun r : ℝ => ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * g x) atTop (𝓝 0) := by
  have a := (Real.tendsto_integral_exp_smul_cocompact g).comp ((tendsto_id.atTop_div_const (show (0 : ℝ) < 2 * Real.pi by positivity)).mono_right atTop_le_cocompact)
  refine a.congr fun r => integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [id, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  field_simp

theorem peak_sums : Integrable fun x : ℝ => Real.exp (-|x|) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [sq_abs] at this
  nlinarith [abs_nonneg x, sq_nonneg x]

/-- One peak that can be added up by hand. -/
theorem peak (r : ℝ) : ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (Real.exp (-|x|) : ℂ) = 2 * ((1 / (1 + r ^ 2) : ℝ) : ℂ) := by
  have h1 : (1 - r * Complex.I : ℂ).re = 1 := by simp
  have h2 : (-1 - r * Complex.I : ℂ).re = -1 := by simp
  have int : Integrable fun x : ℝ => Complex.exp (-(x * r) * Complex.I) * (Real.exp (-|x|) : ℂ) := by
    refine (peak_sums.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [show -((x : ℂ) * r) * Complex.I = ((-(x * r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) int, Set.compl_Iic]
  have a : ∫ x in Set.Iic (0 : ℝ), Complex.exp (-(x * r) * Complex.I) * (Real.exp (-|x|) : ℂ) = ∫ x in Set.Iic (0 : ℝ), Complex.exp ((1 - r * Complex.I) * x) :=
    setIntegral_congr_fun measurableSet_Iic fun x hx => by
      simp only [abs_of_nonpos (Set.mem_Iic.1 hx), neg_neg]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
  have b : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(x * r) * Complex.I) * (Real.exp (-|x|) : ℂ) = ∫ x in Set.Ioi (0 : ℝ), Complex.exp ((-1 - r * Complex.I) * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      simp only [abs_of_pos (Set.mem_Ioi.1 hx)]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [a, b, integral_exp_mul_complex_Iic (by rw [h1]; exact one_pos), integral_exp_mul_complex_Ioi (by rw [h2]; norm_num)]
  have n1 : (1 - r * Complex.I : ℂ) ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have n2 : (-1 - r * Complex.I : ℂ) ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have n3 : (1 + (r : ℂ) ^ 2) ≠ 0 := by have : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
                                        exact_mod_cast this
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (r : ℂ) ^ 2) * Complex.I_sq

/-- **What a long wait adds up to.** `ρ` is the density of the products by how much their bill is above that of the state. The real part is `π ρ(0)`. -/
theorem wait_ends {ρ : ℝ → ℝ} (int : Integrable ρ) {C d : ℝ} (hd : 0 < d) (smooth : ∀ x, |x| ≤ d → |ρ x - ρ 0| ≤ C * |x|) :
    ∃ shift : ℝ, Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ)) atTop (𝓝 (Real.pi * ρ 0 + shift * Complex.I)) := by
  let g : ℝ → ℝ := fun x => (ρ x - ρ 0 * Real.exp (-|x|)) / x
  have top : Integrable fun x => ρ x - ρ 0 * Real.exp (-|x|) := int.sub (peak_sums.const_mul _)
  have xg : ∀ᵐ x : ℝ, x * g x = ρ x - ρ 0 * Real.exp (-|x|) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    simp only [g]; field_simp
  have ig : Integrable g := by
    have m : AEStronglyMeasurable g := top.aestronglyMeasurable.div₀ aestronglyMeasurable_id
    refine Integrable.mono' (g := fun x => Set.indicator (Set.Icc (-d) d) (fun _ => C + |ρ 0|) x + |ρ x - ρ 0 * Real.exp (-|x|)| / d) (Integrable.add ?_ (top.abs.div_const d)) m ?_
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
      have xp := abs_pos.2 hx
      rw [Real.norm_eq_abs]
      simp only [g, abs_div]
      by_cases h : |x| ≤ d
      · have l : |ρ x - ρ 0 * Real.exp (-|x|)| ≤ (C + |ρ 0|) * |x| := by
          have e1 : 1 - Real.exp (-|x|) ≤ |x| := by have := Real.add_one_le_exp (-|x|); linarith
          have e0 : 0 ≤ 1 - Real.exp (-|x|) := by have := Real.exp_le_one_iff.2 (neg_nonpos.2 xp.le); linarith
          calc _ = |(ρ x - ρ 0) + ρ 0 * (1 - Real.exp (-|x|))| := by congr 1; ring
            _ ≤ |ρ x - ρ 0| + |ρ 0| * (1 - Real.exp (-|x|)) := (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg e0])
            _ ≤ C * |x| + |ρ 0| * |x| := add_le_add (smooth x h) (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
            _ = _ := by ring
        have hm : x ∈ Set.Icc (-d) d := abs_le.1 h
        rw [Set.indicator_of_mem hm]
        have := (div_le_iff₀ xp).2 l
        have : 0 ≤ |ρ x - ρ 0 * Real.exp (-|x|)| / d := by positivity
        linarith
      · have : x ∉ Set.Icc (-d) d := fun k => h (abs_le.2 k)
        rw [Set.indicator_of_notMem this, zero_add]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hd (not_le.1 h).le
  let Φ : ℝ → ℂ := fun r => ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (g x : ℂ)
  have unit : ∀ x r : ℝ, ‖Complex.exp (-(x * r) * Complex.I)‖ = 1 := fun x r => by
    rw [show -((x : ℂ) * r) * Complex.I = ((-(x * r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have iw : ∀ {k : ℝ → ℂ}, Integrable k → ∀ r : ℝ, Integrable fun x : ℝ => Complex.exp (-(x * r) * Complex.I) * k x := fun ik r =>
    ik.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => (unit x r).le)
  have ixg : Integrable fun x : ℝ => ((x * g x : ℝ) : ℂ) := ((integrable_congr xg).2 top).ofReal
  have dΦ : ∀ r : ℝ, HasDerivAt Φ (∫ x : ℝ, -Complex.I * (Complex.exp (-(x * r) * Complex.I) * ((x * g x : ℝ) : ℂ))) r := fun r => by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := Set.univ) (bound := fun x => ‖((x * g x : ℝ) : ℂ)‖) (F' := fun (r x : ℝ) => -Complex.I * (Complex.exp (-(x * r) * Complex.I) * ((x * g x : ℝ) : ℂ))) univ_mem (.of_forall fun r => (iw ig.ofReal r).aestronglyMeasurable) (iw ig.ofReal r)
      ((iw ixg r).const_mul _).aestronglyMeasurable (ae_of_all _ fun x r _ => ?_) ixg.norm (ae_of_all _ fun x r _ => ?_)).2
    · rw [norm_mul, norm_mul, unit, norm_neg, Complex.norm_I, one_mul, one_mul]
    · have a : HasDerivAt (fun r : ℝ => -((x : ℂ) * r) * Complex.I) (-((x : ℂ) * 1) * Complex.I) r := ((Complex.ofRealCLM.hasDerivAt.const_mul (x : ℂ)).neg.mul_const Complex.I)
      refine (a.cexp.mul_const (g x : ℂ)).congr_deriv ?_
      push_cast; ring
  have split : ∀ r : ℝ, ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ) = ρ 0 * (2 * ((1 / (1 + r ^ 2) : ℝ) : ℂ)) + Complex.I * ∫ x : ℝ, -Complex.I * (Complex.exp (-(x * r) * Complex.I) * ((x * g x : ℝ) : ℂ)) := fun r => by
    have i1 : Integrable fun x : ℝ => (ρ 0 : ℂ) * (Complex.exp (-(x * r) * Complex.I) * (Real.exp (-|x|) : ℂ)) := (iw (peak_sums.ofReal (𝕜 := ℂ)) r).const_mul _
    have i2 : Integrable fun x : ℝ => Complex.I * (-Complex.I * (Complex.exp (-(x * r) * Complex.I) * ((x * g x : ℝ) : ℂ))) := ((iw ixg r).const_mul _).const_mul _
    rw [← peak, ← integral_const_mul, ← integral_const_mul Complex.I, ← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [xg] with x hx
    rw [hx]
    push_cast
    linear_combination ((Complex.exp (-(x * r) * Complex.I) * (ρ x - ρ 0 * Complex.exp (-|x|)))) * Complex.I_mul_I
  have cont : Continuous fun r : ℝ => ∫ x : ℝ, -Complex.I * (Complex.exp (-(x * r) * Complex.I) * ((x * g x : ℝ) : ℂ)) :=
    continuous_of_dominated (bound := fun x => ‖((x * g x : ℝ) : ℂ)‖) (fun r => ((iw ixg r).const_mul _).aestronglyMeasurable) (fun r => ae_of_all _ fun x => by rw [norm_mul, norm_mul, unit, norm_neg, Complex.norm_I, one_mul, one_mul]) ixg.norm
      (ae_of_all _ fun x => by fun_prop)
  have arc : Continuous fun r : ℝ => (ρ 0 : ℂ) * (2 * ((1 / (1 + r ^ 2) : ℝ) : ℂ)) := by
    have : Continuous fun r : ℝ => 1 / (1 + r ^ 2) := Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
    fun_prop
  have sum : ∀ R : ℝ, ∫ r in (0 : ℝ)..R, ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ) = ρ 0 * (2 * ((Real.arctan R : ℝ) : ℂ)) + Complex.I * (Φ R - Φ 0) := fun R => by
    simp only [split]
    rw [intervalIntegral.integral_add (arc.intervalIntegrable _ _) ((cont.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dΦ r) (cont.intervalIntegrable _ _)]
  refine ⟨-∫ x, g x, ?_⟩
  simp only [sum]
  have l1 : Tendsto (fun R : ℝ => (ρ 0 : ℂ) * (2 * ((Real.arctan R : ℝ) : ℂ))) atTop (𝓝 (ρ 0 * (2 * ((Real.pi / 2 : ℝ) : ℂ)))) :=
    (((Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).const_mul 2).const_mul _
  have l2 : Tendsto (fun R : ℝ => Complex.I * (Φ R - Φ 0)) atTop (𝓝 (Complex.I * (0 - Φ 0))) := ((fades fun x => (g x : ℂ)).sub_const _).const_mul _
  have f0 : Φ 0 = ((∫ x, g x : ℝ) : ℂ) := by simp only [Φ]; rw [← integral_complex_ofReal]; simp
  convert l1.add l2 using 2
  rw [f0]; push_cast; ring

/-! ## 4. Together -/

section world
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- What is left of the state after the time `t`, with its bill taken off. -/
def left (μ : Measure X) [IsFiniteMeasure μ] (e : C(X, ℝ)) (h : C(X, ℂ)) (t : ℝ) : ℂ := (turn (total μ 0 e h) t (light : World μ)).fst

/-- How much the bills of the products are above that of the state. -/
def above (e : C(X, ℝ)) (ε : ℝ) : C(X, ℝ) := ⟨fun y => e y - ε, by fun_prop⟩

/-- **Only what is above the bill of the state matters.** The bill itself is one phase for all. -/
theorem total_shift (ε : ℝ) (e : C(X, ℝ)) (h : C(X, ℂ)) : total μ ε e h = (ε : ℂ) • ContinuousLinearMap.id ℂ (World μ) + total μ 0 (above e ε) h := by
  have m : each μ (bills e) = (ε : ℂ) • ContinuousLinearMap.id ℂ (Pair μ) + each μ (bills (above e ε)) := by
    refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
    have r : ((ε : ℂ) • ContinuousLinearMap.id ℂ (Pair μ) + each μ (bills (above e ε))) ξ = (ε : ℂ) • ξ + each μ (bills (above e ε)) ξ := rfl
    rw [r]
    filter_upwards [each_apply (bills e) ξ, each_apply (bills (above e ε)) ξ, Lp.coeFn_add ((ε : ℂ) • ξ) (each μ (bills (above e ε)) ξ), Lp.coeFn_smul (ε : ℂ) ξ] with y h1 h2 h3 h4
    rw [h1, h3, Pi.add_apply, h2, h4, Pi.smul_apply, smul_eq_mul]
    simp only [bills, above, ContinuousMap.coe_mk]; push_cast; ring
  refine ContinuousLinearMap.ext fun x => ?_
  have l : total μ ε e h x = alone μ ε (bills e) x + meet (packet h) x := rfl
  have r : ((ε : ℂ) • ContinuousLinearMap.id ℂ (World μ) + total μ 0 (above e ε) h) x = (ε : ℂ) • x + (alone μ 0 (bills (above e ε)) x + meet (packet h) x) := rfl
  rw [l, r, ← add_assoc]; congr 1
  rw [alone_apply, alone_apply, m]
  have x' : (ε : ℂ) • x = WithLp.toLp 2 ((ε : ℂ) * x.fst, (ε : ℂ) • x.snd) := rfl
  rw [x', ← WithLp.toLp_add, Prod.mk_add_mk]; simp

theorem turn_shift {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (ε : ℝ) (H : K →L[ℂ] K) (t : ℝ) (v : K) :
    turn ((ε : ℂ) • ContinuousLinearMap.id ℂ K + H) t v = Complex.exp (-(t * ε) * Complex.I) • turn H t v := by
  have p : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(s * ε) * Complex.I) • turn H s v) ((-Complex.I) • ((ε : ℂ) • ContinuousLinearMap.id ℂ K + H) (Complex.exp (-(s * ε) * Complex.I) • turn H s v)) s := fun s => by
    have a : HasDerivAt (fun s : ℝ => -((s : ℂ) * ε) * Complex.I) (-(1 * ε) * Complex.I) s := ((Complex.ofRealCLM.hasDerivAt.mul_const (ε : ℂ)).neg.mul_const Complex.I)
    refine (a.cexp.smul (path_deriv H v s)).congr_deriv ?_
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    module
  have d := fun s : ℝ => (seen_deriv ((ε : ℂ) • ContinuousLinearMap.id ℂ K + H) ((ε : ℂ) • ContinuousLinearMap.id ℂ K + H) p s)
  simp only [sub_self, zero_apply, map_zero, smul_zero] at d
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [neg_zero, turn_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at c
  rw [← turn_back ((ε : ℂ) • ContinuousLinearMap.id ℂ K + H) t (Complex.exp (-(t * ε) * Complex.I) • turn H t v), c]; rfl

theorem left_is (ε : ℝ) (e : C(X, ℝ)) (h : C(X, ℂ)) (t : ℝ) : ‖inner ℂ (light : World μ) (turn (total μ ε e h) t (light : World μ))‖ = ‖left μ (above e ε) h t‖ := by
  rw [total_shift, turn_shift, inner_smul_right, norm_mul, light_sees, left, show -((t : ℂ) * ε) * Complex.I = ((-(t * ε) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
/-- The part of the state, as a map. -/
def ofState (μ : Measure X) : World μ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (Pair μ) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Pair μ)).toContinuousLinearMap
def ofProducts (μ : Measure X) : World μ →L[ℂ] Pair μ := ContinuousLinearMap.snd ℂ ℂ (Pair μ) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Pair μ)).toContinuousLinearMap

theorem left_continuous (e : C(X, ℝ)) (h : C(X, ℂ)) : Continuous (left μ e h) := (ofState μ).continuous.comp (turn_continuous (total μ 0 e h) light)

theorem left_small (e : C(X, ℝ)) (h : C(X, ℂ)) (t : ℝ) : ‖left μ e h t‖ ≤ 1 := by
  have a := norm_inner_le_norm (𝕜 := ℂ) (light : World μ) (turn (total μ 0 e h) t (light : World μ))
  have l : ‖(light : World μ)‖ = 1 := by rw [light, WithLp.norm_toLp_fst, norm_one]
  rw [light_sees, turn_norm (total_self 0 e h), l, one_mul] at a
  exact a

/-- The sum over the products for a wait `r`, for the coupling `h`. -/
def Wait (μ : Measure X) [IsFiniteMeasure μ] (e : C(X, ℝ)) (h : C(X, ℂ)) (r : ℝ) : ℂ := inner ℂ (gathered (each μ (bills e)) (packet h) r) (packet h : Pair μ)

theorem wait_deriv (e : C(X, ℝ)) (h : C(X, ℂ)) (r : ℝ) : HasDerivAt (Wait μ e h) (∫ y, ((‖h y‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-((e y : ℂ) * r) * Complex.I) ∂μ) r := by
  refine ((gathered_deriv (each μ (bills e)) (packet h : Pair μ) r).inner ℂ (hasDerivAt_const r (packet h : Pair μ))).congr_deriv ?_
  rw [inner_zero_right, zero_add, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [free_path (μ := μ) (bills e) h (-r), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ h] with y h1 h2
  rw [h1, packet, h2, RCLike.inner_apply, map_mul, ← Complex.exp_conj]
  have := Complex.mul_conj (h y)
  rw [Complex.normSq_eq_norm_sq] at this
  simp only [bills, ContinuousMap.coe_mk, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [← this, show -(((-r : ℝ) : ℂ) * (e y : ℂ)) * -Complex.I = -((e y : ℂ) * r) * Complex.I by push_cast; ring]
  ring

/-- **The state remembers**, in the world of `OpenOrClosed`, for the coupling `f h`. -/
theorem left_memory (e : C(X, ℝ)) (h : C(X, ℂ)) (f T : ℝ) : left μ e ((f : ℂ) • h) T = 1 - ((f ^ 2 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..T, Wait μ e h (T - s) * left μ e ((f : ℂ) • h) s := by
  have pk : (packet ((f : ℂ) • h) : Pair μ) = (f : ℂ) • packet h := by rw [packet, packet, map_smul]
  have dψ := path_deriv (total μ 0 e ((f : ℂ) • h)) (light : World μ)
  have db : ∀ s, HasDerivAt (left μ e ((f : ℂ) • h)) (-Complex.I * inner ℂ (packet ((f : ℂ) • h) : Pair μ) (ofProducts μ (turn (total μ 0 e ((f : ℂ) • h)) s light))) s := fun s => by
    refine (((ofState μ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (dψ s)).congr_deriv ?_
    change -Complex.I * (((0 : ℝ) : ℂ) * _ + inner ℂ (packet ((f : ℂ) • h) : Pair μ) (turn (total μ 0 e ((f : ℂ) • h)) s light).snd) = _
    rw [Complex.ofReal_zero, zero_mul, zero_add]; rfl
  have dξ : ∀ s, HasDerivAt (fun s => ofProducts μ (turn (total μ 0 e ((f : ℂ) • h)) s light)) (-Complex.I • (each μ (bills e) (ofProducts μ (turn (total μ 0 e ((f : ℂ) • h)) s light)) + left μ e ((f : ℂ) • h) s • (packet ((f : ℂ) • h) : Pair μ))) s := fun s =>
    (((ofProducts μ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (dψ s)).congr_deriv rfl
  have m := memory (each_adjoint (μ := μ) (bills e) fun y => by simp [bills]) db dξ (by rw [left, turn_zero]; rfl) (by rw [turn_zero]; rfl) T
  rw [m, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have g : gathered (each μ (bills e)) (packet ((f : ℂ) • h) : Pair μ) (T - s) = (f : ℂ) • gathered (each μ (bills e)) (packet h) (T - s) := by
    simp only [gathered, pk, map_smul]; rw [intervalIntegral.integral_smul]
  simp only [g, Wait]
  rw [pk, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring

/-- **An open state goes, by an exponential law.** `ρ` is the density of the products, counted with the square of the coupling, by how much their bill is above `ε` (`dense`). For the coupling `f h` and the time `τ/f²`, the part of the state that is left goes to `exp(−2π ρ(0) τ)`. -/
theorem decays (ε : ℝ) (e : C(X, ℝ)) (h : C(X, ℂ)) {ρ : ℝ → ℝ} (int : Integrable ρ) (dense : ∀ r : ℝ, ∫ y, ((‖h y‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(((e y - ε : ℝ) : ℂ) * r) * Complex.I) ∂μ = ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ))
    {C d : ℝ} (hd : 0 < d) (smooth : ∀ x, |x| ≤ d → |ρ x - ρ 0| ≤ C * |x|) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun f : ℝ => ‖inner ℂ (light : World μ) (turn (total μ ε e ((f : ℂ) • h)) (τ / f ^ 2) (light : World μ))‖ ^ 2) (𝓝[≠] 0) (𝓝 (Real.exp (-(2 * Real.pi * ρ 0) * τ))) := by
  obtain ⟨shift, ends⟩ := wait_ends int hd smooth
  have cW : Continuous (Wait μ (above e ε) h) := continuous_iff_continuousAt.2 fun r => (wait_deriv _ h r).continuousAt
  have cD : Continuous fun r : ℝ => ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ) :=
    continuous_of_dominated (bound := fun x => ‖(ρ x : ℂ)‖) (fun r => (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(x * r) * Complex.I)).aestronglyMeasurable.mul int.ofReal.aestronglyMeasurable)
      (fun r => ae_of_all _ fun x => by rw [norm_mul, show -((x : ℂ) * r) * Complex.I = ((-(x * r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]) int.ofReal.norm (ae_of_all _ fun x => by fun_prop)
  have W_is : ∀ R, Wait μ (above e ε) h R = ∫ r in (0 : ℝ)..R, ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ) := fun R => by
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (fun r _ => (wait_deriv (μ := μ) (above e ε) h r).congr_deriv (dense r)) (cD.intervalIntegrable _ _)
    rw [i]; simp [Wait, gathered]
  have l := law cW (w := Real.pi * ρ 0 + shift * Complex.I) (ends.congr fun R => (W_is R).symm) (b := fun f => left μ (above e ε) ((f : ℂ) • h)) (fun f => left_continuous _ _) (fun f s => left_small _ _ s) (fun f T => left_memory _ h f T) hτ
  have n := (l.norm.pow 2)
  simp only [left_is]
  convert n using 2
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp; ring

/-- **At the end nothing is left**: if there are products with the bill of the state, then for each part `η` there is a wait after which less than this is left, for each coupling that is weak enough. -/
theorem all_goes (ε : ℝ) (e : C(X, ℝ)) (h : C(X, ℂ)) {ρ : ℝ → ℝ} (int : Integrable ρ) (dense : ∀ r : ℝ, ∫ y, ((‖h y‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(((e y - ε : ℝ) : ℂ) * r) * Complex.I) ∂μ = ∫ x : ℝ, Complex.exp (-(x * r) * Complex.I) * (ρ x : ℂ))
    {C d : ℝ} (hd : 0 < d) (smooth : ∀ x, |x| ≤ d → |ρ x - ρ 0| ≤ C * |x|) (there : 0 < ρ 0) {η : ℝ} (hη : 0 < η) :
    ∃ τ, 0 ≤ τ ∧ ∀ᶠ f : ℝ in 𝓝[≠] 0, ‖inner ℂ (light : World μ) (turn (total μ ε e ((f : ℂ) • h)) (τ / f ^ 2) (light : World μ))‖ ^ 2 < η := by
  have z : Tendsto (fun τ : ℝ => Real.exp (-(2 * Real.pi * ρ 0) * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by have := Real.pi_pos; have : 0 < 2 * Real.pi * ρ 0 := by positivity
                                                                       linarith))
  obtain ⟨τ, h1, h2⟩ := ((z.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 0)).exists
  exact ⟨τ, h2, (decays ε e h int dense hd smooth h2).eventually (gt_mem_nhds h1)⟩
end world

end E8Transitions.HowFast
