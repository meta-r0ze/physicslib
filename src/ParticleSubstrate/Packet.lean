import ParticleSubstrate.RecordMotion

/-!
# A slow record with a place

A moving record of one momentum has a speed, and it can be as slow as we want (`RecordMotion.speeds_reached`). But it has no place (`wave_everywhere`). A sum of
such waves, a packet, has a place, but its shape is not kept (`kept_is_one_wave`). How fast does it spread?

A packet is an amplitude `φ κ` for each momentum `κ` of one axis. `run`: in the time `t` each one turns by its own energy. The place is read as `i d/dκ`.
* `weight_kept`: the size of the whole is kept.
* `off_place`: seen from a point that moves with the speed `u`, the place of each part changes by `t (v − u)`, where `v` is the slope of the energy. So a packet spreads as free nodes do: each part keeps its speed.
* `width_bound`: if all speeds in the packet are within `σ` of `u`, the mean square of the width is at most `2 w₀² + 2 σ² t²`.
* `sharp`: **the distance grows with `t` too. So the width stays a fixed share of the distance**, `σ` over the speed, and this share is as small as we want.
* `slow_packet`: for each mass the moving record has packets with a speed as small as we want, whose width stays below any chosen share of the way they have gone.

So a record with a place and a small speed needs no ring, no trade and no names. What is kept is not its shape but its share of the distance. A sky needs no more, because all its distances grow too.

**Its clock.** The two laws of `E8Transitions.Redshift` differ in what a record counts.
* `light_speed`: a long wave without mass goes one hop for each unit of the time of the Hamiltonian.
* `clock_slow`: the phase at the place of a slow packet runs slow by `v²/2`, as own time does. A count of ticks does not change with the speed.
* `packet_shift`: so against such light the shift is `1 + v + v²/2`. **This is the law of own time and not the law of tick counts**, to the order that the slowing needs.

**What is read in.** The place is `i d/dκ`: this is the mean over sites for the amplitudes whose waves add up to the packet. Time is that of the Hamiltonian of the moving record, not a count of root ticks.
-/

noncomputable section
open Filter Topology Complex MeasureTheory
namespace ParticleSubstrate.Packet
open RecordMotion E8Action.Execution.MovingRecord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each momentum turns by its own energy. -/
def run (E : ℝ → ℝ) (φ : ℝ → H) (t κ : ℝ) : H := exp (((-(t * E κ) : ℝ) : ℂ) * I) • φ κ

/-- The size of the whole, over one round of the lattice momentum. -/
def weight (φ : ℝ → H) : ℝ := ∫ κ in (-Real.pi)..Real.pi, ‖φ κ‖ ^ 2

/-- The square of the distance from `a`, weighed by the packet. The place is `i d/dκ`. -/
def width (φ : ℝ → H) (a : ℝ) : ℝ := ∫ κ in (-Real.pi)..Real.pi, ‖deriv φ κ + ((a : ℂ) * I) • φ κ‖ ^ 2

theorem turn_norm (E : ℝ → ℝ) (φ : ℝ → H) (t κ : ℝ) : ‖run E φ t κ‖ = ‖φ κ‖ := by
  rw [run, norm_smul, norm_exp_ofReal_mul_I, one_mul]

/-- **The size is kept.** -/
theorem weight_kept (E : ℝ → ℝ) (φ : ℝ → H) (t : ℝ) : weight (run E φ t) = weight φ := by simp only [weight, turn_norm]

/-- The slope of the packet after a time. -/
theorem slope {E : ℝ → ℝ} {φ : ℝ → H} {v κ : ℝ} {d : H} (hE : HasDerivAt E v κ) (hφ : HasDerivAt φ d κ) (t : ℝ) :
    HasDerivAt (run E φ t) (exp (((-(t * E κ) : ℝ) : ℂ) * I) • (d - ((t * v : ℝ) * I : ℂ) • φ κ)) κ := by
  have a : HasDerivAt (fun κ => (((-(t * E κ) : ℝ) : ℂ) * I)) (((-(t * v) : ℝ) : ℂ) * I) κ := ((hE.const_mul t).neg.ofReal_comp).mul_const I
  refine (a.cexp.smul hφ).congr_deriv ?_
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast; ring

/-- **Each part keeps its speed.** From a point that goes with the speed `u`, the place of the part at `κ` has changed by `t (v − u)`. -/
theorem off_place {E : ℝ → ℝ} {φ : ℝ → H} {v κ : ℝ} (hE : HasDerivAt E v κ) (hφ : DifferentiableAt ℝ φ κ) (t a u : ℝ) :
    ‖deriv (run E φ t) κ + (((a + u * t : ℝ) : ℂ) * I) • run E φ t κ‖ = ‖(deriv φ κ + ((a : ℂ) * I) • φ κ) - ((t * (v - u) : ℝ) * I : ℂ) • φ κ‖ := by
  rw [(slope hE hφ.hasDerivAt t).deriv, run, smul_comm (((a + u * t : ℝ) : ℂ) * I), ← smul_add, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  congr 1
  push_cast
  module

/-- **How wide it gets.** -/
theorem width_bound {E v : ℝ → ℝ} {φ : ℝ → H} (hE : ∀ κ, HasDerivAt E (v κ) κ) (hv : Continuous v) (hφ : ContDiff ℝ 1 φ) {u σ : ℝ}
    (near : ∀ κ, φ κ ≠ 0 → |v κ - u| ≤ σ) (a t : ℝ) : width (run E φ t) (a + u * t) ≤ 2 * width φ a + 2 * σ ^ 2 * t ^ 2 * weight φ := by
  have c0 := hφ.continuous
  have c1 : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have p := Real.pi_pos
  unfold width weight
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · simp_rw [off_place (hE _) (hφ.differentiable one_ne_zero _)]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun κ _ => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · set x := deriv φ κ + ((a : ℂ) * I) • φ κ
      have b : ‖((t * (v κ - u) : ℝ) * I : ℂ) • φ κ‖ ^ 2 ≤ σ ^ 2 * t ^ 2 * ‖φ κ‖ ^ 2 := by
        by_cases z : φ κ = 0
        · simp [z]
        · have s : (v κ - u) ^ 2 ≤ σ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (near κ z) 2
          rw [norm_smul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_comm (σ ^ 2)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (sq_nonneg _)) (sq_nonneg _)
      have n := norm_sub_le x (((t * (v κ - u) : ℝ) * I : ℂ) • φ κ)
      have := norm_nonneg (x - ((t * (v κ - u) : ℝ) * I : ℂ) • φ κ)
      nlinarith [sq_nonneg (‖x‖ - ‖((t * (v κ - u) : ℝ) * I : ℂ) • φ κ‖)]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **The width stays a fixed share of the distance.** `D` is the speed at which the distance grows. If `2 σ² < η D²`, then from some time on the mean square of the width is below `η` times the square of the distance. -/
theorem sharp {E v : ℝ → ℝ} {φ : ℝ → H} (hE : ∀ κ, HasDerivAt E (v κ) κ) (hv : Continuous v) (hφ : ContDiff ℝ 1 φ) {u σ : ℝ}
    (near : ∀ κ, φ κ ≠ 0 → |v κ - u| ≤ σ) (size : 0 < weight φ) {D η : ℝ} (h : 2 * σ ^ 2 < η * D ^ 2) (a : ℝ) :
    ∀ᶠ t in atTop, width (run E φ t) (a + u * t) ≤ η * (D * t) ^ 2 * weight φ := by
  have g : 0 < (η * D ^ 2 - 2 * σ ^ 2) * weight φ := mul_pos (by linarith) size
  filter_upwards [(tendsto_pow_atTop (two_ne_zero)).eventually_ge_atTop (2 * width φ a / ((η * D ^ 2 - 2 * σ ^ 2) * weight φ))] with t ht
  rw [div_le_iff₀ g] at ht
  have := width_bound hE hv hφ near a t
  nlinarith

/-- The wave of the moving record at each momentum. -/
def mode (m κ : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (lightMode (Real.sin κ) m)

theorem mode_smooth {m : ℝ} (hm : m ≠ 0) : ContDiff ℝ 1 (mode m) := by
  have e : ContDiff ℝ 1 fun κ => lightEnergy (Real.sin κ) m := by
    unfold lightEnergy
    exact ((Real.contDiff_sin.pow 2).add contDiff_const).sqrt fun κ => by positivity
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const
  · exact (ofRealCLM.contDiff.comp e).sub (ofRealCLM.contDiff.comp Real.contDiff_sin)

theorem mode_ne {m : ℝ} (hm : m ≠ 0) (κ : ℝ) : mode m κ ≠ 0 := fun h =>
  (lightMode_both (Real.sin κ) m hm).1 (by simpa [mode] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h)

theorem speed_continuous {m : ℝ} (hm : m ≠ 0) : Continuous fun κ => speed κ m := by
  unfold speed energy lightEnergy
  exact (Real.continuous_sin.mul Real.continuous_cos).div (by fun_prop) fun κ => (energy_pos κ hm).ne'

/-- **Slow, and with a place.** For each mass, each speed `ε` and each share `η` there is a packet `A κ · mode` of the moving record with a speed below `ε`, and not zero, whose width stays below the share `η` of its way. -/
theorem slow_packet {m ε η : ℝ} (hm : 0 < m) (hε : 0 < ε) (hη : 0 < η) : ∃ (A : ℝ → ℝ) (u : ℝ), 0 < u ∧ u < ε ∧ 0 < weight (fun κ => A κ • mode m κ) ∧
    ∀ᶠ t in atTop, width (run (fun κ => energy κ m) (fun κ => A κ • mode m κ) t) (u * t) ≤ η * (u * t) ^ 2 * weight (fun κ => A κ • mode m κ) := by
  have c := speed_continuous hm.ne'
  have s0 : speed 0 m = 0 := by simp [speed]
  obtain ⟨δ, hδ, near0⟩ := Metric.continuous_iff.1 c 0 ε hε
  set κ₀ := min δ 1 / 2 with hκ
  have k0 : 0 < κ₀ := by positivity
  have k1 : κ₀ ≤ 1 / 2 := by have := min_le_right δ 1; linarith
  have k2 : κ₀ < δ := by have := min_le_left δ 1; linarith
  have pi := Real.pi_gt_three
  have u0 : 0 < speed κ₀ m := div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi k0 (by linarith)) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)) (energy_pos κ₀ hm.ne')
  have u1 : speed κ₀ m < ε := by
    have := near0 κ₀ (by rwa [Real.dist_eq, sub_zero, abs_of_pos k0])
    rw [s0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  set σ := √(η / 3) * speed κ₀ m
  have σ0 : 0 < σ := by positivity
  obtain ⟨r, hr, near1⟩ := Metric.continuous_iff.1 c κ₀ σ σ0
  set R := min r 1
  have R0 : 0 < R := by positivity
  let f : ContDiffBump κ₀ := ⟨R / 2, R, by positivity, by linarith⟩
  have sm : ContDiff ℝ 1 fun κ => f κ • mode m κ := f.contDiff.smul (mode_smooth hm.ne')
  have at0 : f κ₀ = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  have size : 0 < weight fun κ => f κ • mode m κ := by
    unfold weight
    refine intervalIntegral.integral_pos (by linarith) (sm.continuous.norm.pow 2).continuousOn (fun _ _ => sq_nonneg _) ⟨κ₀, ⟨by linarith, by linarith⟩, ?_⟩
    have := norm_pos_iff.2 (mode_ne hm.ne' κ₀)
    simp only [at0, one_smul]
    positivity
  refine ⟨f, speed κ₀ m, u0, u1, size, ?_⟩
  have := sharp (E := fun κ => energy κ m) (v := fun κ => speed κ m) (u := speed κ₀ m) (σ := σ) (D := speed κ₀ m) (η := η)
    (fun κ => speed_is_slope κ hm.ne') c sm (fun κ h => ?_) size ?_ 0
  · simpa using this
  · have hb : f κ ≠ 0 := fun z => h (by simp [z])
    have mem : κ ∈ Metric.ball κ₀ R := by
      have : κ ∈ Function.support f := hb
      rwa [f.support_eq] at this
    have := near1 κ (lt_of_lt_of_le (Metric.mem_ball.1 mem) (min_le_left _ _))
    rw [Real.dist_eq] at this
    exact this.le
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_pos hη (pow_pos u0 2)]

/-! ## Its clock -/

/-- A wave without mass goes one hop for each unit of this time, if it is long. -/
theorem light_speed : Tendsto (fun κ => speed κ 0) (𝓝[>] 0) (𝓝 1) := by
  have c : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  refine c.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with κ hκ
  have s := Real.sin_pos_of_pos_of_lt_pi hκ.1 hκ.2
  rw [speed, energy, lightEnergy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq s.le, mul_div_cancel_left₀ _ s.ne']

/-- **The clock of a slow packet runs slow as own time does.** The phase at the place of the packet turns at `m (1 − v²/2)`, up to smaller terms. A count of ticks would not change. -/
theorem clock_slow {m : ℝ} (hm : 0 < m) : Tendsto (fun κ => (1 - ownRate κ m / m) / speed κ m ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have ce : Continuous fun κ => energy κ m := by unfold energy lightEnergy; fun_prop
  have e0 : energy 0 m = m := by simp [energy, lightEnergy, Real.sqrt_sq hm.le]
  have te : Tendsto (fun κ => energy κ m) (𝓝[>] 0) (𝓝 m) := by simpa [e0] using (ce.tendsto 0).mono_left nhdsWithin_le_nhds
  have tc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have ts : Tendsto (fun κ : ℝ => Real.sin κ / κ) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope.mono_left (nhdsWithin_mono (s := Set.Ioi 0) 0 fun x hx => ne_of_gt (Set.mem_Ioi.1 hx))
    simpa [slope_fun_def_field] using h
  have t : Tendsto (fun κ => energy κ m / ((energy κ m + m) * Real.cos κ ^ 2) - (1 - Real.cos κ * (Real.sin κ / κ)⁻¹) * energy κ m / (m * Real.cos κ ^ 2)) (𝓝[>] 0)
      (𝓝 (m / ((m + m) * 1 ^ 2) - (1 - 1 * (1 : ℝ)⁻¹) * m / (m * 1 ^ 2))) :=
    (te.div ((te.add_const m).mul (tc.pow 2)) (by positivity)).sub (((tendsto_const_nhds.sub (tc.mul (ts.inv₀ one_ne_zero))).mul te).div (tendsto_const_nhds.mul (tc.pow 2)) (by positivity))
  have v : m / ((m + m) * 1 ^ 2) - (1 - 1 * (1 : ℝ)⁻¹) * m / (m * 1 ^ 2) = 1 / 2 := by field_simp; ring
  rw [v] at t
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with κ hκ
  have pi := Real.pi_gt_three
  have s := Real.sin_pos_of_pos_of_lt_pi hκ.1 (by linarith [hκ.2])
  have c := Real.cos_pos_of_mem_Ioo (x := κ) ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have e := energy_pos κ hm.ne'
  have q := energy_sq κ m
  have k := hκ.1
  have em : energy κ m + m ≠ 0 := by positivity
  unfold ownRate speed
  generalize energy κ m = E at *
  generalize Real.sin κ = S at *
  generalize Real.cos κ = C at *
  have f : E / ((E + m) * C ^ 2) = (E - m) * E / (S ^ 2 * C ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(E * C ^ 2)) * q
  rw [f]
  field_simp
  linear_combination q

/-- **So its shift is that of own time**, up to the second order. The source goes away at the speed `v`, and its beats come at `(1 + v)` over its rate. This is `1 + v + v²/2`. With tick counts it is `1 + v` (`E8Transitions.Redshift.tick_law`). -/
theorem packet_shift {m : ℝ} (hm : 0 < m) : Tendsto (fun κ => ((1 + speed κ m) / (ownRate κ m / m) - (1 + speed κ m)) / speed κ m ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have cs := speed_continuous hm.ne'
  have ce : Continuous fun κ => energy κ m := by unfold energy lightEnergy; fun_prop
  have e0 : energy 0 m = m := by simp [energy, lightEnergy, Real.sqrt_sq hm.le]
  have ts : Tendsto (fun κ => speed κ m) (𝓝[>] 0) (𝓝 0) := by simpa [speed] using (cs.tendsto 0).mono_left nhdsWithin_le_nhds
  have co : Continuous fun κ => ownRate κ m / m := by unfold ownRate; fun_prop
  have tr : Tendsto (fun κ => ownRate κ m / m) (𝓝[>] 0) (𝓝 1) := by simpa [ownRate, e0, hm.ne'] using (co.tendsto 0).mono_left nhdsWithin_le_nhds
  have t := ((ts.const_add 1).div tr one_ne_zero).mul (clock_slow hm)
  norm_num at t
  refine Tendsto.congr' ?_ (by norm_num; exact t)
  filter_upwards [tr.eventually_ne one_ne_zero] with κ h
  generalize ownRate κ m / m = w at h ⊢
  rw [← mul_div_assoc]
  congr 1
  field_simp

end ParticleSubstrate.Packet
