import E8Transitions.Observer
import E8Action.LightPrice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The shift of real light from a real record

`Redshift` and `Brightness` took one law for light and the record as a premise. Both laws are now known: light is the wave of the links at the price `1/3` (`E8Action.TickLight.same_cone`), and matter with the rest phase `μ` is the wave of `ForwardStep.pair`. Both have `cos ω = cos μ · mean k`, with `μ = 0` for light. So the shift can be computed, with no field equation put in.

Let `n` be any direction in space and `t` the momentum along it. `pace` is the slope of the phase, the speed in hops for each tick.
* `light_pace`: **long waves of light go `1/√3` of a hop for each tick, in every direction.** It is not one hop, as `Redshift.front` has it. This is only the unit of length: all laws there use the speed as a part of the speed of light.
* `clock_slow`: a slow record of the speed `b`, as a part of that of light, counts less by `(tan μ / 2μ) b²`. Own time has `b²/2`.
* `link_shift`: so the shift is `1 + b + (tan μ / 2μ) b²`.
* `reads`: **with no slowing an astronomer reads `q₀ = tan μ / μ − 1`.** `never_speeds`: this is more than zero for each `μ` below a quarter turn.

**What it means.** For small `μ` this is the law of own time, so `Brightness.reads_zero` stands. With one event for each refresh, `μ = 1/43`, the change is `0.0002`. **The exact law of light does not make a sky with no push look as if it speeds up.** What is left has the wrong sign.

**Premises:** those of `TickLight` and `ForwardStep.pair`, with the price `1/3`. This is the upper end of the prices that hold, and it is not one of them (`E8Action.ShortestWave`). Inside the window long waves are slower by up to `μ²/2` as a part of the speed, which is of the order of the terms `μ²/3` here. So the size of `q₀` is not settled at that order, and that it is small is. A spectral line follows the phase of its record at its place. Nodes start at one place and keep their steps, with no load. The dimming is `K²` in the distance (`Brightness.weaker`), used here to the first order only.
-/

noncomputable section
open Filter Topology Finset
namespace E8Transitions.LinkShift
open E8Action.ForwardStep

variable (n : Fin 3 → ℝ)

/-- The momentum `t` along `n`. -/
def along (t : ℝ) : Fin 3 → ℝ := fun j => t * n j

/-- The slope of the mean, with the sign changed. -/
def lift (t : ℝ) : ℝ := (∑ j, n j * Real.sin (t * n j)) / 3

theorem mean_deriv (t : ℝ) : HasDerivAt (fun t => mean (along n t)) (-lift n t) t := by
  have h (j : Fin 3) : HasDerivAt (fun t => Real.cos (t * n j)) (-Real.sin (t * n j) * n j) t := by
    simpa using ((hasDerivAt_id' t).mul_const (n j)).cos
  refine (((h 0).add (h 1)).add (h 2)).div_const 3 |>.congr_deriv ?_
  simp only [lift, Fin.sum_univ_three]; ring

/-- The speed in hops for each tick. -/
def pace (μ t : ℝ) : ℝ := Real.cos μ * lift n t / √(1 - (Real.cos μ * mean (along n t)) ^ 2)

/-- **It is the slope of the phase.** -/
theorem pace_is_slope {μ t : ℝ} (h1 : Real.cos μ * mean (along n t) ≠ 1) (h2 : Real.cos μ * mean (along n t) ≠ -1) :
    HasDerivAt (fun t => phase μ (along n t)) (pace n μ t) t := by
  refine ((Real.hasDerivAt_arccos h2 h1).comp t ((mean_deriv n t).const_mul (Real.cos μ))).congr_deriv ?_
  unfold pace; ring

variable {n}

theorem lift_small (hn : ∑ j, n j ^ 2 = 1) : Tendsto (fun t => lift n t / t) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h (j : Fin 3) : HasDerivAt (fun t => n j * Real.sin (t * n j)) (n j ^ 2) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (n j)).sin).const_mul (n j)
    simpa [sq] using this
  have d : HasDerivAt (lift n) (1 / 3) 0 := by
    have := (HasDerivAt.fun_sum fun j (_ : j ∈ univ) => h j).div_const 3
    rwa [hn] at this
  have := d.tendsto_slope_zero_right
  simpa [lift, div_eq_inv_mul] using this

theorem mean_small (hn : ∑ j, n j ^ 2 = 1) : Tendsto (fun t => (1 - mean (along n t)) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have s (j : Fin 3) : Tendsto (fun t : ℝ => 2 * (Real.sin (t * (n j / 2)) / t) ^ 2) (𝓝[>] 0) (𝓝 (2 * (n j / 2) ^ 2)) := by
    have d : HasDerivAt (fun t => Real.sin (t * (n j / 2))) (n j / 2) 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (n j / 2)).sin
    have := d.tendsto_slope_zero_right
    refine ((?_ : Tendsto (fun t : ℝ => Real.sin (t * (n j / 2)) / t) (𝓝[>] 0) (𝓝 (n j / 2))).pow 2).const_mul 2
    simpa [div_eq_inv_mul] using this
  have a := ((tendsto_finsetSum univ fun j _ => s j).div_const 3)
  have e : (∑ j, 2 * (n j / 2) ^ 2) / 3 = 1 / 6 := by
    have : ∑ j, 2 * (n j / 2) ^ 2 = (∑ j, n j ^ 2) / 2 := by rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    rw [this, hn]; norm_num
  rw [e] at a
  refine a.congr fun t => ?_
  have c (x : ℝ) : Real.cos (t * x) = 1 - 2 * Real.sin (t * (x / 2)) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub]; ring_nf
  simp only [mean, along, c, Fin.sum_univ_three, div_pow]
  ring

theorem mean_one : Tendsto (fun t => mean (along n t)) (𝓝[>] 0) (𝓝 1) := by
  have := (mean_deriv n 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [mean, along, show (1 + 1 + 1 : ℝ) / 3 = 1 by norm_num] using this

/-- **Light goes `1/√3` of a hop for each tick on long waves, in every direction.** -/
theorem light_pace (hn : ∑ j, n j ^ 2 = 1) : Tendsto (pace n 0) (𝓝[>] 0) (𝓝 (1 / √3)) := by
  have r : Tendsto (fun t => √((1 - mean (along n t)) / t ^ 2 * (1 + mean (along n t)))) (𝓝[>] 0) (𝓝 (√(1 / 6 * (1 + 1)))) :=
    ((mean_small hn).mul (mean_one.const_add 1)).sqrt
  have p : √(1 / 6 * (1 + 1) : ℝ) = 1 / √3 := by rw [show (1 / 6 * (1 + 1) : ℝ) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [p] at r
  have q := (lift_small hn).div r (by positivity)
  have v : (1 / 3 : ℝ) / (1 / √3) = 1 / √3 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    field_simp; nlinarith
  rw [v] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have e : (1 - mean (along n t)) / t ^ 2 * (1 + mean (along n t)) = (1 - mean (along n t) ^ 2) / t ^ 2 := by ring
  simp only [Pi.div_apply, pace, Real.cos_zero, one_mul, e, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]
  exact div_div_div_cancel_right₀ ht.ne' _ _

/-! ## A slow record -/

section record
variable {μ : ℝ}

theorem pace_small (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (fun t => pace n μ t / t) (𝓝[>] 0) (𝓝 (Real.cos μ / (3 * Real.sin μ))) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have r : Tendsto (fun t => √(1 - (Real.cos μ * mean (along n t)) ^ 2)) (𝓝[>] 0) (𝓝 (Real.sin μ)) := by
    have := (((mean_one (n := n)).const_mul (Real.cos μ)).pow 2).const_sub 1 |>.sqrt
    rwa [mul_one, show 1 - Real.cos μ ^ 2 = Real.sin μ ^ 2 by linarith [Real.sin_sq_add_cos_sq μ], Real.sqrt_sq s.le] at this
  have q := ((lift_small hn).const_mul (Real.cos μ)).div r s.ne'
  rw [show Real.cos μ * (1 / 3) / Real.sin μ = Real.cos μ / (3 * Real.sin μ) by field_simp] at q
  refine q.congr fun t => ?_
  simp only [Pi.div_apply, pace]; ring

theorem phase_small (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (fun t => (phase μ (along n t) - μ) / t ^ 2) (𝓝[>] 0) (𝓝 (Real.cos μ / (6 * Real.sin μ))) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have c1 : Real.cos μ < 1 := by nlinarith [Real.sin_sq_add_cos_sq μ]
  have a : Real.arccos (Real.cos μ) = μ := Real.arccos_cos h0.le (by linarith [Real.pi_pos])
  have d := (Real.hasDerivAt_arccos (x := Real.cos μ) (by linarith) c1.ne).tendsto_slope
  rw [show 1 - Real.cos μ ^ 2 = Real.sin μ ^ 2 by linarith [Real.sin_sq_add_cos_sq μ], Real.sqrt_sq s.le] at d
  have low : ∀ᶠ t in 𝓝[>] (0 : ℝ), mean (along n t) < 1 := by
    filter_upwards [(mean_small hn).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)), self_mem_nhdsWithin] with t h (ht : 0 < t)
    have := (div_pos_iff_of_pos_right (pow_pos ht 2)).1 h
    linarith
  have y : Tendsto (fun t => Real.cos μ * mean (along n t)) (𝓝[>] 0) (𝓝[≠] (Real.cos μ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (mean_one (n := n)).const_mul (Real.cos μ), low.mono fun t h => ?_⟩
    exact (by nlinarith : Real.cos μ * mean (along n t) < Real.cos μ).ne
  have q := (d.comp y).mul ((mean_small hn).const_mul (-Real.cos μ))
  rw [show -(1 / Real.sin μ) * (-Real.cos μ * (1 / 6)) = Real.cos μ / (6 * Real.sin μ) by field_simp] at q
  refine q.congr' ?_
  filter_upwards [low, self_mem_nhdsWithin] with t h (ht : 0 < t)
  have z : mean (along n t) - 1 ≠ 0 := by linarith
  simp only [Function.comp, slope_def_field, a, phase]
  rw [show Real.cos μ * mean (along n t) - Real.cos μ = Real.cos μ * (mean (along n t) - 1) by ring]
  have := c.ne'
  field_simp
  ring

/-- The speed as a part of that of light. -/
def part (n : Fin 3 → ℝ) (μ t : ℝ) : ℝ := √3 * pace n μ t

/-- The phase for each tick at the place of the record, over the phase at rest. -/
def clock (n : Fin 3 → ℝ) (μ t : ℝ) : ℝ := (phase μ (along n t) - t * pace n μ t) / μ

theorem part_small (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (part n μ) (𝓝[>] 0) (𝓝[>] 0) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have p := pace_small hn h0 h1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (p.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul √3
    rw [mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [part, id, div_mul_cancel₀ _ ht.ne']
  · filter_upwards [p.eventually (lt_mem_nhds (by positivity)), self_mem_nhdsWithin] with t h (ht : 0 < t)
    exact mul_pos (by positivity) ((div_pos_iff_of_pos_right ht).1 h)

/-- **A slow record counts less by `(tan μ / 2μ) b²`.** -/
theorem clock_slow (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) :
    Tendsto (fun t => (1 - clock n μ t) / part n μ t ^ 2) (𝓝[>] 0) (𝓝 (Real.tan μ / (2 * μ))) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have p := pace_small hn h0 h1
  have q := ((p.sub (phase_small hn h0 h1)).div_const μ).div ((p.pow 2).const_mul 3) (by positivity)
  have e : (Real.cos μ / (3 * Real.sin μ) - Real.cos μ / (6 * Real.sin μ)) / μ / (3 * (Real.cos μ / (3 * Real.sin μ)) ^ 2) = Real.tan μ / (2 * μ) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [e] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.1 (part_small hn h0 h1)).2] with t (ht : 0 < t) (hb : 0 < part n μ t)
  have v : pace n μ t ≠ 0 := fun h => by simp [part, h] at hb
  have r : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Pi.div_apply, clock, part, mul_pow, r]
  field_simp
  ring

/-- The shift of light from a record that goes away. -/
def shift (n : Fin 3 → ℝ) (μ t : ℝ) : ℝ := (1 + part n μ t) / clock n μ t

theorem clock_one (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (clock n μ) (𝓝[>] 0) (𝓝 1) := by
  have b := tendsto_nhdsWithin_iff.1 (part_small hn h0 h1)
  have := ((clock_slow hn h0 h1).mul (b.1.pow 2)).const_sub 1
  rw [zero_pow two_ne_zero, mul_zero, sub_zero] at this
  refine this.congr' (b.2.mono fun t (h : 0 < part n μ t) => ?_)
  field_simp; ring

/-- **The shift is `1 + b + (tan μ / 2μ) b²`.** -/
theorem link_shift (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) :
    Tendsto (fun t => (shift n μ t - (1 + part n μ t)) / part n μ t ^ 2) (𝓝[>] 0) (𝓝 (Real.tan μ / (2 * μ))) := by
  have b := (tendsto_nhdsWithin_iff.1 (part_small hn h0 h1)).1
  have c := clock_one hn h0 h1
  have q := ((clock_slow hn h0 h1).mul (b.const_add 1)).div c one_ne_zero
  rw [add_zero, mul_one, div_one] at q
  refine q.congr' ?_
  filter_upwards [c.eventually (lt_mem_nhds one_pos)] with t h
  simp only [Pi.div_apply, shift]
  field_simp

/-- **What an astronomer reads.** The light left at the age `1/(1 + b)`, at the distance `b/(1 + b)`, and dims as if that were `K²` times as large. -/
theorem reads (hn : ∑ j, n j ^ 2 = 1) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) :
    Tendsto (fun t => (shift n μ t ^ 2 * (part n μ t / (1 + part n μ t)) - (shift n μ t - 1)) / (shift n μ t - 1) ^ 2) (𝓝[>] 0) (𝓝 (1 - Real.tan μ / (2 * μ))) ∧
      Observer.read (1 - Real.tan μ / (2 * μ)) = Real.tan μ / μ - 1 := by
  refine ⟨?_, by unfold Observer.read; field_simp; ring⟩
  obtain ⟨b, pos⟩ := tendsto_nhdsWithin_iff.1 (part_small hn h0 h1)
  have c := clock_one hn h0 h1
  have w := link_shift hn h0 h1
  set T := Real.tan μ / (2 * μ)
  -- `z / b → 1`
  have z : Tendsto (fun t => 1 + (shift n μ t - (1 + part n μ t)) / part n μ t ^ 2 * part n μ t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (w.mul b).const_add 1
  -- the top over `b²`
  have k : Tendsto (shift n μ) (𝓝[>] 0) (𝓝 1) := by
    have := (b.const_add 1).div c one_ne_zero
    rw [add_zero, div_one] at this
    exact this
  have u : Tendsto (fun t => ((1 + (shift n μ t - (1 + part n μ t)) / part n μ t ^ 2 * part n μ t) * (shift n μ t + 1) - 1) / (1 + part n μ t) - (shift n μ t - (1 + part n μ t)) / part n μ t ^ 2) (𝓝[>] 0) (𝓝 (1 - T)) := by
    have := (((z.mul (k.add_const 1)).sub_const 1).div (b.const_add 1) (by norm_num)).sub w
    simpa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using this
  have q := u.div (z.pow 2) (by norm_num)
  rw [one_pow, div_one] at q
  refine q.congr' ?_
  filter_upwards [pos, z.eventually (lt_mem_nhds one_pos)] with t (h : 0 < part n μ t) hz
  simp only [Pi.div_apply]
  generalize part n μ t = β at *
  generalize shift n μ t = K at *
  have e : K - 1 = β * (1 + (K - (1 + β)) / β ^ 2 * β) := by field_simp; ring
  have z0 : K - 1 ≠ 0 := by rw [e]; positivity
  have z1 : 1 + (K - (1 + β)) / β ^ 2 * β = (K - 1) / β := by field_simp; ring
  rw [z1]
  field_simp
  ring

/-- **It never looks as if it speeds up.** -/
theorem never_speeds (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : 0 < Real.tan μ / μ - 1 := by
  rw [sub_pos, lt_div_iff₀ h0, one_mul]; exact Real.lt_tan h0 h1
end record

end E8Transitions.LinkShift
