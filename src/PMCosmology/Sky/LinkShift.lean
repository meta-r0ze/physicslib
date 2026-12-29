import PMCosmology.Sky.Observer
import E8Action.Link.LightPrice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The shift of real light from a real record

`Redshift` and `PMCosmology.Brightness` took one law for light and the record as a premise. Both laws are now known: light is the wave of the links at a price `g` (`E8Action.TickLight`), and matter with the rest phase `μ` is the wave of `ForwardStep.pair`. So the shift can be computed, with no field equation put in.

Let `n` be any direction in space and `t` the momentum along it. `pace` is the slope of the phase, the speed in hops for each tick.
* `ray_is_light`, `light_speed`: **long waves of light go `√g` of a hop for each tick, in every direction.** This is the unit of speed: `part` is the speed of the record as a part of it. `light_pace`: at `g = 1/3` it is `1/√3`, and light is the wave of matter with no rest phase.
* `clock_slow`: a slow record of the speed `b`, as a part of that of light, counts less by `(3g tan μ / 2μ) b²`. Own time has `b²/2`.
* `link_shift`: so the shift is `1 + b + (3g tan μ / 2μ) b²`.
* `reads`: **with no slowing an astronomer reads `q₀ = 3g tan μ / μ − 1`** (`seen`).

**What is compared.** The line of a record that goes away is compared with the line of the same kind of record at rest here. So `μ` is the rest phase of the record that sends, and the one that looks needs none of its own: it only counts, and a common factor of its clock drops out (`Observer.units`). The distance is the time of the light times its speed `√g`, so `g` enters only by the unit of speed.

**The window of prices** is `cos² ν / 3 ≤ g < 1/3`, with `ν` the rest phase of the lightest charge (`E8Action.LightPrice.gives_off`, `ShortestWave.all_held`).

| Case | `q₀` | Lean |
| --- | --- | --- |
| The end `g = 1/3`, which is not in the window | `tan μ/μ − 1`, more than zero | `never_speeds` |
| Any price in it | From `cos² ν · tan μ/μ − 1` up to `tan μ/μ − 1` without the end, and not below `−sin² ν` | `seen_range` |
| The record is the lightest charge, `ν = μ` | From `sin 2μ/2μ − 1` | `seen_own` |
| The sign | Below zero exactly for `3g < μ / tan μ` | `seen_sign` |
| `ν = μ` | **Both signs are in the window** | `both_signs` |
| A record that is heavy enough | Never below zero, exactly if `μ / tan μ ≤ cos² ν` | `heavy_never` |
| Small rest phases, `ν = r μ` | The lower end goes as `(1/3 − r²) μ²`, the upper as `μ²/3` | `seen_small` |

**So "it never looks as if it speeds up" holds at the end `1/3` and not in the window.** The size stays small: with one event for each refresh, `μ = ν = 1/43`, `q₀` is between `−0.0004` and `0.0002`. **The law of light does not make a sky with no push look as if it speeds up by more than this.**

**Premises:** those of `TickLight` and `ForwardStep.pair`, for free waves of both. A spectral line follows the phase of its record at its place. Nodes start at one place and keep their steps, with no load. The dimming by `K²` is that of `PMCosmology.Brightness`, which uses a source with no preferred direction at rest. No value of `g`, `μ` or `ν` is chosen here.
-/

noncomputable section
open Filter Topology Finset
namespace PMCosmology.LinkShift
open E8Transitions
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

/-! ## Light at the price `g` -/

/-- The phase of a wave of light for each tick, at the price `g`. -/
def ray (g : ℝ) (n : Fin 3 → ℝ) (t : ℝ) : ℝ := Real.arccos (1 - 3 * g * (1 - mean (along n t)))

open E8Action in
/-- **It is the wave of the links**: the phase that `TickLight.goes` asks for. -/
theorem ray_is_light {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1 / 3) (n : Fin 3 → ℝ) (t : ℝ) : 4 * Real.sin (ray g n t / 2) ^ 2 = g * TickLight.size (along n t) := by
  have m := LightPrice.mean_le (along n t)
  have h (x : ℝ) : 4 * Real.sin (x / 2) ^ 2 = 2 * (1 - Real.cos x) := by rw [Real.sin_sq_eq_half_sub]; ring_nf
  have a := mul_nonneg g0 (sub_nonneg.2 m.1)
  have b : g * (1 - mean (along n t)) ≤ 1 / 3 * 2 := mul_le_mul g1 (by linarith [m.2]) (sub_nonneg.2 m.1) (by norm_num)
  have sz : TickLight.size (along n t) = 6 * (1 - mean (along n t)) := by
    have h' (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by linarith [h x]
    simp only [TickLight.size, mean, h', Fin.sum_univ_three]; ring
  rw [h, ray, Real.cos_arccos (by linarith) (by linarith), sz]; ring

/-- Its speed in hops for each tick. -/
def glide (g : ℝ) (n : Fin 3 → ℝ) (t : ℝ) : ℝ := 3 * g * lift n t / √(1 - (1 - 3 * g * (1 - mean (along n t))) ^ 2)

/-- **It is the slope of the phase.** -/
theorem glide_is_slope (n : Fin 3 → ℝ) {g t : ℝ} (h1 : 1 - 3 * g * (1 - mean (along n t)) ≠ 1) (h2 : 1 - 3 * g * (1 - mean (along n t)) ≠ -1) : HasDerivAt (ray g n) (glide g n t) t := by
  have d : HasDerivAt (fun t => 1 - 3 * g * (1 - mean (along n t))) (3 * g * -lift n t) t :=
    ((((mean_deriv n t).const_sub 1).const_mul (3 * g)).const_sub 1).congr_deriv (by ring)
  refine ((Real.hasDerivAt_arccos h2 h1).comp t d).congr_deriv ?_
  unfold glide; ring

/-- **Long waves of light go `√g` of a hop for each tick, in every direction.** -/
theorem light_speed {g : ℝ} (g0 : 0 < g) (hn : ∑ j, n j ^ 2 = 1) : Tendsto (glide g n) (𝓝[>] 0) (𝓝 √g) := by
  have r : Tendsto (fun t => √(3 * g * ((1 - mean (along n t)) / t ^ 2) * (2 - 3 * g * (1 - mean (along n t))))) (𝓝[>] 0) (𝓝 √g) := by
    have := (((mean_small hn).const_mul (3 * g)).mul (((mean_one (n := n)).const_sub 1 |>.const_mul (3 * g)).const_sub 2)).sqrt
    rwa [show 3 * g * (1 / 6) * (2 - 3 * g * (1 - 1)) = g by ring] at this
  have q := ((lift_small hn).const_mul (3 * g)).div r (Real.sqrt_pos.2 g0).ne'
  rw [show 3 * g * (1 / 3) = g by ring, Real.div_sqrt] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have e : 3 * g * ((1 - mean (along n t)) / t ^ 2) * (2 - 3 * g * (1 - mean (along n t))) = (1 - (1 - 3 * g * (1 - mean (along n t))) ^ 2) / t ^ 2 := by ring
  simp only [Pi.div_apply, glide, e, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [show 3 * g * (lift n t / t) = 3 * g * lift n t / t by ring]
  exact div_div_div_cancel_right₀ ht.ne' _ _

/-- **At the price `1/3` it is `1/√3`**, and light is the wave of matter with no rest phase. -/
theorem light_pace (hn : ∑ j, n j ^ 2 = 1) : glide (1 / 3) n = pace n 0 ∧ Tendsto (pace n 0) (𝓝[>] 0) (𝓝 (1 / √3)) := by
  have e : glide (1 / 3) n = pace n 0 := by
    funext t; unfold glide pace
    rw [Real.cos_zero, show 1 - 3 * (1 / 3 : ℝ) * (1 - mean (along n t)) = 1 * mean (along n t) by ring]; ring
  refine ⟨e, ?_⟩
  have := light_speed (g := 1 / 3) (by norm_num) hn
  rwa [e, Real.sqrt_div zero_le_one, Real.sqrt_one] at this

/-! ## A slow record -/

section record
variable {μ g : ℝ}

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

/-- The speed as a part of that of long waves of light, `√g` (`light_speed`). -/
def part (g : ℝ) (n : Fin 3 → ℝ) (μ t : ℝ) : ℝ := pace n μ t / √g

/-- The phase for each tick at the place of the record, over the phase at rest. -/
def clock (n : Fin 3 → ℝ) (μ t : ℝ) : ℝ := (phase μ (along n t) - t * pace n μ t) / μ

theorem part_small (hn : ∑ j, n j ^ 2 = 1) (g0 : 0 < g) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (part g n μ) (𝓝[>] 0) (𝓝[>] 0) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have p := pace_small hn h0 h1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (p.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const √g
    rw [mul_zero, zero_div] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [part, id, div_mul_cancel₀ _ ht.ne']
  · filter_upwards [p.eventually (lt_mem_nhds (by positivity)), self_mem_nhdsWithin] with t h (ht : 0 < t)
    exact div_pos ((div_pos_iff_of_pos_right ht).1 h) (Real.sqrt_pos.2 g0)

/-- **A slow record counts less by `(3g tan μ / 2μ) b²`.** -/
theorem clock_slow (hn : ∑ j, n j ^ 2 = 1) (g0 : 0 < g) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) :
    Tendsto (fun t => (1 - clock n μ t) / part g n μ t ^ 2) (𝓝[>] 0) (𝓝 (3 * g * Real.tan μ / (2 * μ))) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have p := pace_small hn h0 h1
  have q := ((p.sub (phase_small hn h0 h1)).div_const μ).div ((p.pow 2).div_const g) (by positivity)
  have e : (Real.cos μ / (3 * Real.sin μ) - Real.cos μ / (6 * Real.sin μ)) / μ / ((Real.cos μ / (3 * Real.sin μ)) ^ 2 / g) = 3 * g * Real.tan μ / (2 * μ) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [e] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.1 (part_small hn g0 h0 h1)).2] with t (ht : 0 < t) (hb : 0 < part g n μ t)
  have v : pace n μ t ≠ 0 := fun h => by simp [part, h] at hb
  have r : √g ^ 2 = g := Real.sq_sqrt g0.le
  simp only [Pi.div_apply, clock, part, div_pow, r]
  field_simp
  ring

/-- The shift of light from a record that goes away. -/
def shift (g : ℝ) (n : Fin 3 → ℝ) (μ t : ℝ) : ℝ := (1 + part g n μ t) / clock n μ t

theorem clock_one (hn : ∑ j, n j ^ 2 = 1) (g0 : 0 < g) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (clock n μ) (𝓝[>] 0) (𝓝 1) := by
  have b := tendsto_nhdsWithin_iff.1 (part_small hn g0 h0 h1)
  have := ((clock_slow hn g0 h0 h1).mul (b.1.pow 2)).const_sub 1
  rw [zero_pow two_ne_zero, mul_zero, sub_zero] at this
  refine this.congr' (b.2.mono fun t (h : 0 < part g n μ t) => ?_)
  field_simp; ring

/-- **The shift is `1 + b + (3g tan μ / 2μ) b²`.** -/
theorem link_shift (hn : ∑ j, n j ^ 2 = 1) (g0 : 0 < g) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) :
    Tendsto (fun t => (shift g n μ t - (1 + part g n μ t)) / part g n μ t ^ 2) (𝓝[>] 0) (𝓝 (3 * g * Real.tan μ / (2 * μ))) := by
  have b := (tendsto_nhdsWithin_iff.1 (part_small hn g0 h0 h1)).1
  have c := clock_one hn g0 h0 h1
  have q := ((clock_slow hn g0 h0 h1).mul (b.const_add 1)).div c one_ne_zero
  rw [add_zero, mul_one, div_one] at q
  refine q.congr' ?_
  filter_upwards [c.eventually (lt_mem_nhds one_pos)] with t h
  simp only [Pi.div_apply, shift]
  field_simp

/-- The slowing that is read, with nothing that slows. -/
def seen (g μ : ℝ) : ℝ := 3 * g * Real.tan μ / μ - 1

/-- **What an astronomer reads.** The light left at the age `1/(1 + b)`, at the distance `b/(1 + b)`, and dims as if that were `K²` times as large. -/
theorem reads (hn : ∑ j, n j ^ 2 = 1) (g0 : 0 < g) (h0 : 0 < μ) (h1 : μ < Real.pi / 2) :
    Tendsto (fun t => (shift g n μ t ^ 2 * (part g n μ t / (1 + part g n μ t)) - (shift g n μ t - 1)) / (shift g n μ t - 1) ^ 2) (𝓝[>] 0) (𝓝 (1 - 3 * g * Real.tan μ / (2 * μ))) ∧
      Observer.read (1 - 3 * g * Real.tan μ / (2 * μ)) = seen g μ := by
  refine ⟨?_, by unfold Observer.read seen; field_simp; ring⟩
  obtain ⟨b, pos⟩ := tendsto_nhdsWithin_iff.1 (part_small hn g0 h0 h1)
  have c := clock_one hn g0 h0 h1
  have w := link_shift hn g0 h0 h1
  set T := 3 * g * Real.tan μ / (2 * μ)
  -- `z / b → 1`
  have z : Tendsto (fun t => 1 + (shift g n μ t - (1 + part g n μ t)) / part g n μ t ^ 2 * part g n μ t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (w.mul b).const_add 1
  -- the top over `b²`
  have k : Tendsto (shift g n μ) (𝓝[>] 0) (𝓝 1) := by
    have := (b.const_add 1).div c one_ne_zero
    rw [add_zero, div_one] at this
    exact this
  have u : Tendsto (fun t => ((1 + (shift g n μ t - (1 + part g n μ t)) / part g n μ t ^ 2 * part g n μ t) * (shift g n μ t + 1) - 1) / (1 + part g n μ t) - (shift g n μ t - (1 + part g n μ t)) / part g n μ t ^ 2) (𝓝[>] 0) (𝓝 (1 - T)) := by
    have := (((z.mul (k.add_const 1)).sub_const 1).div (b.const_add 1) (by norm_num)).sub w
    simpa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using this
  have q := u.div (z.pow 2) (by norm_num)
  rw [one_pow, div_one] at q
  refine q.congr' ?_
  filter_upwards [pos, z.eventually (lt_mem_nhds one_pos)] with t (h : 0 < part g n μ t) hz
  simp only [Pi.div_apply]
  generalize part g n μ t = β at *
  generalize shift g n μ t = K at *
  have e : K - 1 = β * (1 + (K - (1 + β)) / β ^ 2 * β) := by field_simp; ring
  have z0 : K - 1 ≠ 0 := by rw [e]; positivity
  have z1 : 1 + (K - (1 + β)) / β ^ 2 * β = (K - 1) / β := by field_simp; ring
  rw [z1]
  field_simp
  ring

/-- `tan μ / μ` is more than one. -/
theorem tan_over (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : 1 < Real.tan μ / μ := by
  rw [lt_div_iff₀ h0, one_mul]; exact Real.lt_tan h0 h1

/-- **At the price `1/3` it never looks as if it speeds up.** This is for that price alone. -/
theorem never_speeds (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : seen (1 / 3) μ = Real.tan μ / μ - 1 ∧ 0 < seen (1 / 3) μ := by
  have e : seen (1 / 3) μ = Real.tan μ / μ - 1 := by unfold seen; ring
  exact ⟨e, by rw [e]; linarith [tan_over h0 h1]⟩

/-! ## In the window of prices -/

/-- **The sign.** It looks as if it speeds up exactly below the price `μ / (3 tan μ)`. -/
theorem seen_sign (h0 : 0 < μ) (h1 : μ < Real.pi / 2) (g : ℝ) : (seen g μ < 0 ↔ 3 * g < μ / Real.tan μ) ∧ (seen g μ = 0 ↔ 3 * g = μ / Real.tan μ) := by
  have t : 0 < Real.tan μ := h0.trans (Real.lt_tan h0 h1)
  unfold seen
  constructor
  · rw [sub_neg, div_lt_one h0, lt_div_iff₀ t]
  · rw [sub_eq_zero, div_eq_one_iff_eq h0.ne', eq_div_iff t.ne']

/-- **The range.** `ν` is the rest phase of the lightest charge, which gives the lower end of the prices (`LightPrice.gives_off`). `μ` is that of the record whose lines are read. -/
theorem seen_range {ν : ℝ} (h0 : 0 < μ) (h1 : μ < Real.pi / 2) (low : Real.cos ν ^ 2 / 3 ≤ g) (up : g < 1 / 3) :
    Real.cos ν ^ 2 * (Real.tan μ / μ) - 1 ≤ seen g μ ∧ seen g μ < Real.tan μ / μ - 1 ∧ -Real.sin ν ^ 2 ≤ seen g μ := by
  have t := tan_over h0 h1
  have e : seen g μ = 3 * g * (Real.tan μ / μ) - 1 := by unfold seen; ring
  rw [e]
  have a : Real.cos ν ^ 2 * (Real.tan μ / μ) ≤ 3 * g * (Real.tan μ / μ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨by linarith, by nlinarith, ?_⟩
  have := Real.sin_sq_add_cos_sq ν
  nlinarith [sq_nonneg (Real.cos ν)]

/-- **If the record is the lightest charge itself**, the lower end is `sin 2μ / 2μ − 1`. -/
theorem seen_own (h0 : 0 < μ) (h1 : μ < Real.pi / 2) (low : Real.cos μ ^ 2 / 3 ≤ g) (up : g < 1 / 3) : Real.sin (2 * μ) / (2 * μ) - 1 ≤ seen g μ ∧ seen g μ < Real.tan μ / μ - 1 := by
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have r := seen_range h0 h1 low up
  have e : Real.cos μ ^ 2 * (Real.tan μ / μ) = Real.sin (2 * μ) / (2 * μ) := by rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp
  rw [e] at r
  exact ⟨r.1, r.2.1⟩

/-- **Then both signs are in the window**, for each rest phase: the price at which the sign changes is inside it. -/
theorem both_signs (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Real.cos μ ^ 2 / 3 < μ / Real.tan μ / 3 ∧ μ / Real.tan μ / 3 < 1 / 3 ∧ seen (Real.cos μ ^ 2 / 3) μ < 0 ∧ seen (μ / Real.tan μ / 3) μ = 0 := by
  have t : 0 < Real.tan μ := h0.trans (Real.lt_tan h0 h1)
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have s : Real.sin (2 * μ) < 2 * μ := Real.sin_lt (by linarith)
  have k : Real.cos μ ^ 2 < μ / Real.tan μ := by
    rw [lt_div_iff₀ t, Real.tan_eq_sin_div_cos]
    rw [Real.sin_two_mul] at s
    have : Real.cos μ ^ 2 * (Real.sin μ / Real.cos μ) = Real.sin μ * Real.cos μ := by field_simp
    rw [this]; linarith
  refine ⟨by linarith, ?_, (seen_sign h0 h1 _).1.2 (by linarith), (seen_sign h0 h1 _).2.2 (by ring)⟩
  have : μ / Real.tan μ < 1 := (div_lt_one t).2 (Real.lt_tan h0 h1)
  linarith

/-- **If the record is heavier than the lightest charge** by enough, no price in the window looks like speeding up. This is so exactly if `μ / tan μ ≤ cos² ν`. -/
theorem heavy_never {ν : ℝ} (h0 : 0 < μ) (h1 : μ < Real.pi / 2) (hν : Real.sin ν ≠ 0) : (∀ g, Real.cos ν ^ 2 / 3 ≤ g → g < 1 / 3 → 0 ≤ seen g μ) ↔ μ / Real.tan μ ≤ Real.cos ν ^ 2 := by
  constructor
  · intro h
    by_contra k
    push Not at k
    have : Real.cos ν ^ 2 < 1 := by have := Real.sin_sq_add_cos_sq ν; have : 0 < Real.sin ν ^ 2 := by positivity
                                    linarith
    exact absurd ((seen_sign h0 h1 (Real.cos ν ^ 2 / 3)).1.2 (by linarith)) (not_lt.2 (h _ le_rfl (by linarith)))
  · intro h g low _
    by_contra k
    have := (seen_sign h0 h1 g).1.1 (not_le.1 k)
    linarith

/-! ## Small rest phases -/

theorem sin_less : Tendsto (fun x : ℝ => (Real.sin x - x * Real.cos x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z)
  filter_upwards [self_mem_nhdsWithin, z.eventually (gt_mem_nhds one_pos)] with x (h0 : 0 < x) (h1 : x < 1)
  have a := abs_le.1 (Real.sin_bound (x := x) (by rw [abs_of_pos h0]; exact h1.le))
  have b := abs_le.1 (Real.cos_bound (x := x) (by rw [abs_of_pos h0]; exact h1.le))
  rw [abs_of_pos h0] at a b
  have x3 : 0 < x ^ 3 := by positivity
  have x4 : 0 < x ^ 4 := by positivity
  have x5 : x * x ^ 4 ≤ x ^ 4 := by nlinarith
  rw [Real.dist_eq, show (Real.sin x - x * Real.cos x) / x ^ 3 - 1 / 3 = (Real.sin x - x * Real.cos x - x ^ 3 / 3) / x ^ 3 by field_simp, abs_div, abs_of_pos x3, div_le_iff₀ x3, abs_le]
  have m1 := mul_le_mul_of_nonneg_left b.1 h0.le
  have m2 := mul_le_mul_of_nonneg_left b.2 h0.le
  constructor <;> nlinarith

/-- **For small rest phases** the lower end goes as `(1/3 − r²) μ²`, if the lightest charge has `r` times the rest phase of the record. With `r = 1` it is `−2μ²/3`, and with `r = 0` it is the upper end, `μ²/3`. So the sign can be negative only for `r > 1/√3`. -/
theorem seen_small (r : ℝ) : Tendsto (fun x : ℝ => (Real.cos (r * x) ^ 2 * (Real.tan x / x) - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 3 - r ^ 2)) := by
  have z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have c (a : ℝ) : Tendsto (fun x : ℝ => Real.cos (a * x)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_cos.comp (continuous_const_mul a)).tendsto 0
    simp only [Function.comp, mul_zero, Real.cos_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have s : Tendsto (fun x : ℝ => Real.sin (r * x) / x) (𝓝[>] 0) (𝓝 r) := by
    have d : HasDerivAt (fun x => Real.sin (r * x)) r 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul r).sin
    have := d.tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using this
  have c1 := c 1
  simp only [one_mul] at c1
  have q := (((c r).pow 2).mul (sin_less.div c1 one_ne_zero)).sub (s.pow 2)
  rw [one_pow, one_mul, div_one] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin, c1.eventually (lt_mem_nhds one_pos)] with x (h0 : 0 < x) hc
  have t := Real.sin_sq_add_cos_sq (r * x)
  simp only [Pi.div_apply]
  rw [Real.tan_eq_sin_div_cos]
  have h0' := h0.ne'
  have hc' := hc.ne'
  field_simp
  linear_combination (-(x * Real.cos x)) * t
end record

end PMCosmology.LinkShift
