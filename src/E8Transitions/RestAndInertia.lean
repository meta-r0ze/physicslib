import E8Transitions.OpenRoom
import E8Transitions.RootHop

/-!
# Is the rest rate also what resists a push?

A record of matter has two numbers that are both called mass. One is its rate at rest, `m`. The other says how much its rate goes up if it moves, and so how it answers a push. A record in a slope of the free share is pulled by the first and resists by the second. If the two are not one, heavy and light records do not fall alike.

**1. In the step of matter as it is they are not one.**
* `moving`: for a small turn `q` the square of the rate goes up by `(32 + 8 m) q²`, with `m` in prices of a hop, and not by `32 q²`.
* `resists`: so the inertia is `m/(1 + m/4)`. **A record falls `1 + m/4` times as fast as a light one.** It is the same `4 + m` as in `OneNumber.pair_level`. By number a spread record on a line does the same (`tools/spread_record.py`, with the factor `1 + m/f` of its own hop). At a load it is `1 + m/(4f)`.
* The reason: the even part of a hop and the rest term stand at the same matrix. So the square has the cross term `2 · m · 4 q²`.

**Against the data.** Titanium and platinum fall alike to about `3 · 10⁻¹⁵` (MICROSCOPE). They have parts of their mass in electrons that differ by `3 · 10⁻⁵`. If the electron alone has this factor, its `m` is less than about `10⁻⁹` prices of a hop. With `43` ticks for one radian of rest and light at one hop for a tick at most, `m` is more than `0.1`. **So this step, this tick and a speed limit of one hop do not go together.**

**2. A way out in the same rule.** `RootHop.even_forced` asks that the even part of a hop has the size of the odd part. It does not ask that it stands at the matrix of rest.
* `fifth_apart`: there is a fifth matrix that is as independent of the three directions as `beta`, and independent of `beta` too.
* `fifth_undone`: with it at the even part, a hop done twice is undone just as before.
* `apart_square`: rest at `beta` and the even part at `fifth`: then the square of the rate is `|V|² + e² + m²`, with no cross term.
* `moving_apart`: **then the inertia is the rest rate, exactly, for each `m`.** All records fall alike, and the level of a pair of `OneNumber` would have `4` for `4 + m`.
* `between`: at an angle `θ` between the two the factor is `1 + (m/4) cos θ`. So only a right angle does it.
* The price: a mirror that turns the three directions and keeps rest turns the sign of `fifth` (`mirror`). So the step then tells left from right in its short waves.

**What is not shown.** That E8 puts the two at a right angle. `MirrorAndRest.one_line` speaks against it: a mirror that keeps both puts them on one line. The step of matter in the other modules is not changed.
-/

noncomputable section
namespace E8Transitions.RestAndInertia
open Filter Topology Matrix E8Action.ConcreteFermion E8Action.PinAction

/-! ## 1. The step as it is -/

theorem sin_part : Tendsto (fun q : ℝ => Real.sin q / q) (𝓝[≠] 0) (𝓝 1) := by
  have := (Real.hasDerivAt_sin 0).tendsto_slope
  simpa [slope_fun_def_field] using this

theorem cos_part : Tendsto (fun q : ℝ => (1 - Real.cos q) / q ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have half : Tendsto (fun q : ℝ => q / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => q / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact div_ne_zero hq two_ne_zero
  have t := ((sin_part.comp half).pow 2).const_mul (1 / 2)
  rw [one_pow, mul_one] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have q0 : q ≠ 0 := hq
  have c : Real.cos q = 1 - 2 * Real.sin (q / 2) ^ 2 := by
    have := Real.cos_sq' (q / 2)
    have d := Real.cos_two_mul (q / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at d
    rw [d, this]; ring
  simp only [Function.comp_apply]
  rw [c]; field_simp; ring

/-- The square of the rate, with rest and the even part at the angle whose cosine is `x`. `x = 1` is the step as it is. -/
def square (x m q : ℝ) : ℝ := 32 * Real.sin q ^ 2 + (8 * (1 - Real.cos q)) ^ 2 + 2 * x * m * (8 * (1 - Real.cos q)) + m ^ 2

theorem as_it_is (m q : ℝ) : square 1 m q = OpenRoom.square m q := by unfold square OpenRoom.square; ring

/-- **How much the square of the rate goes up with the turn**, at each angle. -/
theorem between (x m : ℝ) : Tendsto (fun q => (square x m q - m ^ 2) / q ^ 2) (𝓝[≠] 0) (𝓝 (32 + 8 * x * m)) := by
  have s := (sin_part.pow 2).const_mul 32
  have c := cos_part
  have z : Tendsto (fun q : ℝ => 1 - Real.cos q) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => 1 - Real.cos q) (𝓝 0) (𝓝 (1 - Real.cos 0)) := (continuous_const.sub Real.continuous_cos).tendsto 0
    rw [Real.cos_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t := (s.add ((c.mul z).const_mul 64)).add (c.const_mul (16 * x * m))
  have e : 32 * (1 : ℝ) ^ 2 + 64 * (1 / 2 * 0) + 16 * x * m * (1 / 2) = 32 + 8 * x * m := by ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have q0 : q ≠ 0 := hq
  unfold square; field_simp; ring

/-- **The step as it is.** -/
theorem moving (m : ℝ) : Tendsto (fun q => (OpenRoom.square m q - m ^ 2) / q ^ 2) (𝓝[≠] 0) (𝓝 (32 + 8 * m)) := by
  have := between 1 m
  simp only [as_it_is, mul_one] at this
  exact this

/-- The inertia: `m² + g q²` is the square of `m + q²/(2 M)` at first order, in units with `32` for light, so `M = 32 m/g`. -/
def inertia (m g : ℝ) : ℝ := 32 * m / g

theorem resists {m : ℝ} (hm : 0 < m) : inertia m (32 + 8 * m) = m / (1 + m / 4) ∧ inertia m (32 + 8 * m) < m := by
  have e : inertia m (32 + 8 * m) = m / (1 + m / 4) := by unfold inertia; field_simp; ring
  exact ⟨e, by rw [e]; exact div_lt_self hm (by linarith)⟩

/-- **With a right angle the inertia is the rest rate.** -/
theorem moving_apart (m : ℝ) : Tendsto (fun q => (square 0 m q - m ^ 2) / q ^ 2) (𝓝[≠] 0) (𝓝 32) ∧ inertia m 32 = m := by
  constructor
  · simpa using between 0 m
  · unfold inertia; field_simp

/-! ## 2. The fifth matrix -/

def fifth : Spin := !![0,0,-Complex.I,0; 0,0,0,-Complex.I; Complex.I,0,0,0; 0,Complex.I,0,0]

theorem fifth_is : fifth = (Complex.I : ℂ) • (beta * gamma) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fifth, beta, gamma]

theorem fifth_alpha (j : Fin 3) : fifth * alpha j + alpha j * fifth = 0 := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [fifth, alpha]

theorem fifth_apart : fifth * fifth = 1 ∧ fifthᴴ = fifth ∧ fifth * beta + beta * fifth = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [fifth, beta]

theorem fifth_cross (V : Fin 3 → ℝ) : spatial V * fifth + fifth * spatial V = 0 := by
  have h := fifth_alpha
  have : spatial V * fifth + fifth * spatial V = ∑ j, (V j : ℂ) • (fifth * alpha j + alpha j * fifth) := by
    simp only [spatial, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_add, Finset.sum_add_distrib]
    rw [add_comm]
  rw [this]; simp [h]

/-- The spin part of a hop along `n`, with the even part at `fifth`. `RootHop.link 1 n` has `beta` there. -/
def link (n : Fin 3 → ℝ) : Spin := (Complex.I / 2) • spatial n - (1 / 2 : ℂ) • fifth

/-- **The hop and its opposite are an act that undoes itself**, by the test of `RootHop.reflect_iff`. -/
theorem fifth_undone {n : Fin 3 → ℝ} (unit : ∑ j, n j ^ 2 = 1) : link n * link n = 0 ∧ link n * (link n)ᴴ + (link n)ᴴ * link n = 1 := by
  have a := spatial_square n
  rw [unit, Complex.ofReal_one, one_smul] at a
  have c : fifth * spatial n = -(spatial n * fifth) := eq_neg_of_add_eq_zero_right (fifth_cross n)
  have i := Complex.I_mul_I
  have back : (link n)ᴴ = -((Complex.I / 2) • spatial n) - (1 / 2 : ℂ) • fifth := by
    rw [link, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, (spatial_hermitian n).eq, fifth_apart.2.1]
    simp [neg_div]
  constructor
  · simp only [link, sub_mul, mul_sub, smul_mul_smul_comm, a, fifth_apart.1, c]
    match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * i
  · rw [back, link]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_smul_comm, a, fifth_apart.1, c]
    match_scalars <;> first | ring1 | linear_combination (-1 / 2 : ℂ) * i

/-- **No cross term**: rest at `beta`, the even part at `fifth`. -/
theorem apart_square (V : Fin 3 → ℝ) (e m : ℝ) : (spatial V + (e : ℂ) • fifth + (m : ℂ) • beta) * (spatial V + (e : ℂ) • fifth + (m : ℂ) • beta) = ((∑ j, V j ^ 2 + e ^ 2 + m ^ 2 : ℝ) : ℂ) • (1 : Spin) := by
  have c1 : beta * spatial V = -(spatial V * beta) := eq_neg_of_add_eq_zero_right (RootHop.cross V)
  have c2 : fifth * spatial V = -(spatial V * fifth) := eq_neg_of_add_eq_zero_right (fifth_cross V)
  have c3 : fifth * beta = -(beta * fifth) := eq_neg_of_add_eq_zero_left fifth_apart.2.2
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, spatial_square, beta_square, fifth_apart.1, c1, c2, c3]
  push_cast
  module

/-- **A mirror that turns the directions and keeps rest turns `fifth`.** -/
theorem mirror : beta * beta * beta = beta ∧ beta * fifth * beta = -fifth ∧ ∀ j, beta * alpha j * beta = -alpha j := by
  refine ⟨by rw [beta_square, one_mul], ?_, fun j => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [fifth, beta]
  · fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [beta, alpha]

end E8Transitions.RestAndInertia
