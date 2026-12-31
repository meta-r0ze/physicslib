import E8Action.Link.LineWeight
import E8Action.Link.ColourFall

/-!
# What a line does when it swings, and how wide it is

A line weighs across what it costs (`LineWeight.weight`), so its pull and its inertia are one number. Then each piece of it goes over to the next one at the speed of light, and the price drops out. Take a line of `N` links with its two ends held.

* `wave`: a standing wave with `k` half turns has the rate `2 sin(k π/2N)`. No price is in it.
* `all`: **each way across has `N − 1` such waves, and half of all their rates add up to `(cot(π/4N) − 1)/2`.** This is exact.
* `swing_low`, `swing_high`: so it is `2N/π − 1/2 − π/(24 N)`, with an error of at most `x³/24` for `x = π/4N`.

**What the three parts are.** The first goes with the length, so it is a part of the price of a link. The second belongs to the two ends. **The third is a pull of `π/24` over the length, for each way across.** With two ways it is `π/12 = 0.262`. No strength is in it, and it is the same for each kind of line.

**How wide is it?** The middle of a line swings by `W/(π s)` in the mean square, for each way, with `s` the price for a length and `W = 1 + 1/3 + 1/5 + …` up to the shortest wave (`width`).
* `wider`, `not_much`: two times as many waves add between `1/4` and `1/2` to `W`. **So a line has no width of its own**: it gets wider with its length without end, and only slowly.
* By hand, for a line in a nucleon this is about `0.65/√s` for each way at a length of about `3/√s`. So it is no thin line there.

**That each wave has half of its rate** in its least state is a theorem for small swings (`HalfRate.half`, `state`), and so is its mean square `1/(2ω)` (`HalfRate.spread`), from which `W` comes.

**Limits.** The swings are small.
-/

noncomputable section
namespace E8Action.LineSwing
open Real Finset

/-- **A standing wave on the line**: what the two neighbours do to a link. -/
theorem wave (a j : ℝ) : sin (a * (j + 1)) + sin (a * (j - 1)) - 2 * sin (a * j) = -(2 * sin (a / 2)) ^ 2 * sin (a * j) := by
  have e : cos a = 1 - 2 * sin (a / 2) ^ 2 := by
    have := cos_two_mul (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    rw [this, cos_sq']; ring
  rw [show a * (j + 1) = a * j + a by ring, show a * (j - 1) = a * j - a by ring, sin_add, sin_sub, e]; ring

/-- Half of all rates, for one way across. -/
def swing (N : ℕ) : ℝ := ∑ k ∈ range N, sin (k * (π / (2 * N)))

theorem add_up (y : ℝ) (n : ℕ) : 2 * sin y * ∑ k ∈ range (n + 1), sin (k * (2 * y)) = cos y - cos ((2 * n + 1) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h := cos_sub_cos ((2 * (n : ℝ) + 1) * y) ((2 * ((n + 1 : ℕ) : ℝ) + 1) * y)
    push_cast at h ⊢
    rw [show ((2 * (n : ℝ) + 1) * y + (2 * ((n : ℝ) + 1) + 1) * y) / 2 = ((n : ℝ) + 1) * (2 * y) by ring, show ((2 * (n : ℝ) + 1) * y - (2 * ((n : ℝ) + 1) + 1) * y) / 2 = -y by ring, sin_neg] at h
    linarith

/-- **All waves together.** -/
theorem all {N : ℕ} (hN : 0 < N) : 2 * sin (π / (4 * N)) * swing N = cos (π / (4 * N)) - sin (π / (4 * N)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have p : ((n.succ : ℕ) : ℝ) ≠ 0 := by positivity
  have h := add_up (π / (4 * (n.succ : ℕ))) n
  have a : ∀ k : ℕ, (k : ℝ) * (2 * (π / (4 * (n.succ : ℕ)))) = k * (π / (2 * (n.succ : ℕ))) := fun k => by field_simp; norm_num
  simp only [a] at h
  rw [swing, h]
  have e : (2 * (n : ℝ) + 1) * (π / (4 * (n.succ : ℕ))) = π / 2 - π / (4 * (n.succ : ℕ)) := by
    push_cast at p ⊢; field_simp; ring
  rw [e, cos_pi_div_two_sub]

theorem cos_up {x : ℝ} (h : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := ColourFall.up (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (f' := fun x => sin x - (x - x ^ 3 / 6)) (fun x => by
    exact ((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x) |>.congr_deriv (by push_cast; ring)) (by simp)
    (fun x hx => by
      rcases hx.eq_or_lt with e | p
      · simp [← e]
      · linarith [sin_gt_sub_cube p]) h
  linarith

section bounds
variable {N : ℕ}

private theorem small (hN : 0 < N) : 0 < π / (4 * N) ∧ π / (4 * N) ≤ 1 := by
  have p : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; linarith [pi_le_four]

/-- **The pull of the swings, from above.** -/
theorem swing_high (hN : 0 < N) : swing N ≤ 2 * N / π - 1 / 2 - π / (24 * N) := by
  obtain ⟨x0, x1⟩ := small hN
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := all hN
  set x := π / (4 * N) with hx
  have s := sin_pos_of_pos_of_lt_pi x0 (by linarith [pi_gt_three])
  have r : 2 * N / π - 1 / 2 - π / (24 * N) = (1 / x - 1 - x / 3) / 2 := by rw [hx]; field_simp; ring
  rw [r]
  have low := sin_gt_sub_cube x0
  have up := cos_up x0.le
  have k : x * cos x ≤ (1 - x ^ 2 / 3) * sin x := by
    have a : x * cos x ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24) := mul_le_mul_of_nonneg_left up x0.le
    have b : (1 - x ^ 2 / 3) * (x - x ^ 3 / 6) ≤ (1 - x ^ 2 / 3) * sin x := mul_le_mul_of_nonneg_left low.le (by nlinarith)
    have c : 0 ≤ x ^ 5 / 72 := by positivity
    linarith [show (1 - x ^ 2 / 3) * (x - x ^ 3 / 6) - x * (1 - x ^ 2 / 2 + x ^ 4 / 24) = x ^ 5 / 72 by ring]
  have t : swing N * (2 * x * sin x) = x * cos x - x * sin x := by linear_combination x * h
  refine le_of_mul_le_mul_right ?_ (show 0 < 2 * x * sin x by positivity)
  rw [t, show (1 / x - 1 - x / 3) / 2 * (2 * x * sin x) = (1 - x ^ 2 / 3) * sin x - x * sin x by field_simp; ring]
  linarith

/-- **And from below.** -/
theorem swing_low (hN : 0 < N) : 2 * N / π - 1 / 2 - π / (24 * N) - (π / (4 * N)) ^ 3 / 24 ≤ swing N := by
  obtain ⟨x0, x1⟩ := small hN
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := all hN
  set x := π / (4 * N) with hx
  have s := sin_pos_of_pos_of_lt_pi x0 (by linarith [pi_gt_three])
  have r : 2 * N / π - 1 / 2 - π / (24 * N) = (1 / x - 1 - x / 3) / 2 := by rw [hx]; field_simp; ring
  rw [r]
  have up := ColourFall.sin_up x0.le
  have low := one_sub_sq_div_two_le_cos (x := x)
  have k : (1 - x ^ 2 / 3 - x ^ 4 / 12) * sin x ≤ x * cos x := by
    have pos : 0 ≤ 1 - x ^ 2 / 3 - x ^ 4 / 12 := by nlinarith [sq_nonneg x, pow_le_one₀ x0.le x1 (n := 2), pow_le_one₀ x0.le x1 (n := 4)]
    have a := mul_le_mul_of_nonneg_left up pos
    have b := mul_le_mul_of_nonneg_left low x0.le
    have c : 0 ≤ x ^ 5 * (7 / 360 - x ^ 2 / 90 + x ^ 4 / 1440) := by
      have := pow_le_one₀ x0.le x1 (n := 2)
      exact mul_nonneg (by positivity) (by nlinarith [pow_pos x0 4])
    linarith [show x * (1 - x ^ 2 / 2) - (1 - x ^ 2 / 3 - x ^ 4 / 12) * (x - x ^ 3 / 6 + x ^ 5 / 120) = x ^ 5 * (7 / 360 - x ^ 2 / 90 + x ^ 4 / 1440) by ring]
  have t : swing N * (2 * x * sin x) = x * cos x - x * sin x := by linear_combination x * h
  refine le_of_mul_le_mul_right ?_ (show 0 < 2 * x * sin x by positivity)
  rw [t, show ((1 / x - 1 - x / 3) / 2 - x ^ 3 / 24) * (2 * x * sin x) = (1 - x ^ 2 / 3 - x ^ 4 / 12) * sin x - x * sin x by field_simp; ring]
  linarith
end bounds

/-! ## The width -/

/-- The sum of one over the odd numbers, for `n` waves that move the middle. -/
def width (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / (2 * (j : ℝ) + 1)

/-- **Two times as many waves make it wider by a quarter at least**, so there is no end to it. -/
theorem wider {n : ℕ} (hn : 0 < n) : width n + 1 / 4 ≤ width (2 * n) := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  rw [width, width, two_mul, sum_range_add]
  have : ∑ _j ∈ range n, 1 / (4 * (n : ℝ)) ≤ ∑ j ∈ range n, 1 / (2 * ((n + j : ℕ) : ℝ) + 1) := sum_le_sum fun j hj => by
    have h : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [sum_const, card_range, nsmul_eq_mul, show (n : ℝ) * (1 / (4 * n)) = 1 / 4 by field_simp] at this
  linarith

/-- And by a half at most. -/
theorem not_much {n : ℕ} (hn : 0 < n) : width (2 * n) ≤ width n + 1 / 2 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  rw [width, width, two_mul, sum_range_add]
  have : ∑ j ∈ range n, 1 / (2 * ((n + j : ℕ) : ℝ) + 1) ≤ ∑ _j ∈ range n, 1 / (2 * (n : ℝ)) := sum_le_sum fun j _ => by
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [sum_const, card_range, nsmul_eq_mul, show (n : ℝ) * (1 / (2 * n)) = 1 / 2 by field_simp] at this
  linarith

end E8Action.LineSwing
