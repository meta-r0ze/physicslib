import E8Action.Link.Grouped
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Why the readers of colour get fewer, and those of light do not

`Grouped`: `m²` cells side by side are read as one, and then `m²` cells in a row go to one. The two steps undo each other for a weight of one form. For light the weight that spreads evenly (`exp(−j²/2n)` for each kind `j`) has that form. For colour the one that spreads evenly is not a plain
bell over the angles `θ` of the three colours. It has a factor `(x/2)/sin(x/2)` for each pair of colours, with `x` the difference of their angles. Light has no pair of colours, so it has no such factor.

* `pairs`: the squares of the three differences add up to three times the squares of the angles.
* `softer`: **each factor is at least `exp(x²/24)`**, so it takes away from the bill. For the three pairs this is `1/8` of the squares of the angles (`three`). With `n` sets the bill is `n/4` of the same squares. So **the pairs take away half a set, for each `n`.**
* `fall`: side by side the bill at flat gets the factor `m²`, and so has the half. In a row only the number of sets is shared out. **What is lost in one step of `m` is `(1 − 1/m²)/2`**, the same at each number of sets. For `m = 3` it is `4/9` (`three_fall`).
* `after`, `steps`: so from the eight sets of the states of E8 (`E8Transitions.ChannelReaders`) to `2.13` it takes between 13 and 14 steps of three.

**By number** (`tools/readers_fall.py`) the loss is `0.4444` for each step at 40 sets and `0.445` to `0.45` down to about eight, with nothing put in. Below four it is more, `0.6` to `0.9`. With the first step, which changes the form, it is fourteen or fifteen steps from eight, so by this rule a nucleon is about `10⁷` links wide. The rule takes too much for a step, and it has no matter in it. With the usual size of both (E8Constants `ReadersRun`) it is about `10¹⁸`.

**Limits.** The two steps are the rule of thumb of `Grouped`, for colour in four directions. `fall` reads the number of sets at the flat point, and this is good for many sets.
-/

noncomputable section
namespace E8Action.ColourFall
open Real

/-- **The three pairs of colours**, with angles that add up to zero. -/
theorem pairs {a b c : ℝ} (zero : a + b + c = 0) : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have : c = -a - b := by linarith
  subst this; ring

/-- What starts at zero and never goes down is not below zero. -/
theorem up {f f' : ℝ → ℝ} (d : ∀ x, HasDerivAt f (f' x) x) (zero : f 0 = 0) (pos : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y _ => (d y).differentiableAt.differentiableWithinAt)
    fun y hy => by rw [(d y).deriv]; exact pos y (by simpa using (interior_subset hy))
  simpa [zero] using m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

theorem sin_up {y : ℝ} (h : 0 ≤ y) : sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  have a {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x ^ 3 / 6) := by
    refine up (f := fun x => sin x - (x - x ^ 3 / 6)) (f' := fun x => cos x - (1 - x ^ 2 / 2)) (fun x => ?_) (by simp) (fun x _ => by linarith [one_sub_sq_div_two_le_cos (x := x)]) hx
    exact ((hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by push_cast; ring)
  have b {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x := by
    refine up (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (f' := fun x => sin x - (x - x ^ 3 / 6)) (fun x => ?_) (by simp) (fun x hx => a hx) hx
    exact (((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x)).congr_deriv (by push_cast; ring)
  have c := up (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x) (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (fun x => by
    exact ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub (hasDerivAt_sin x)).congr_deriv (by push_cast; ring)) (by simp) (fun x hx => b hx) h
  linarith

theorem exp_low {u : ℝ} (h : 0 ≤ u) : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) := by
  have e (x : ℝ) : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := by simpa using (hasDerivAt_neg x).exp
  have b {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - x + x ^ 2 / 2 - exp (-x) := by
    refine up (f := fun x => 1 - x + x ^ 2 / 2 - exp (-x)) (f' := fun x => exp (-x) - (1 - x)) (fun x => ?_) (by simp) (fun x _ => by linarith [add_one_le_exp (-x)]) hx
    exact ((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub (e x)).congr_deriv (by push_cast; ring)
  have c := up (f := fun x => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (f' := fun x => 1 - x + x ^ 2 / 2 - exp (-x)) (fun x => by
    exact ((e x).sub ((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by push_cast; ring)) (by simp) (fun x hx => b hx) h
  linarith

/-- **The factor of a pair**: `sin y ≤ y exp(−y²/6)` for `0 ≤ y ≤ 5/2`. -/
theorem softer {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 5 / 2) : sin y * exp (y ^ 2 / 6) ≤ y := by
  have s := sin_up h0
  have e := exp_low (u := y ^ 2 / 6) (by positivity)
  have k : sin y ≤ y * exp (-(y ^ 2 / 6)) := by
    refine s.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e h0))
    have sq : y ^ 2 ≤ 25 / 4 := by nlinarith
    have : 0 ≤ y ^ 5 * (1 / 180 - y ^ 2 / 1296) := mul_nonneg (by positivity) (by linarith)
    linarith [this, show y * (1 - y ^ 2 / 6 + (y ^ 2 / 6) ^ 2 / 2 - (y ^ 2 / 6) ^ 3 / 6) = y - y ^ 3 / 6 + y ^ 5 / 120 + y ^ 5 * (1 / 180 - y ^ 2 / 1296) by ring]
  calc sin y * exp (y ^ 2 / 6) ≤ y * exp (-(y ^ 2 / 6)) * exp (y ^ 2 / 6) := mul_le_mul_of_nonneg_right k (exp_pos _).le
    _ = y := by rw [mul_assoc, ← exp_add]; simp

theorem three {a b c : ℝ} (zero : a + b + c = 0) : ((a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2) / 24 = (a ^ 2 + b ^ 2 + c ^ 2) / 8 := by
  rw [pairs zero]; ring

/-- The bill at flat of `n` sets that spread evenly: `n/4` of the squares, less what the pairs take. -/
def atFlat (n s : ℝ) : ℝ := n / 4 * s - s / 8

/-- **What is lost in one step.** `side` is the number of sets that has the bill of `m²` cells side by side, and `row` is what is left of it in a row. -/
theorem fall {m n side row s : ℝ} (hm : m ≠ 0) (hs : s ≠ 0) (beside : atFlat side s = m ^ 2 * atFlat n s) (shared : row = side / m ^ 2) : row = n - (1 - 1 / m ^ 2) / 2 := by
  have e : side = m ^ 2 * n - m ^ 2 / 2 + 1 / 2 := by
    unfold atFlat at beside
    have : s * (side - (m ^ 2 * n - m ^ 2 / 2 + 1 / 2)) = 0 := by linear_combination 4 * beside
    linarith [(mul_eq_zero.1 this).resolve_left hs]
  rw [shared, e]; field_simp; ring

theorem three_fall {n side row s : ℝ} (hs : s ≠ 0) (beside : atFlat side s = 3 ^ 2 * atFlat n s) (shared : row = side / 3 ^ 2) : row = n - 4 / 9 := by
  rw [fall (by norm_num : (3 : ℝ) ≠ 0) hs beside shared]; norm_num

/-- After `k` steps of three. -/
theorem after {n : ℕ → ℝ} (step : ∀ k, n (k + 1) = n k - 4 / 9) (k : ℕ) : n k = n 0 - k * (4 / 9) := by
  induction k with
  | zero => simp
  | succ k ih => rw [step, ih]; push_cast; ring

/-- **From eight sets to those of a nucleon.** -/
theorem steps {n : ℕ → ℝ} (start : n 0 = 8) (step : ∀ k, n (k + 1) = n k - 4 / 9) : n 14 < 2.13 ∧ 2.13 < n 13 := by
  rw [after step 14, after step 13, start]; norm_num

end E8Action.ColourFall
