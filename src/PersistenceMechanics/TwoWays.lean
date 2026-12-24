import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two ways at once, and two ways by turns

A system has two ways, `+1` and `-1`. `p` and `q` are the weights of the ways, and `c` is the coherence between them: with amplitudes `a` and `b`, `c = a* b`.

* `spread_mean`: the spread of the way about its mean is `1 − (p − q)² = 4 p q`.
* `spread_pairs`: it is half the mean square of the difference of two independent draws. So it needs differences only, and no zero from outside.
* `pure_iff`: the weights allow a coherence with `|c|² ≤ p q`. The square of `2|c|` is at most the spread. They are equal exactly if `|c|² = p q`.
* `one_amplitude`: for one amplitude `(a, b)` they are equal.
* `by_turns`: a system that takes the two ways by turns has the whole spread and no coherence.

So the spread does not show coherence. It is the coherence only for a system with one amplitude. No substrate is assumed.
-/

noncomputable section
namespace PersistenceMechanics.TwoWays

/-- The mean way. -/
def mean (p q : ℝ) : ℝ := p - q

/-- The mean square of the way less the square of the mean. -/
def spread (p q : ℝ) : ℝ := (p * 1 ^ 2 + q * (-1) ^ 2) - mean p q ^ 2

theorem spread_mean {p q : ℝ} (h : p + q = 1) : spread p q = 1 - mean p q ^ 2 ∧ spread p q = 4 * p * q := by
  unfold spread mean
  constructor
  · linear_combination h
  · linear_combination (-(p + q)) * h

/-- **No zero from outside.** Two draws differ by `2`, by `-2`, or not at all. -/
theorem spread_pairs {p q : ℝ} (h : p + q = 1) :
    2 * spread p q = p * p * (1 - 1) ^ 2 + p * q * (1 - -1) ^ 2 + q * p * (-1 - 1) ^ 2 + q * q * (-1 - -1) ^ 2 := by
  rw [(spread_mean h).2]; ring

/-- **The coherence is at most the spread**, and equal exactly for one amplitude. -/
theorem pure_iff {p q : ℝ} (h : p + q = 1) (c : ℂ) (hc : ‖c‖ ^ 2 ≤ p * q) :
    (2 * ‖c‖) ^ 2 ≤ spread p q ∧ ((2 * ‖c‖) ^ 2 = spread p q ↔ ‖c‖ ^ 2 = p * q) := by
  rw [(spread_mean h).2]
  refine ⟨by nlinarith, ?_⟩
  constructor <;> intro e <;> nlinarith

/-- **One amplitude.** The spread, `4|a|²|b|²`, and the two parts of the coherence are one number. -/
theorem one_amplitude {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    spread (‖a‖ ^ 2) (‖b‖ ^ 2) = (2 * ‖star a * b‖) ^ 2 ∧
      spread (‖a‖ ^ 2) (‖b‖ ^ 2) = (2 * (star a * b).re) ^ 2 + (2 * (star a * b).im) ^ 2 := by
  have n : ‖star a * b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by rw [norm_mul, norm_star, mul_pow]
  have e : ‖star a * b‖ ^ 2 = (star a * b).re ^ 2 + (star a * b).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [(spread_mean h).2]
  constructor
  · linear_combination (-4) * n
  · linear_combination (-4) * n + 4 * e

/-- **By turns.** The whole spread, and no coherence. -/
theorem by_turns : spread (1 / 2) (1 / 2) = 1 ∧ (2 * ‖(0 : ℂ)‖) ^ 2 = 0 := by
  constructor
  · rw [(spread_mean (by norm_num)).2]; norm_num
  · simp

end PersistenceMechanics.TwoWays
