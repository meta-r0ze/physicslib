import E8Constants.RunningDerived
import E8Action.Link.Grouped
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The running of colour is the fall of its readers

A triangle with `n` sets of readers has `g² = 2/n` (`E8Transitions.Readers.colour`). So a law for the strength is a law for a number of readers.

* `as_readers`: the usual law, `1/g²` less `b/(8 π²)` for each factor `e` of length, is `n` less `b/(4 π²)`.
* `falls_iff`: the readers fall with length exactly if `b` is above zero, so for colour with up to sixteen kinds (`RunningDerived.freedom_needs_spin`).
* `three`: with three light kinds a step of three links takes `0.227` to `0.251` of a set.
* `reaches`: **so each number of readers of a small link comes down to each bound**, at a length that the number fixes (`E8Action.Grouped.gets_there`).

What is a count here is `n`. The number `b` is from the answer of filled waves and of links to a slow field (`E8Action.RunningResponse`), under the hypotheses named there.
-/

noncomputable section
namespace E8Constants.ReadersRun
open Real

/-- **One law in two forms.** `l` is the length and `l₀` the one to begin with. -/
theorem as_readers {g : ℝ → ℝ} {n : ℝ → ℝ} (hn : ∀ l, n l ≠ 0) (readers : ∀ l, g l ^ 2 = 2 / n l) (b l l₀ : ℝ) :
    1 / g l ^ 2 = 1 / g l₀ ^ 2 - b / (8 * π ^ 2) * log (l / l₀) ↔ n l = n l₀ - b / (4 * π ^ 2) * log (l / l₀) := by
  have p := pi_pos
  have a := hn l
  have c := hn l₀
  rw [readers, readers, one_div_div, one_div_div]
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- The loss for a step that puts `m` links together. -/
def loss (b m : ℝ) : ℝ := b / (4 * π ^ 2) * log m

theorem falls_iff {b m : ℝ} (hm : 1 < m) : 0 < loss b m ↔ 0 < b := by
  have p := pi_pos
  have l := log_pos hm
  unfold loss
  constructor
  · intro h
    by_contra c
    have : b / (4 * π ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (by positivity)
    nlinarith
  · intro h; positivity

/-- **A step of three with three light kinds.** -/
theorem three : 0.227 < loss (E8Action.RunningCoefficients.b0 3 3 0 : ℚ) 3 ∧ loss (E8Action.RunningCoefficients.b0 3 3 0 : ℚ) 3 < 0.251 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have l1 : (1 : ℝ) < log 3 := by rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith
  have l2 : log 3 < (1.1 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.1 : ℝ) = 1 + 0.1 by norm_num, exp_add]
    have q := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.1 by norm_num)
    nlinarith
  rw [loss, E8Action.RunningCoefficients.qcd_values.1]
  push_cast
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- **Each start comes down to each bound.** -/
theorem reaches {b m : ℝ} (hb : 0 < b) (hm : 1 < m) (n₀ x : ℝ) : ∃ k : ℕ, n₀ - k * loss b m ≤ x := by
  obtain ⟨k, h, _⟩ := E8Action.Grouped.gets_there (n := fun k : ℕ => n₀ - k * loss b m) ((falls_iff hm).2 hb) (fun k => by push_cast; linarith) x
  exact ⟨k, h⟩

end E8Constants.ReadersRun
