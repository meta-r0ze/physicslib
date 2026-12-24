import Mathlib.Tactic

/-!
# Whole-number rules for growth

A rule `n_next = g(n_now) - n_last` for the number of sites is reversible for every `g`.

* `knit`, `knit_run`: with `g(n) = 2n + k` each tick adds `k` more sites than the last tick did. The number of sites
  turns at a smallest value and grows as `t²` in both directions.
* `whole_rate`: with `g(n) = m n` and `m` whole, the growth factor is `1` per tick, or more than `5/2`. A small
  steady rate cannot come from it.

These are rules PM allows. None of them is derived.
-/

namespace E8Transitions.Knit

/-- One tick of the knitting rule: sites last tick and this tick. Each tick adds `k` more than the last. -/
def knit (k : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (x.2, 2 * x.2 - x.1 + k)

/-- **Reversible.** Any rule `n_next = g(n_now) - n_last` is; here is this one. -/
theorem knit_bijective (k : ℤ) : Function.Bijective (knit k) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => (2 * y.1 - y.2 + k, y.1), fun x => ?_, fun y => ?_⟩ <;>
    ext <;> simp [knit] <;> ring

/-- From a turn at `n` sites, `t` ticks add `k t(t+1)/2`. -/
theorem knit_run (k n : ℤ) (t : ℕ) :
    2 * ((knit k)^[t] (n, n)).2 = 2 * n + k * (t * (t + 1)) ∧
      2 * ((knit k)^[t] (n, n)).1 = 2 * n + k * (t * (t - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [knit]
    push_cast
    constructor
    · linear_combination 2 * ih.1 - ih.2
    · linear_combination ih.1

/-- **Whole rules grow fast or not at all.** The reversible linear rule `n_next = m n_now - n_last` with whole `m`
has growth factor `s` with `s + 1/s = m`. Then `s = 1` or `s > 5/2`. -/
theorem whole_rate {s : ℝ} (hs : 1 ≤ s) (m : ℤ) (h : s + 1 / s = m) : s = 1 ∨ 5 / 2 < s := by
  have hp : 0 < s := by linarith
  have e : s ^ 2 + 1 = m * s := by rw [← h]; field_simp
  rcases le_or_gt m 2 with hm | hm
  · left
    have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    nlinarith [sq_nonneg (s - 1)]
  · right
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hc)]

end E8Transitions.Knit
