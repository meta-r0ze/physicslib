import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# What is left of the readers when links are put together?

`m` links go to one. This is done in two steps. First `m²` cells that lie side by side are read as one, so their readers add up (`beside`). Then `m²` cells in a row go to one, and each kind of flux goes on with the factor to the power `m²` (`row`).

* `stays`: **if a kind with the price `c` has the factor `exp(−c/n)`, the two steps undo each other**, for each kind and each `m`. So a strength of this form is the same at each length.
* `light_stays`: this is so for light, where a kind is a whole number `j` with the price `j²/2`. **So light has no length at which it holds a charge.**
* `in_a_row`: without the first step the factor only gets smaller. This is the case of two directions.
* For colour the readers side by side do not give a weight of this form again, for turns of colour do not add up. What is lost there is what makes the readers fall.
* `gets_there`: **if a number falls by at least `d` in each step, it goes below each bound**, after at most `(n₀ − x)/d` steps and one. So a start at any number of readers comes to the number where a nucleon holds.
* `passes`: and if no step takes more than `D`, it is within `D` of that bound when it passes.

**How much is lost for colour is in `ColourFall`**: `(1 − 1/m²)/2` of a set in a step, by the rule of thumb. **By number** (`tools/readers_fall.py`), with `m = 3`: about `0.45` of a set is lost for each step after the first. From the `8` sets of the states of E8 (`E8Transitions.ChannelReaders.states`) it takes fourteen or
fifteen steps to come to the `2.13` of a nucleon (`HadronAction.PriceOut`). So by this rule a nucleon is about `10⁷` links wide, and with the usual size of the fall about `10¹⁸` (`ColourFall`).

**Limits.** That the two steps give what the links really do is exact in two directions, and for weak light. For colour in four directions it is a rule of thumb. The fall `d` is by number.
-/

namespace E8Action.Grouped
open Real

/-- Side by side the bills of the cells add up: `m²` cells with `n` readers have `m² n`. -/
theorem beside (m : ℕ) (n flag : ℝ) : ∑ _ : Fin (m ^ 2), n * flag = ((m : ℝ) ^ 2 * n) * flag := by
  simp; ring

/-- In a row, for any price `c` of a kind. -/
theorem row {m : ℕ} (hm : 0 < m) {n : ℝ} (hn : 0 < n) (c : ℝ) : exp (-(c / ((m : ℝ) ^ 2 * n))) ^ (m ^ 2) = exp (-(c / n)) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- **Both steps together change nothing**, if the readers of the first step come in with the same form. -/
theorem stays {m : ℕ} (hm : 0 < m) {n : ℝ} (hn : 0 < n) {Kind : Type} (price : Kind → ℝ) (factor : ℝ → Kind → ℝ) (form : ∀ n k, factor n k = exp (-(price k / n))) (k : Kind) :
    factor ((m : ℝ) ^ 2 * n) k ^ (m ^ 2) = factor n k := by
  rw [form, form, row hm hn]

/-- **Light keeps its strength at each length.** -/
theorem light_stays {m : ℕ} (hm : 0 < m) {n : ℝ} (hn : 0 < n) (j : ℤ) :
    exp (-((j : ℝ) ^ 2 / 2 / ((m : ℝ) ^ 2 * n))) ^ (m ^ 2) = exp (-((j : ℝ) ^ 2 / 2 / n)) := row hm hn _

/-- **In a row alone the factor gets smaller.** -/
theorem in_a_row {m : ℕ} (hm : 1 < m) {u : ℝ} (pos : 0 < u) (less : u < 1) : u ^ (m ^ 2) < u := by
  have h : 1 < m ^ 2 := Nat.one_lt_pow (by norm_num) hm
  simpa using pow_lt_pow_right_of_lt_one₀ pos less h

/-- What is lost after `k` steps. -/
theorem lost {n : ℕ → ℝ} {d : ℝ} (fall : ∀ k, n (k + 1) ≤ n k - d) (k : ℕ) : n k ≤ n 0 - k * d := by
  induction k with
  | zero => simp
  | succ k ih => have := fall k; push_cast; linarith

/-- **It goes below each bound.** -/
theorem gets_there {n : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (fall : ∀ k, n (k + 1) ≤ n k - d) (x : ℝ) : ∃ k : ℕ, n k ≤ x ∧ (k : ℝ) ≤ max 0 ((n 0 - x) / d) + 1 := by
  refine ⟨⌈(n 0 - x) / d⌉₊, ?_, ?_⟩
  · have h := lost fall ⌈(n 0 - x) / d⌉₊
    have c := Nat.le_ceil ((n 0 - x) / d)
    rw [div_le_iff₀ hd] at c
    linarith
  · rcases le_or_gt ((n 0 - x) / d) 0 with h | h
    · rw [Nat.ceil_eq_zero.2 h, max_eq_left h]; norm_num
    · rw [max_eq_right h.le]; exact (Nat.ceil_lt_add_one h.le).le

/-- **When it passes a bound it is near to it.** -/
theorem passes {n : ℕ → ℝ} {D x : ℝ} (small : ∀ k, n k - D ≤ n (k + 1)) (start : x < n 0) (down : ∃ k, n k ≤ x) : ∃ k, n k ≤ x ∧ x - D < n k := by
  classical
  have h := Nat.find_spec down
  have pos : Nat.find down ≠ 0 := fun e => by rw [e] at h; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have before : x < n j := not_le.1 (Nat.find_min down (by omega))
  refine ⟨Nat.find down, h, ?_⟩
  rw [hj]
  have := small j
  simp only [Nat.succ_eq_add_one]
  linarith

end E8Action.Grouped
