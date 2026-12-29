import E8Transitions.LightMatter

/-!
# Does light fall in step by itself?

A pair of waves that has light gets more of it when a pair of matter ends. With `n` and `l` units in the two waves the weight is `(n + 1)(l + 1)` (`LightMatter.stimulated`). It also loses more when a pair of matter is made: that weight is `n l`. Growth could run away if a bright wave wins, since then the light of many waves comes together in one. This module asks if it does.

**The place for a pair of matter** holds one pair or none. `p` is the chance that it is there. All pairs of waves exchange with this place. Here the events keep no memory of the phase, so chances add up (`PersistenceMechanics.Direction.no_phase`).

* `gains_iff`: two waves gain light only if the place is fuller than their `share`, which is `n l / (n l + (n + 1)(l + 1))`. `share_mono`: **and the brighter they are, the fuller it has to be.**
* `stays_under`: light fills the place at most up to the share of the brightest two.
* `brightest_loses`: **so the brightest waves never gain. Light goes from bright waves over matter to dim ones**, and not the other way.
* `share_half`, `for_ever`: the share is always below one half. So from an empty vacuum light never fills a place more than half.

**So light that starts from an empty vacuum does not fall in step in this way.** The exchange with matter spreads it. A bright wave gets brighter only if there are more pairs of matter than light can make.

**Limits.** If the events do keep the phase, this does not apply. Then `n` neighbours that are in step already drive `n²` times as much (`Direction.in_step`), and a shared bill alone does not bring them in step (`SilentReturn.no_thinning`). The weights are those of an oscillator, so of weak light. A chance for one place, with the light of a tick given. For many places and with all phases kept it is `RareBright`.
-/

noncomputable section
namespace E8Transitions.FallInStep
open Finset

/-- What two waves gain in a tick, at the pace `r`. -/
def gain (r n l p : ℝ) : ℝ := r * ((n + 1) * (l + 1) * p - n * l * (1 - p))

/-- How full the place has to be, so that two waves gain. -/
def share (n l : ℝ) : ℝ := n * l / (n * l + (n + 1) * (l + 1))

theorem weight_pos {n l : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l) : 0 < n * l + (n + 1) * (l + 1) := by positivity

theorem gain_eq {r n l p : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l) : gain r n l p = r * (n * l + (n + 1) * (l + 1)) * (p - share n l) := by
  have := (weight_pos hn hl).ne'
  unfold gain share; field_simp; ring

/-- **Two waves gain only if the place is fuller than their share.** -/
theorem gains_iff {r n l p : ℝ} (hr : 0 < r) (hn : 0 ≤ n) (hl : 0 ≤ l) : 0 < gain r n l p ↔ share n l < p := by
  rw [gain_eq hn hl, mul_pos_iff_of_pos_left (mul_pos hr (weight_pos hn hl)), sub_pos]

/-- **Brighter waves need a fuller place.** -/
theorem share_mono {n n' l l' : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l) (a : n ≤ n') (b : l ≤ l') : share n l ≤ share n' l' := by
  unfold share
  rw [div_le_div_iff₀ (weight_pos hn hl) (weight_pos (hn.trans a) (hl.trans b))]
  have x : n * l ≤ n' * l' := mul_le_mul a b hl (hn.trans a)
  have y : n * l * n' ≤ n' * l' * n := by nlinarith [mul_nonneg hn (hn.trans a)]
  have z : n * l * l' ≤ n' * l' * l := by nlinarith [mul_nonneg hl (hl.trans b)]
  nlinarith

/-- **The share is below one half.** -/
theorem share_half {n l : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l) : share n l < 1 / 2 := by
  unfold share; rw [div_lt_div_iff₀ (weight_pos hn hl) two_pos]; nlinarith

variable {W : Type*} [Fintype W]

/-- The chance for the pair of matter after a tick. What the waves gain the place loses. -/
def after (r n l : W → ℝ) (p : ℝ) : ℝ := p - ∑ k, gain (r k) (n k) (l k) p

/-- **Light fills the place up to the share of the brightest waves at most**, or to any `B` above all shares. The pace is such that a tick changes a chance by no more than all of it. -/
theorem stays_under {r n l : W → ℝ} {p B : ℝ} (hr : ∀ k, 0 ≤ r k) (hn : ∀ k, 0 ≤ n k) (hl : ∀ k, 0 ≤ l k) (pace : ∑ k, r k * (n k * l k + (n k + 1) * (l k + 1)) ≤ 1)
    (top : ∀ k, share (n k) (l k) ≤ B) (h0 : 0 ≤ p) (h1 : p ≤ B) : 0 ≤ after r n l p ∧ after r n l p ≤ B := by
  let c : W → ℝ := fun k => r k * (n k * l k + (n k + 1) * (l k + 1))
  have c0 : ∀ k, 0 ≤ c k := fun k => mul_nonneg (hr k) (weight_pos (hn k) (hl k)).le
  have s0 : ∀ k, 0 ≤ share (n k) (l k) := fun k => div_nonneg (mul_nonneg (hn k) (hl k)) (weight_pos (hn k) (hl k)).le
  have e : after r n l p = p * (1 - ∑ k, c k) + ∑ k, c k * share (n k) (l k) := by
    rw [after, mul_sub, mul_one, mul_sum, sub_add, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun k _ => by rw [gain_eq (hn k) (hl k)]; ring
  have a : 0 ≤ ∑ k, c k * share (n k) (l k) := sum_nonneg fun k _ => mul_nonneg (c0 k) (s0 k)
  have b : ∑ k, c k * share (n k) (l k) ≤ (∑ k, c k) * B := by rw [sum_mul]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (top k) (c0 k)
  have d := sub_nonneg.2 pace
  rw [e]
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right h1 d]⟩

/-- **The brightest waves never gain**, as long as the place is not fuller than light can make it. -/
theorem brightest_loses {r n l p : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n) (hl : 0 ≤ l) (h : p ≤ share n l) : gain r n l p ≤ 0 := by
  rw [gain_eq hn hl]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (weight_pos hn hl).le) (sub_nonpos.2 h)

/-- **From an empty vacuum a place is never more than half full**, if the light changes in any way from tick to tick. -/
theorem for_ever {r : W → ℝ} {n l : ℕ → W → ℝ} {p : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (hn : ∀ t k, 0 ≤ n t k) (hl : ∀ t k, 0 ≤ l t k)
    (pace : ∀ t, ∑ k, r k * (n t k * l t k + (n t k + 1) * (l t k + 1)) ≤ 1) (empty : p 0 = 0) (step : ∀ t, p (t + 1) = after r (n t) (l t) (p t)) (t : ℕ) : 0 ≤ p t ∧ p t ≤ 1 / 2 := by
  induction t with
  | zero => rw [empty]; norm_num
  | succ t ih => rw [step]; exact stays_under hr (hn t) (hl t) (pace t) (fun k => (share_half (hn t k) (hl t k)).le) ih.1 ih.2

end E8Transitions.FallInStep
