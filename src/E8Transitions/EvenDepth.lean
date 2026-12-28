import E8Transitions.ShareLaw

/-!
# An even sky with the law of shares

`ShareLaw` has the depth of loads at rest. For small depths the law of loads that move is known: it is the law of small ripples (`E8Action.LinearGravity`, one cost for all ripples), and `MovingPull` has what follows for the pull. This module takes the same step as for loads at rest: **the depths of loads that move add up, also where they are not small.** Then an even sky is a sum of small ripples, and the shares are its exponential.

**The sky.** All loads start at one place and keep their steps. `τ` is the time on the clock of a node with no load. The sum of the ripples of all loads slows the clocks by the depth `3 c/τ` and shortens the lengths by `5 c/τ`. The ratio of three to five is what the law of small ripples gives in the names of the lattice, with no extra wave. `tools/share_sky.py` checks this with symbols, and `ratio` has the step from the ripple to the clock and the length. So the length is `size` and the clock `clock`.

* `speed_is`: the speed at which things part, in own time, is `(1 + 5 c/τ) e^{−2c/τ}`.
* `late`: at late times it is the law of `OneLaw`, with `N = 18 c`. So here the two laws agree.
* `speeds_up_iff`: **the growth speeds up as long as the depth is large, `c/τ > 3/10`, and slows down after that.** So the law of shares gives no push at rest (`ShareLaw.no_push`), but an even sky that is deep enough does speed up for a time. `starts_still`: it starts from no speed at all.

**Against the data** (`tools/share_sky.py`): **it does not help.** The amount of the load is the one free number. The best fit to the supernovae is `1419`, and the standard model has `1386`. The ruler taken along and across, with no length, is best at almost the same depth, `17` against `6`. But a ruler of one length then misses by far more than in an empty sky. So the misfit does not come from the choice between the two laws in a strong field.

**Premises.** The depths of moving loads add up in the names of the lattice. All loads start at one place and are spread evenly.
-/

noncomputable section
namespace E8Transitions.EvenDepth
open Filter Topology

/-- **Three to five.** For a sum of ripples `(α U U + β P)/τ` of an even sky, with `U` the steps and `P` across: the flow is kept, and the part across has no load. The clock then has half of `(α + 3 β)/2`, and the length half of `(α − β)/2`. -/
theorem ratio {α β : ℝ} (across : β + 2 * (α + β) = 0) : 2 * α + 3 * β = 0 ∧ 5 * ((α + 3 * β) / 4) = -3 * ((α - β) / 4) := by
  constructor <;> linarith

def clock (c τ : ℝ) : ℝ := Real.exp (-(3 * c / τ))
def size (c τ : ℝ) : ℝ := τ * Real.exp (-(5 * c / τ))
def speed (c τ : ℝ) : ℝ := (1 + 5 * (c / τ)) * Real.exp (-(2 * (c / τ)))

theorem inv_deriv (k : ℝ) {τ : ℝ} (h : τ ≠ 0) : HasDerivAt (fun τ => k / τ) (-(k / τ ^ 2)) τ := by
  have := (hasDerivAt_inv h).const_mul k
  simpa [div_eq_mul_inv] using this

/-- **The speed in own time**: the change of the size is the speed times the pace of the clock. -/
theorem speed_is (c : ℝ) {τ : ℝ} (h : 0 < τ) : HasDerivAt (size c) (speed c τ * clock c τ) τ := by
  have d := (hasDerivAt_id' τ).mul (inv_deriv (5 * c) h.ne').fun_neg.exp
  refine d.congr_deriv ?_
  have e : Real.exp (-(5 * c / τ)) = Real.exp (-(2 * (c / τ))) * Real.exp (-(3 * c / τ)) := by rw [← Real.exp_add]; congr 1; ring
  unfold speed clock
  rw [e]; field_simp

/-- **Late, it is the known law**: `v² − 1` goes as `6 c/τ`, which is `N/(3 x)` for `N = 18 c`. -/
theorem late (c : ℝ) : Tendsto (fun τ => τ * (speed c τ ^ 2 - 1)) atTop (𝓝 (6 * c)) := by
  have d : HasDerivAt (fun y : ℝ => ((1 + 5 * (c * y)) * Real.exp (-(2 * (c * y)))) ^ 2) (6 * c) 0 := by
    have l : HasDerivAt (fun y : ℝ => c * y) c 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
    have := (((l.const_mul 5).const_add 1).mul (l.const_mul 2).fun_neg.exp).fun_pow 2
    refine this.congr_deriv ?_
    simp; ring
  have s := (hasDerivAt_iff_tendsto_slope_zero.1 d).comp (tendsto_inv_atTop_zero.mono_right (le_refl _) |>.inf (tendsto_principal_principal.2 fun x (hx : x ≠ 0) => inv_ne_zero hx) |>.mono_left (le_inf le_rfl (le_principal_iff.2 (eventually_ne_atTop 0))))
  refine s.congr fun τ => ?_
  simp [speed, div_eq_mul_inv]

/-- **When it speeds up.** -/
theorem speeds_up_iff {c τ : ℝ} (hc : 0 < c) (h : 0 < τ) : ∃ g, HasDerivAt (speed c) g τ ∧ (0 < g ↔ 3 / 10 < c / τ) := by
  have l := inv_deriv c h.ne'
  refine ⟨_, ((l.const_mul 5).const_add 1).mul (l.const_mul 2).fun_neg.exp, ?_⟩
  have e : 5 * -(c / τ ^ 2) * Real.exp (-(2 * (c / τ))) + (1 + 5 * (c / τ)) * (Real.exp (-(2 * (c / τ))) * -(2 * -(c / τ ^ 2))) =
      Real.exp (-(2 * (c / τ))) * (c / τ ^ 2) * (10 * (c / τ) - 3) := by ring
  rw [e, mul_pos_iff_of_pos_left (by positivity)]
  constructor <;> intro k <;> linarith

/-- **It starts from no speed.** -/
theorem starts_still {c : ℝ} (hc : 0 < c) : Tendsto (speed c) (𝓝[>] 0) (𝓝 0) := by
  have g : Tendsto (fun y : ℝ => (1 + 5 * y) * Real.exp (-(2 * y))) atTop (𝓝 0) := by
    have a : Tendsto (fun y : ℝ => Real.exp (-(2 * y))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have b : Tendsto (fun y : ℝ => 5 / 2 * ((2 * y) ^ 1 * Real.exp (-(2 * y)))) atTop (𝓝 (5 / 2 * 0)) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop two_pos)).const_mul _
    have := a.add b
    rw [mul_zero, add_zero] at this
    exact this.congr fun y => by ring
  have t : Tendsto (fun τ : ℝ => c / τ) (𝓝[>] 0) atTop := by simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  exact g.comp t

end E8Transitions.EvenDepth
