import PMCosmology.Sky.Observer

/-!
# Speeding up is scatter

At one time each pair of nodes has a difference in place and a difference in step. `flow` is the rate that fits all pairs best, `J/I`. If each pair parts at just this rate, the sky has
one law for all distances. What is left over is the scatter.

* `split`: the sum of the squares `K` is the part of the common flow and the part of the scatter. Nothing else.
* `slowing_is_scatter`: **for nodes that keep their steps, the slowing is minus the scatter over the flow**, both as sums of squares. So it is never positive. A negative number of size
  `q` needs steps off the common flow with a share `q` of its square.
* `one_law_iff`, `one_law_no_slowing`: if all distances follow one law, there is no scatter, and the slowing is zero.

**Can something push?** `flow_le`: the speed of the common flow is at most `√K`. `no_push`: if all distances follow one law now, and `K` is kept, then the flow is never faster later.
This holds for each kind of event that keeps `K`: trades at any distance (`Ceiling.trades_keep_rate`) and meetings of ticks at one place (`Spread.ticks_spread`).

So nodes that held each other and were set free do speed up, but only as long as their distances do not follow one law. **A sky with one law for all distances does not speed up, unless something raises `K`.**
This is for the whole collection. A part of it can gain squares from the rest.

**Births do not push either.** An event at a place is a birth, a meeting, or a step that is not a tick. Let it keep the mean step at its place, and let the parts stand evenly around it.
* `parts_at`: if the parts then follow one law, it gives the same step at this place as before. This holds for each number of parts and each weight.
* `same_rate`: so if this is true at two places, **the rate of the law is the same after the events.** A sky with one law cannot get a higher rate from births, for any number of them.
* `needs_kick`: a change of the rate needs a kick that grows with the distance. A copy of a step keeps the mean step, so it is no way out.

**Premise:** the mean step at a place is kept. `KeptStep` derives it for slow records, up to a part `μ²/3` that depends on their rest phase `μ`. For single ticks it is that of `Meeting`.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace PMCosmology.Flow
open E8Transitions
open Spread Quadratic Observer

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The common rate that fits best. -/
def flow (x v : ι → W) : ℝ := trend x v / size x

/-- What is left of the steps after the common rate. -/
def scatter (x v : ι → W) : ℝ := ∑ i, ∑ j, ‖(v i - v j) - flow x v • (x i - x j)‖ ^ 2

theorem scatter_nonneg (x v : ι → W) : 0 ≤ scatter x v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- **The flow and the scatter.** -/
theorem split {x : ι → W} (h : 0 < size x) (v : ι → W) : rate v = flow x v ^ 2 * size x + scatter x v := by
  have e : scatter x v = rate v - 2 * flow x v * trend x v + flow x v ^ 2 * size x := by
    simp only [scatter, rate, trend, size, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
    ring
  have t : trend x v = flow x v * size x := by rw [flow, div_mul_cancel₀ _ h.ne']
  rw [e, t]; ring

/-- **The slowing is minus the scatter over the flow.** -/
theorem slowing_is_scatter {x v : ι → W} (h : 0 < size x) (f : flow x v ≠ 0) :
    slowing (len (size x) (trend x v) (rate v)) 0 = -(scatter x v / (flow x v ^ 2 * size x)) := by
  have t : trend x v = flow x v * size x := by rw [flow, div_mul_cancel₀ _ h.ne']
  rw [slowing_general (by simpa [quad] using h), split h v, t]
  have := h.ne'
  field_simp
  ring

/-- **No scatter means one law for all distances.** -/
theorem one_law_iff (x v : ι → W) : scatter x v = 0 ↔ ∀ i j, v i - v j = flow x v • (x i - x j) := by
  unfold scatter
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [sub_eq_zero]

/-- **One law, no slowing and no speeding up.** -/
theorem one_law_no_slowing {x v : ι → W} (h : 0 < size x) (f : flow x v ≠ 0) (one : ∀ i j, v i - v j = flow x v • (x i - x j)) :
    slowing (len (size x) (trend x v) (rate v)) 0 = 0 := by
  rw [slowing_is_scatter h f, (one_law_iff x v).2 one, zero_div, neg_zero]

/-- The speed of the common flow has a top. -/
theorem flow_le {x : ι → W} (h : 0 < size x) (v : ι → W) : flow x v ^ 2 * size x ≤ rate v := by
  rw [split h v]; linarith [scatter_nonneg x v]

/-- **Nothing that keeps `K` can push a sky with one law.** `x, v` is now and `y, w` is any later state. The square of the speed of the length is `flow² · size`. -/
theorem no_push {x v y w : ι → W} (h : 0 < size x) (h' : 0 < size y) (one : ∀ i j, v i - v j = flow x v • (x i - x j)) (kept : rate w = rate v) :
    flow y w ^ 2 * size y ≤ flow x v ^ 2 * size x := by
  have := flow_le h' w
  rwa [kept, split h v, (one_law_iff x v).2 one, add_zero] at this

/-! ## Births -/

/-- After an event at `p` the parts `k` have the weights `m`, stand at `p + s k`, and follow the law `c', H'`. Their mean step is the step that the old law gives at `p`, and they stand around `p`. Births, meetings and steps that are not ticks are all of this kind. -/
theorem parts_at {κ : Type*} (S : Finset κ) {m : κ → ℝ} (hm : 0 < ∑ k ∈ S, m k) {s w : κ → W} {p c c' : W} {H H' : ℝ}
    (law : ∀ k ∈ S, w k = c' + H' • (p + s k)) (around : ∑ k ∈ S, m k • s k = 0) (kept : ∑ k ∈ S, m k • w k = (∑ k ∈ S, m k) • (c + H • p)) :
    c' + H' • p = c + H • p := by
  have e : ∑ k ∈ S, m k • w k = (∑ k ∈ S, m k) • (c' + H' • p) := by
    have : ∀ k ∈ S, m k • w k = m k • (c' + H' • p) + H' • (m k • s k) := fun k hk => by rw [law k hk]; module
    rw [sum_congr rfl this, sum_add_distrib, ← sum_smul, ← smul_sum, around, smul_zero, add_zero]
  exact smul_right_injective W hm.ne' (e.symm.trans kept)

/-- Two places are enough: the rate of the law is the same after. -/
theorem same_rate {p q c c' : W} (ne : p ≠ q) {H H' : ℝ} (a : c' + H' • p = c + H • p) (b : c' + H' • q = c + H • q) : H' = H ∧ c' = c := by
  have k : (H' - H) • (p - q) = 0 := by
    have := congrArg₂ (· - ·) a b
    linear_combination (norm := module) this
  have h : H' = H := by simpa [sub_eq_zero, ne] using k
  exact ⟨h, by rw [h] at a; exact add_right_cancel a⟩

/-- If the mean steps change by the kicks `e` and `f`, the change of the rate times the distance is the difference of the kicks. -/
theorem needs_kick {p q c c' e f : W} {H H' : ℝ} (a : c' + H' • p = c + H • p + e) (b : c' + H' • q = c + H • q + f) : |H' - H| * ‖p - q‖ = ‖e - f‖ := by
  have k : (H' - H) • (p - q) = e - f := by
    have := congrArg₂ (· - ·) a b
    linear_combination (norm := module) this
  rw [← k, norm_smul, Real.norm_eq_abs]

end PMCosmology.Flow
