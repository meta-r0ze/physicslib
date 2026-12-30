import PMCosmology.Sky.Flow
import E8Transitions.OpenRoom

/-!
# Is the rate of a sky kept by events?

`Flow.same_rate`: no event raises the rate of a sky with one law, if it keeps the mean step at its place. `E8Transitions.KeptStep` has what an event keeps: the momentum and the phase.

**From momentum to steps.** `slow`: the momentum of a slow record is its speed times `weight m = m/(8 (4 + m))`, with `m` its rest phase in units of the price of a hop. This is the matter of the twelve silent hops (`E8Transitions.RootHop`). So the kept sum is that of the steps, each with this weight. The kept phase is the sum of the `m`. **The two weights are not the same number.**
* `rate_ratio`: an event that changes the sum of the weights from `M` to `M'` at each place changes the rate to `H' = H · M / M'`.
* `same_kinds`: so if the kinds of the records at each place are the same after, or only move between places, the rate is kept.
* `parts_slow`: a record that goes over into two of less phase has **more** weight after, so the parts go slower. `no_push`: so no event that keeps the phase and splits a record speeds the sky up. `slow_bound`: the loss is at most the factor `1 + m/4`, for any number of parts.
* `push_bound`: the way back, light records that join to a heavy one, speeds up by the same factor at most. 

For a small rest phase the factor is one. **So a sky of records with small rest phases does not speed up and does not slow by such events.**

**Premises:** those of `E8Transitions.KeptStep`. Records are slow, so their speed is used to the first order and their phase is the rest phase. The motion is along an axis (`OpenRoom.speed`). Slow matter on the silent hops has the same weight in each direction, since the twelve are alike along the three axes (`ClockStep.round`).
-/

noncomputable section
open Filter Topology Finset
namespace PMCosmology.KeptRate
open E8Transitions

/-- The momentum of a slow record for each unit of its speed. -/
def weight (m : ℝ) : ℝ := m / (8 * (4 + m))

/-- **The momentum of a slow record is `weight m` times its speed.** -/
theorem slow {m : ℝ} (hm : 0 < m) : Tendsto (fun q => q / OpenRoom.speed m q) (𝓝[>] 0) (𝓝 (weight m)) := by
  have at0 : SilentPair.omega m 0 = m := by rw [OpenRoom.axis_rate]; simp [OpenRoom.square, Real.sqrt_sq hm.le]
  have d : HasDerivAt (OpenRoom.speed m) (8 * (4 + m) / m) 0 := by
    have a : HasDerivAt (fun q => 8 * Real.sin q * (8 + m - 4 * Real.cos q)) (8 * (4 + m)) 0 := by
      have s := (Real.hasDerivAt_sin 0).const_mul 8
      have c := ((Real.hasDerivAt_cos 0).const_mul 4).const_sub (8 + m)
      have p := s.mul c
      simp only [Real.sin_zero, Real.cos_zero] at p
      convert p using 1; ring
    have b := a.div (OpenRoom.rate_deriv hm 0) (by rw [at0]; exact hm.ne')
    simp only [at0, Real.sin_zero] at b
    exact b.congr_deriv (by field_simp; ring)
  have z : OpenRoom.speed m 0 = 0 := by simp [OpenRoom.speed]
  have t := (d.tendsto_slope_zero_right).inv₀ (by positivity)
  rw [show (8 * (4 + m) / m)⁻¹ = weight m by rw [weight, inv_div]] at t
  exact t.congr fun q => by simp [z, div_eq_mul_inv, mul_comm]

theorem weight_pos {m : ℝ} (hm : 0 < m) : 0 < weight m := by unfold weight; positivity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The rate goes as one over the weight.** At each of two places the weight is `M` before and `M'` after, and the momentum is kept. -/
theorem rate_ratio {p q c c' : W} (ne : p ≠ q) {H H' M M' : ℝ} (a : M' • (c' + H' • p) = M • (c + H • p)) (b : M' • (c' + H' • q) = M • (c + H • q)) : M' * H' = M * H := by
  have k : (M' * H' - M * H) • (p - q) = 0 := by
    have := congrArg₂ (· - ·) a b
    linear_combination (norm := module) this
  simpa [sub_eq_zero, ne] using k

/-- **The same kinds, the same rate**, for any numbers of parts `S` before and `T` after that stand around the place. `v` and `v'` are the weights. -/
theorem same_kinds {κ κ' : Type*} (S : Finset κ) (T : Finset κ') {v : κ → ℝ} {v' : κ' → ℝ} {s : κ → W} {w' s' : κ' → W} {p c c' : W} {H H' : ℝ}
    (pos : 0 < ∑ k ∈ T, v' k) (kinds : ∑ k ∈ T, v' k = ∑ k ∈ S, v k)
    (around : ∑ k ∈ S, v k • s k = 0) (around' : ∑ k ∈ T, v' k • s' k = 0) (law : ∀ k ∈ T, w' k = c' + H' • (p + s' k))
    (momentum : ∑ k ∈ T, v' k • w' k = ∑ k ∈ S, v k • (c + H • (p + s k))) : c' + H' • p = c + H • p := by
  refine Flow.parts_at T pos law around' ?_
  have : ∀ k ∈ S, v k • (c + H • (p + s k)) = v k • (c + H • p) + H • (v k • s k) := fun k _ => by module
  rw [momentum, sum_congr rfl this, sum_add_distrib, ← sum_smul, ← smul_sum, around, smul_zero, add_zero, kinds]

/-- **Two parts have more weight than the whole.** -/
theorem parts_slow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : weight (a + b) < weight a + weight b := by
  have x : a / (8 * (4 + (a + b))) < a / (8 * (4 + a)) := div_lt_div_of_pos_left ha (by positivity) (by linarith)
  have y : b / (8 * (4 + (a + b))) < b / (8 * (4 + b)) := div_lt_div_of_pos_left hb (by positivity) (by linarith)
  unfold weight; rw [add_div]; exact add_lt_add x y

section
variable {κ : Type*} (T : Finset κ) {m' : κ → ℝ} {m : ℝ} (h0 : 0 < m) (pos : ∀ k ∈ T, 0 < m' k) (sum : ∑ k ∈ T, m' k = m)
include h0 pos sum

omit h0 in
/-- The weight of all parts is between that of the whole and `m/32`. -/
theorem between : weight m ≤ ∑ k ∈ T, weight (m' k) ∧ ∑ k ∈ T, weight (m' k) ≤ m / 32 := by
  constructor
  · rw [weight]; nth_rw 1 [← sum]; rw [sum_div]
    refine sum_le_sum fun k hk => ?_
    have one : m' k ≤ m := sum ▸ single_le_sum (fun i hi => (pos i hi).le) hk
    exact div_le_div_of_nonneg_left (pos k hk).le (by have := pos k hk; positivity) (by linarith)
  · rw [← sum, sum_div]
    refine sum_le_sum fun k hk => ?_
    have := pos k hk
    exact div_le_div_of_nonneg_left this.le (by norm_num) (by linarith)

/-- **A record that splits does not speed the sky up.** -/
theorem no_push {H H' : ℝ} (hH : 0 ≤ H) (rate : (∑ k ∈ T, weight (m' k)) * H' = weight m * H) : H' ≤ H := by
  have b := (between T pos sum).1
  have w := weight_pos h0
  by_contra c
  have : weight m * H < (∑ k ∈ T, weight (m' k)) * H' := by nlinarith [mul_pos (w.trans_le b) (sub_pos.2 (not_le.1 c)), mul_le_mul_of_nonneg_right b hH]
  linarith

/-- **And it slows it by the factor `1 + m/4` at most.** -/
theorem slow_bound {H H' : ℝ} (hH : 0 ≤ H) (rate : (∑ k ∈ T, weight (m' k)) * H' = weight m * H) : H ≤ (1 + m / 4) * H' := by
  obtain ⟨a, b⟩ := between T pos sum
  have w := weight_pos h0
  have h' : 0 ≤ H' := by
    by_contra c
    nlinarith [mul_pos (w.trans_le a) (neg_pos.2 (not_le.1 c)), mul_nonneg w.le hH]
  have k : weight m * H ≤ m / 32 * H' := by rw [← rate]; exact mul_le_mul_of_nonneg_right b h'
  have e : weight m * ((1 + m / 4) * H') = m / 32 * H' := by unfold weight; field_simp; ring
  rw [← e] at k
  exact le_of_mul_le_mul_left k w

/-- **The way back**: light records that join to one with the phase `m` speed the sky up by the same factor at most. -/
theorem push_bound {H H' : ℝ} (hH : 0 ≤ H) (rate : weight m * H' = (∑ k ∈ T, weight (m' k)) * H) : H' ≤ (1 + m / 4) * H := by
  have b := (between T pos sum).2
  have w := weight_pos h0
  have k : weight m * H' ≤ m / 32 * H := by rw [rate]; exact mul_le_mul_of_nonneg_right b hH
  have e : weight m * ((1 + m / 4) * H) = m / 32 * H := by unfold weight; field_simp; ring
  rw [← e] at k
  exact le_of_mul_le_mul_left k w
end

end PMCosmology.KeptRate
