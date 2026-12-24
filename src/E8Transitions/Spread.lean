import E8Transitions.StepCharge

/-!
# Nodes that meet only at one place spread for good

A fixed finite collection has places `x i` and steps `v i`. All quantities are sums over pairs, so they need no centre and no common step.
* `size`: the squared distances of all pairs. `trend`: the overlap of the distance and the relative step. `rate`: the squared relative steps.

**One tick.** `moves`: free movement gives `size' = size + 2 trend + rate` and `trend' = trend + rate`.

**A meeting** (`Meets`). At each place the sum of the steps of the nodes there is kept. Any number of nodes can meet, at any number of places at once. Over the collection the sum of the squares is kept. Then `trend` and `rate` are kept (`meeting_keeps`).

**The law** (`spread_law`). For each history of such meetings `sizeₙ = size₀ + 2 n trend₀ + n² rate`. So a collection with a relative step does not stay bounded (`not_bounded`), and `size / n²` tends to `rate` (`linear`): the mean distance grows in proportion to time, however often single
nodes turn.

**On E8** (`tick_meets`, `ticks_spread`). If each node takes a tick and each meeting keeps the sum of the ticks in E8, both conditions hold. The squares are kept by `StepCharge.charge_fin`.

**Where it stops.**
* Meetings at a distance: `apart_changes` gives the change of `trend`. It is not zero, and `Space.swing_returns` uses it to hold two nodes. One relative step of range is enough for that.
* Two become one: the collection is not fixed. A joined pair has the rate zero (`one_has_no_rate`). `Meeting.fuse_iff` says which pairs can.
* Other forward messages, which can put motion inside: the squares are not kept (`Space.rate_can_change`).
* The measure of space changes: then `moves` fails (`Growth`).

**Premise.** That nodes meet only at one place. No operation of the machine is known to bring two nodes to one place. The reference update joins two arrivals at one site, but it only moves values (`Birth.native_cannot_copy`).

This is motion in a space that does not grow. It is not the expansion law (`TwoAccounts`).
-/

noncomputable section
open Finset Filter Topology
open scoped RealInnerProductSpace
namespace E8Transitions.Spread

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def size (x : ι → W) : ℝ := ∑ i, ∑ j, ‖x i - x j‖ ^ 2
def trend (x v : ι → W) : ℝ := ∑ i, ∑ j, ⟪x i - x j, v i - v j⟫
def rate (v : ι → W) : ℝ := ∑ i, ∑ j, ‖v i - v j‖ ^ 2

/-- **One tick of free movement.** -/
theorem moves (x v : ι → W) : size (x + v) = size x + 2 * trend x v + rate v ∧ trend (x + v) v = trend x v + rate v := by
  constructor
  · simp only [size, trend, rate, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Pi.add_apply, show x i + v i - (x j + v j) = (x i - x j) + (v i - v j) by abel, norm_add_sq_real]
  · simp only [trend, rate, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Pi.add_apply, show x i + v i - (x j + v j) = (x i - x j) + (v i - v j) by abel, inner_add_left, real_inner_self_eq_norm_sq]

theorem trend_eq (x v : ι → W) : trend x v = 2 * (Fintype.card ι * ∑ i, ⟪x i, v i⟫ - ⟪∑ i, x i, ∑ i, v i⟫) := by
  simp only [trend, inner_sub_left, inner_sub_right, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_inner, inner_sum]
  rw [sum_comm (f := fun i j => ⟪x j, v i⟫)]
  ring

theorem rate_eq (v : ι → W) : rate v = 2 * (Fintype.card ι * ∑ i, ‖v i‖ ^ 2 - ‖∑ i, v i‖ ^ 2) := by
  have := trend_eq v v
  simpa only [trend, rate, real_inner_self_eq_norm_sq] using this

open Classical in
/-- A meeting at the places `x`: the steps `v` become `w`. -/
structure Meets (x v w : ι → W) : Prop where
  place : ∀ p, ∑ i ∈ univ.filter (fun i => x i = p), v i = ∑ i ∈ univ.filter (fun i => x i = p), w i
  square : ∑ i, ‖v i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2

omit [InnerProductSpace ℝ W] in
open Classical in
theorem Meets.sum {x v w : ι → W} (h : Meets x v w) : ∑ i, v i = ∑ i, w i := by
  rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x) (fun i _ => mem_image_of_mem x (mem_univ i)), ← sum_fiberwise_of_maps_to (g := x) (t := univ.image x) (fun i _ => mem_image_of_mem x (mem_univ i))]
  exact sum_congr rfl fun p _ => h.place p

open Classical in
/-- **A meeting at one place keeps the trend and the rate.** -/
theorem meeting_keeps {x v w : ι → W} (h : Meets x v w) : trend x v = trend x w ∧ rate v = rate w := by
  have a : ∑ i, ⟪x i, v i⟫ = ∑ i, ⟪x i, w i⟫ := by
    have k (u : ι → W) : ∑ i, ⟪x i, u i⟫ = ∑ p ∈ univ.image x, ⟪p, ∑ i ∈ univ.filter (fun i => x i = p), u i⟫ := by
      rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x) (fun i _ => mem_image_of_mem x (mem_univ i))]
      refine sum_congr rfl fun p _ => ?_
      rw [inner_sum]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    rw [k, k]
    exact sum_congr rfl fun p _ => by rw [h.place p]
  exact ⟨by rw [trend_eq, trend_eq, a, h.sum], by rw [rate_eq, rate_eq, h.square, h.sum]⟩

/-- A history: from tick `n` to the next each node takes the step `v n`. Then the nodes at one place can meet. -/
structure History (x v : ℕ → ι → W) : Prop where
  move : ∀ n, x (n + 1) = x n + v n
  meet : ∀ n, Meets (x (n + 1)) (v n) (v (n + 1))

/-- **The law of spreading.** -/
theorem spread_law {x v : ℕ → ι → W} (h : History x v) (n : ℕ) :
    size (x n) = size (x 0) + 2 * n * trend (x 0) (v 0) + n ^ 2 * rate (v 0) ∧ trend (x n) (v n) = trend (x 0) (v 0) + n * rate (v 0) ∧ rate (v n) = rate (v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have m := moves (x n) (v n)
    rw [← h.move n] at m
    have k := meeting_keeps (h.meet n)
    refine ⟨?_, ?_, by rw [← k.2, c]⟩
    · rw [m.1, a, b, c]; push_cast; ring
    · rw [← k.1, m.2, b, c]; push_cast; ring

/-- **In proportion to time.** -/
theorem linear {x v : ℕ → ι → W} (h : History x v) : Tendsto (fun n : ℕ => size (x n) / n ^ 2) atTop (𝓝 (rate (v 0))) := by
  have i := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t : Tendsto (fun n : ℕ => size (x 0) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) + 2 * trend (x 0) (v 0) * (n : ℝ)⁻¹ + rate (v 0)) atTop (𝓝 (size (x 0) * (0 * 0) + 2 * trend (x 0) (v 0) * 0 + rate (v 0))) :=
    (((i.mul i).const_mul _).add (i.const_mul _)).add_const _
  simp only [mul_zero, zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [(spread_law h n).1]
  field_simp

/-- **It does not stay bounded.** -/
theorem not_bounded {x v : ℕ → ι → W} (h : History x v) (r : 0 < rate (v 0)) : Tendsto (fun n => size (x n)) atTop atTop := by
  have t := (linear h).pos_mul_atTop r (tendsto_pow_atTop (two_ne_zero) |>.comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop)
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp]
  field_simp

/-! ## Where it stops -/

/-- **A meeting at a distance changes the trend.** Two nodes exchange their steps. -/
theorem apart_changes (x y v w : W) : trend ![x, y] ![w, v] = trend ![x, y] ![v, w] - 4 * ⟪x - y, v - w⟫ := by
  simp only [trend, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, inner_zero_left, zero_add, add_zero]
  rw [show w - v = -(v - w) by abel, show y - x = -(x - y) by abel, inner_neg_right, inner_neg_left, inner_neg_left, inner_neg_right]
  ring

omit [InnerProductSpace ℝ W] in
theorem one_has_no_rate (v : Fin 1 → W) : rate v = 0 := by simp [rate]

/-! ## On E8 -/

open E8Substrate E8Substrate.Lattices E8Action.ClockRing Space TickSpeeds

open Classical in
/-- **Ticks that keep their sum at each place meet in this sense.** -/
theorem tick_meets (x : ι → EuclideanSpace ℝ (Fin 3)) (r s : ι → V) (hr : ∀ i, r i ∈ ticks) (hs : ∀ i, s i ∈ ticks) (h : ∀ p, ∑ i ∈ univ.filter (fun i => x i = p), r i = ∑ i ∈ univ.filter (fun i => x i = p), s i) :
    Meets x (fun i => point (r i)) (fun i => point (s i)) := by
  let f : V →+ EuclideanSpace ℝ (Fin 3) := ⟨⟨point, by ext i; simp [point, place, pairing]⟩, point_add⟩
  have f' (T : Finset ι) (u : ι → V) : ∑ i ∈ T, point (u i) = point (∑ i ∈ T, u i) := (map_sum f u T).symm
  have total : ∑ i, r i = ∑ i, s i := by
    rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x) (fun i _ => mem_image_of_mem x (mem_univ i)), ← sum_fiberwise_of_maps_to (g := x) (t := univ.image x) (fun i _ => mem_image_of_mem x (mem_univ i))]
    exact sum_congr rfl fun p _ => h p
  refine ⟨fun p => by rw [f', f']; convert congrArg point (h p), ?_⟩
  let g : V →+ ℤ := ⟨⟨fun v => pairing v hop, by simp [pairing]⟩, fun a b => pair_add_left a b hop⟩
  have k (u : ι → V) (hu : ∀ i, u i ∈ ticks) : ∑ i, ‖point (u i)‖ ^ 2 = (pairing (∑ i, u i) hop : ℝ) / 4 := by
    rw [show pairing (∑ i, u i) hop = ∑ i, pairing (u i) hop from map_sum g u _, Int.cast_sum, sum_div]
    exact sum_congr rfl fun i _ => by rw [point_far, charge _ (mem_ticks.1 (hu i)).1 (mem_ticks.1 (hu i)).2]
  rw [k r hr, k s hs, total]

open Classical in
/-- **On E8.** Nodes take ticks and meet only where they are together. If two of them ever differ in their step in space, the collection grows without bound, in proportion to time. -/
theorem ticks_spread (x : ℕ → ι → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ι → V) (hr : ∀ n i, r n i ∈ ticks) (move : ∀ n i, x (n + 1) i = x n i + point (r n i))
    (meet : ∀ n p, ∑ i ∈ univ.filter (fun i => x (n + 1) i = p), r n i = ∑ i ∈ univ.filter (fun i => x (n + 1) i = p), r (n + 1) i) {i j : ι} (ne : place (r 0 i) ≠ place (r 0 j)) :
    Tendsto (fun n => size (x n)) atTop atTop ∧ Tendsto (fun n : ℕ => size (x n) / n ^ 2) atTop (𝓝 (rate fun i => point (r 0 i))) := by
  have h : History x (fun n i => point (r n i)) := ⟨fun n => funext (move n), fun n => tick_meets _ _ _ (hr n) (hr (n + 1)) (meet n)⟩
  have l := linear h
  have b := not_bounded h
  refine ⟨b ?_, l⟩
  clear l b
  have p : 0 < ‖point (r 0 i) - point (r 0 j)‖ ^ 2 := by
    rw [← point_sub, point_far]
    have a := far_nonneg (r 0 i - r 0 j)
    have b : far (r 0 i - r 0 j) ≠ 0 := fun e => ne (by rw [far_zero, place_sub, sub_eq_zero] at e; exact e)
    have : 0 < far (r 0 i - r 0 j) := lt_of_le_of_ne a b.symm
    have : (0 : ℝ) < far (r 0 i - r 0 j) := by exact_mod_cast this
    linarith
  refine p.trans_le ((single_le_sum (f := fun j => ‖point (r 0 i) - point (r 0 j)‖ ^ 2) (fun j _ => by positivity) (mem_univ j)).trans ?_)
  exact single_le_sum (f := fun i => ∑ j, ‖point (r 0 i) - point (r 0 j)‖ ^ 2) (fun i _ => sum_nonneg fun j _ => by positivity) (mem_univ i)

end E8Transitions.Spread
