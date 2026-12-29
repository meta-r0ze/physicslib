import E8Action.Link.TickLight
import E8Action.SoftRegion
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The price of light from what persists

`TickLight`: the links have one price `g`. From `1/3` on the shortest wave runs away. Below `1/3` light is slower than matter without mass. The premise was that matter must not outrun light. Here it is a result, for matter with any rest phase `μ` (`ForwardStep.pair`).

**When can matter give off light?** Only if the phase and the momentum are both kept: `phase k = phase (k − K) + ω(K)`.

**At the price `1/3` it never can.** `no_room`: `phase k ≤ phase (k − K) + ω(K)` for every `k` and `K`, and `never`: with mass it is never equal. The proof is short. The phase of a wave of matter is an **angle between two unit vectors**, and so is that of light. Angles obey the triangle inequality. So a wave of matter persists at each speed.

**Below `cos² μ / 3` it can.** `gives_off`: if `3 g < cos² μ`, there is a wave of matter, along the diagonal of space with a quarter turn for each hop, that can go over to a slower one and a wave of light with both amounts kept. A charge writes on its links with each hop, so nothing holds it back, and it loses phase for ever. **So for each kind of charged matter that persists at every speed, `g ≥ cos² μ / 3`.** The speed of light on long waves is `√g`, and the highest speed of this matter along the diagonal is `cos μ / √3`.

**What is fixed.** With the bound from above, `cos² μ / 3 ≤ g < 1/3`, for the lightest charge (`ShortestWave`: each price in it holds for small phases with no charge that moves). The smaller its rest phase, the nearer to `1/3`: `window`. One price for matter of every rest phase would be `1/3` exactly (`one_price`), and this end is not in the window. A charge with a rest phase does not ask for it. Persistence does not choose in the window.

**At `1/3` itself.** The shortest wave grows by a fixed step in each tick (`TickLight.above_runs`). `stays`: every other wave stays bounded, by `1/(1 − g·size/4)`. `local_start`: on a ring of any even length, a kick at one place gives all the other waves together a mean square rate of at most `10`, for all time. The shortest wave has the share `1/L³` of the kick, and this goes to zero for long rings at a fixed time. On a fixed ring it grows for ever (`ShortestWave.share_fades`, `share_runs`).

**What this is not.** It is about free waves, one of matter and one of light. While a field acts on a charge the free walk is not a step (`JointStep.walk_loses`), so this gives no rule for a charge in a field, and no proof that it gives off nothing there.

**Premises.** Those of `TickLight`. That what both kept amounts allow does happen, if the charge writes on the links. The matter is that of `ForwardStep.pair`, with its two sectors.
-/

noncomputable section
open Finset InnerProductGeometry
namespace E8Action.LightPrice
open ForwardStep TickLight

/-! ## Waves as unit vectors -/

abbrev Space := EuclideanSpace ℝ (Fin 3 × Bool ⊕ Unit)

/-- The wave with the momentum `k`. -/
def arrow (k : Fin 3 → ℝ) : Space := WithLp.toLp 2 fun
  | .inl (j, true) => Real.cos (k j) / √3
  | .inl (j, false) => Real.sin (k j) / √3
  | .inr _ => 0

/-- The same, leaned by the rest phase `μ` out of the space of the waves. -/
def leaned (μ : ℝ) (k : Fin 3 → ℝ) : Space := WithLp.toLp 2 fun
  | .inl (j, true) => Real.cos μ * (Real.cos (k j) / √3)
  | .inl (j, false) => Real.cos μ * (Real.sin (k j) / √3)
  | .inr _ => Real.sin μ

theorem three : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem turn_mean (k K : Fin 3 → ℝ) : ∑ j, (Real.cos (k j) / √3 * (Real.cos (K j) / √3) + Real.sin (k j) / √3 * (Real.sin (K j) / √3)) = mean (fun j => k j - K j) := by
  simp only [Fin.sum_univ_three, mean, Real.cos_sub, div_mul_div_comm, three]; ring

theorem mean_self (k : Fin 3 → ℝ) : mean (fun j => k j - k j) = 1 := by simp [mean]; norm_num

theorem inner_arrow (k K : Fin 3 → ℝ) : inner ℝ (arrow k) (arrow K) = mean (fun j => k j - K j) := by
  rw [← turn_mean]
  simp [arrow, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_comm]

theorem inner_leaned (μ : ℝ) (k K : Fin 3 → ℝ) : inner ℝ (arrow k) (leaned μ K) = Real.cos μ * mean (fun j => k j - K j) := by
  rw [← turn_mean, mul_sum]
  simp [arrow, leaned, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by ring

theorem inner_both (μ : ℝ) (k K : Fin 3 → ℝ) : inner ℝ (leaned μ k) (leaned μ K) = Real.cos μ ^ 2 * mean (fun j => k j - K j) + Real.sin μ ^ 2 := by
  rw [← turn_mean, mul_sum]
  simp [leaned, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, sq]
  exact sum_congr rfl fun j _ => by ring

theorem unit_arrow (k : Fin 3 → ℝ) : ‖arrow k‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_arrow, mean_self, Real.sqrt_one]

theorem unit_leaned (μ : ℝ) (k : Fin 3 → ℝ) : ‖leaned μ k‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_both, mean_self, mul_one, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-! ## At the price `1/3` -/

theorem mean_le (K : Fin 3 → ℝ) : mean K ≤ 1 ∧ -1 ≤ mean K := by
  unfold mean
  constructor <;> linarith [Real.cos_le_one (K 0), Real.cos_le_one (K 1), Real.cos_le_one (K 2), Real.neg_one_le_cos (K 0), Real.neg_one_le_cos (K 1), Real.neg_one_le_cos (K 2)]

/-- The room that is left, with the lean of the matter in it. -/
theorem room (μ : ℝ) (k K : Fin 3 → ℝ) : phase μ k ≤ phase μ (k - K) + Real.arccos (Real.cos μ ^ 2 * mean K + Real.sin μ ^ 2) := by
  have t := angle_le_angle_add_angle (arrow k) (leaned μ K) (leaned μ 0)
  have a : angle (arrow k) (leaned μ 0) = phase μ k := by simp [angle, unit_arrow, unit_leaned, inner_leaned, phase]
  have b : angle (arrow k) (leaned μ K) = phase μ (k - K) := by simp only [angle, unit_arrow, unit_leaned, inner_leaned, phase, mul_one, div_one]; rfl
  have c : angle (leaned μ K) (leaned μ 0) = Real.arccos (Real.cos μ ^ 2 * mean K + Real.sin μ ^ 2) := by simp [angle, unit_leaned, inner_both]
  rwa [a, b, c] at t

/-- **Matter has no room to give off light.** `ω` is the wave of light with the momentum `K` at the price `1/3`. -/
theorem no_room (μ : ℝ) (k K : Fin 3 → ℝ) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = 1 / 3 * size K) : phase μ k ≤ phase μ (k - K) + ω := by
  refine (room μ k K).trans (add_le_add_right ?_ _)
  rw [← Real.arccos_cos w0 w1, (same_cone K ω).1 light]
  refine Real.arccos_le_arccos ?_
  nlinarith [(mean_le K).1, Real.sin_sq_add_cos_sq μ, sq_nonneg (Real.sin μ)]

/-- **With mass, never.** -/
theorem never {μ : ℝ} (hμ : Real.sin μ ≠ 0) (k : Fin 3 → ℝ) {K : Fin 3 → ℝ} (hK : mean K < 1) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = 1 / 3 * size K) :
    phase μ k < phase μ (k - K) + ω := by
  refine (room μ k K).trans_lt (add_lt_add_right ?_ _)
  rw [← Real.arccos_cos w0 w1, (same_cone K ω).1 light]
  have s : 0 < Real.sin μ ^ 2 := by positivity
  have t := Real.sin_sq_add_cos_sq μ
  have l := mean_le K
  refine Real.strictAntiOn_arccos ⟨l.2, l.1⟩ ⟨?_, ?_⟩ ?_ <;> nlinarith [sq_nonneg (Real.cos μ)]

/-! ## Below it -/

/-- The same number on each axis. -/
def diagonal (t : ℝ) : Fin 3 → ℝ := fun _ => t

theorem mean_diagonal (t : ℝ) : mean (diagonal t) = Real.cos t := by simp [mean, diagonal]; ring
theorem size_diagonal (t : ℝ) : size (diagonal t) = 12 * Real.sin (t / 2) ^ 2 := by simp [size, diagonal]; ring

/-- **A price below `cos² μ / 3` lets matter give off light.** The matter has a quarter turn for each hop along the diagonal. The light has the momentum `s` on each axis, and both the phase and the momentum are kept. -/
theorem gives_off {g μ : ℝ} (g0 : 0 < g) (hg : 3 * g < Real.cos μ ^ 2) (c0 : 0 < Real.cos μ) : ∃ s ω : ℝ, 0 < s ∧ s < Real.pi ∧ 0 < ω ∧ ω ≤ Real.pi / 2 ∧
    4 * Real.sin (ω / 2) ^ 2 = g * size (diagonal s) ∧ phase μ (diagonal (Real.pi / 2)) = phase μ (diagonal (Real.pi / 2) - diagonal s) + ω := by
  set a := √(3 * g) with ha
  have a2 : a ^ 2 = 3 * g := Real.sq_sqrt (by positivity)
  have a0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have aC : a < Real.cos μ := by nlinarith
  have C1 := Real.cos_le_one μ
  have C2 : Real.cos μ ^ 2 ≤ 1 := by nlinarith
  have a4 : a ^ 4 < Real.cos μ ^ 2 := by nlinarith [sq_nonneg (a ^ 2), sq_nonneg a]
  set y := (Real.cos μ ^ 2 - a ^ 2) / (Real.cos μ ^ 2 - a ^ 4) with hy
  have d0 : 0 < Real.cos μ ^ 2 - a ^ 4 := by linarith
  have y0 : 0 < y := div_pos (by nlinarith) d0
  have y1 : y < 1 := by rw [hy, div_lt_one d0]; nlinarith [sq_nonneg a]
  have ey : Real.cos μ ^ 2 * (1 - y) = a ^ 2 * (1 - a ^ 2 * y) := by rw [hy]; field_simp; ring
  have hh : 2 * (a ^ 2 * y) ≤ 1 := by
    rw [hy, mul_div_assoc', mul_div_assoc', div_le_one d0]
    nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg a, mul_nonneg (sub_nonneg.2 C2) (sq_nonneg a)]
  set r := √y with hr
  have r2 : r ^ 2 = y := Real.sq_sqrt y0.le
  have r0 : 0 < r := Real.sqrt_pos.2 y0
  have r1 : r < 1 := by nlinarith
  have ar : a * r < 1 := by nlinarith
  have ar0 : 0 < a * r := by positivity
  have quarter : Real.arcsin (a * r) ≤ Real.pi / 4 := by
    rw [Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.sin_pi_div_four]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have p2 := Real.sqrt_nonneg 2
    by_contra c
    nlinarith [not_le.1 c, mul_pow a r 2]
  refine ⟨2 * Real.arcsin r, 2 * Real.arcsin (a * r), by linarith [Real.arcsin_pos.2 r0], ?_, by linarith [Real.arcsin_pos.2 ar0], ?_, ?_, ?_⟩
  · have := Real.arcsin_lt_pi_div_two.2 r1; linarith
  · linarith [quarter]
  · rw [size_diagonal, mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) ar.le, Real.sin_arcsin (by linarith) r1.le]
    rw [mul_pow, a2]; ring
  · have w0 := Real.arcsin_pos.2 ar0
    have w1 : 2 * Real.arcsin (a * r) ≤ Real.pi / 2 := by linarith [quarter]
    have m : mean (diagonal (Real.pi / 2) - diagonal (2 * Real.arcsin r)) = Real.sin (2 * Real.arcsin r) := by
      rw [show diagonal (Real.pi / 2) - diagonal (2 * Real.arcsin r) = diagonal (Real.pi / 2 - 2 * Real.arcsin r) from rfl, mean_diagonal, Real.cos_pi_div_two_sub]
    have e : Real.cos μ * Real.sin (2 * Real.arcsin r) = Real.sin (2 * Real.arcsin (a * r)) := by
      rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_arcsin, Real.cos_arcsin, Real.sin_arcsin (by linarith) r1.le, Real.sin_arcsin (by linarith) ar.le]
      have f : Real.cos μ * √(1 - r ^ 2) = a * √(1 - (a * r) ^ 2) := by
        have u : 0 ≤ 1 - r ^ 2 := by nlinarith
        have v : 0 ≤ 1 - (a * r) ^ 2 := by nlinarith
        refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt u, Real.sq_sqrt v, mul_pow, r2]; exact ey
      linear_combination 2 * r * f
    rw [phase, phase, m, e, mean_diagonal, Real.cos_pi_div_two, mul_zero, Real.arccos_zero, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_sin (by linarith) w1]
    ring

/-! ## What is fixed -/

/-- **The window.** `gives_off` and `above_runs` leave the prices from `cos² μ / 3` to `1/3`. Its width is `sin² μ / 3`. -/
theorem window (μ : ℝ) : 1 / 3 - Real.cos μ ^ 2 / 3 = Real.sin μ ^ 2 / 3 := by linarith [Real.sin_sq_add_cos_sq μ]

/-- **One price for every rest phase.** -/
theorem one_price {g : ℝ} (up : g ≤ 1 / 3) (down : ∀ μ, 0 < μ → μ < Real.pi / 2 → Real.cos μ ^ 2 / 3 ≤ g) : g = 1 / 3 := by
  refine le_antisymm up (le_of_forall_pos_lt_add fun δ hδ => ?_)
  obtain ⟨μ, h0, h1, h2⟩ : ∃ μ, 0 < μ ∧ μ < Real.pi / 2 ∧ μ ^ 2 < δ := by
    refine ⟨min 1 (δ / 2), by positivity, (min_le_left _ _).trans_lt (by linarith [Real.pi_gt_three]), ?_⟩
    have a := min_le_left (1 : ℝ) (δ / 2)
    have b := min_le_right (1 : ℝ) (δ / 2)
    have c : 0 < min (1 : ℝ) (δ / 2) := by positivity
    nlinarith
  have d := down μ h0 h1
  have s : Real.sin μ ^ 2 ≤ μ ^ 2 := by
    have := Real.sin_le h0.le
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos])
    nlinarith
  linarith [Real.sin_sq_add_cos_sq μ]

/-! ## At `1/3` itself -/

/-- **Every other wave stays bounded.** -/
theorem stays {l : ℝ} (l0 : 0 ≤ l) (n : ℕ) : (run l n).2 ^ 2 * (1 - l / 4) ≤ 1 := by
  have k : (run l n).2 ^ 2 + l * (run l n).1 ^ 2 + l * ((run l n).1 * (run l n).2) = 1 := by
    induction n with
    | zero => simp [run]
    | succ n ih => rw [← ih]; simp only [run]; ring
  nlinarith [mul_nonneg l0 (sq_nonneg ((run l n).1 + (run l n).2 / 2))]

/-- The waves of a ring of the length `2 M`, counted from the shortest one. -/
def ring (M : ℕ) (c : Fin 3 → ℤ) : Fin 3 → ℝ := fun j => Real.pi + Real.pi * c j / M

theorem ring_room {M : ℕ} (hM : 0 < M) {c : Fin 3 → ℤ} (hc : c ∈ SoftRegion.box M) : (∑ j, (c j : ℝ) ^ 2) / (3 * M ^ 2) ≤ 1 - 1 / 3 * size (ring M c) / 4 := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : 1 - 1 / 3 * size (ring M c) / 4 = (∑ j, Real.sin (Real.pi * c j / M / 2) ^ 2) / 3 := by
    have h (j : Fin 3) : Real.sin (ring M c j / 2) ^ 2 = 1 - Real.sin (Real.pi * c j / M / 2) ^ 2 := by
      rw [ring, add_div, add_comm, Real.sin_add_pi_div_two, Real.cos_sq']
    rw [size, sum_congr rfl fun j _ => h j, sum_sub_distrib]
    simp; ring
  rw [e, show (∑ j, (c j : ℝ) ^ 2) / (3 * M ^ 2) = (∑ j, ((c j : ℝ) / M) ^ 2) / 3 by rw [sum_congr rfl fun j _ => div_pow (c j : ℝ) (M : ℝ) 2, ← sum_div]; field_simp]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by norm_num)
  simp only [SoftRegion.box, Fintype.mem_piFinset, Finset.mem_Icc] at hc
  have b : |(c j : ℝ)| ≤ M := by rw [abs_le]; exact_mod_cast hc j
  have b' : |(c j : ℝ) / M| ≤ 1 := by rw [abs_div, abs_of_pos m0, div_le_one m0]; exact b
  have q : Real.pi * c j / M / 2 = Real.pi / 2 * ((c j : ℝ) / M) := by ring
  rw [q, ← sq_abs, ← sq_abs (Real.sin _)]
  have pp := Real.pi_pos
  have u := Real.mul_abs_le_abs_sin (x := Real.pi / 2 * ((c j : ℝ) / M)) (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg ((c j : ℝ) / M)])
  have v : 2 / Real.pi * |Real.pi / 2 * ((c j : ℝ) / M)| = |(c j : ℝ) / M| := by rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]; field_simp
  rw [v] at u
  exact pow_le_pow_left₀ (abs_nonneg _) u 2

/-- The sum of `1/|c|²`, as `SoftRegion.inv_sum_le` for `1/|c|`. -/
theorem inv_sq_sum (M : ℕ) : ∑ c ∈ SoftRegion.box M with c ≠ 0, 1 / ∑ j, (c j : ℝ) ^ 2 ≤ 26 * M := by
  induction M with
  | zero =>
    rw [sum_eq_zero]; · simp
    intro c hc
    rw [mem_filter] at hc
    refine absurd (funext fun j => ?_) hc.2
    have := hc.1
    simp only [SoftRegion.box, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_zero, neg_zero] at this
    have := this j
    simp only [Pi.zero_apply]; omega
  | succ M ih =>
    have hsub := SoftRegion.box_mono (Nat.le_succ M)
    have hM : (0 : ℝ) < M + 1 := by positivity
    have sp : (SoftRegion.box (M + 1)).filter (· ≠ 0) = (SoftRegion.box M).filter (· ≠ 0) ∪ SoftRegion.box (M + 1) \ SoftRegion.box M := by
      ext c
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨a, b⟩
        by_cases h : c ∈ SoftRegion.box M
        · exact .inl ⟨h, b⟩
        · exact .inr ⟨a, h⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact ⟨hsub a, b⟩
        · exact ⟨a, fun h => b (h ▸ SoftRegion.zero_mem_box M)⟩
    rw [sp, sum_union (by rw [disjoint_left]; intro c a b; exact (mem_sdiff.1 b).2 (mem_filter.1 a).1)]
    have hshell : ∀ c ∈ SoftRegion.box (M + 1) \ SoftRegion.box M, 1 / ∑ j, (c j : ℝ) ^ 2 ≤ 1 / ((M : ℝ) + 1) ^ 2 := by
      intro c hc
      have hn := SoftRegion.nrm_ge (mem_sdiff.1 hc).2
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc ((M : ℝ) + 1) ^ 2 ≤ SoftRegion.nrm c ^ 2 := pow_le_pow_left₀ hM.le hn 2
        _ = _ := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have hcard : (((SoftRegion.box (M + 1) \ SoftRegion.box M).card : ℕ) : ℝ) = (2 * (M : ℝ) + 3) ^ 3 - (2 * M + 1) ^ 3 := by
      have h := card_sdiff_add_card_eq_card hsub
      rw [SoftRegion.card_box, SoftRegion.card_box] at h
      have h' : (((SoftRegion.box (M + 1) \ SoftRegion.box M).card : ℕ) : ℝ) + (((2 * M + 1) ^ 3 : ℕ) : ℝ) = (((2 * (M + 1) + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linear_combination h'
    have hsum := sum_le_card_nsmul _ _ _ hshell
    rw [nsmul_eq_mul, hcard] at hsum
    have key : ((2 * (M : ℝ) + 3) ^ 3 - (2 * M + 1) ^ 3) * (1 / ((M : ℝ) + 1) ^ 2) ≤ 26 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (M : ℝ), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    push_cast
    linarith

/-- **A local start stays bounded.** A kick at one place has the same share of each of the `(2M)³` waves. The sum is over all but the shortest one, and `n` is any time. -/
theorem local_start {M : ℕ} (hM : 0 < M) (n : ℕ) : (∑ c ∈ SoftRegion.box M with c ≠ 0, (run (1 / 3 * size (ring M c)) n).2 ^ 2) / (2 * M : ℝ) ^ 3 ≤ 10 := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have one : ∀ c ∈ (SoftRegion.box M).filter (· ≠ 0), (run (1 / 3 * size (ring M c)) n).2 ^ 2 ≤ 3 * M ^ 2 * (1 / ∑ j, (c j : ℝ) ^ 2) := by
    intro c hc
    obtain ⟨a, b⟩ := mem_filter.1 hc
    have p : 0 < ∑ j, (c j : ℝ) ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 b
      have hj : (c j : ℝ) ≠ 0 := by exact_mod_cast hj
      exact lt_of_lt_of_le (by positivity) (single_le_sum (f := fun i => (c i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (mem_univ j))
    have s := stays (l := 1 / 3 * size (ring M c)) (by unfold size; positivity) n
    have r := ring_room hM a
    have t : (run (1 / 3 * size (ring M c)) n).2 ^ 2 * ((∑ j, (c j : ℝ) ^ 2) / (3 * M ^ 2)) ≤ 1 := (mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans s
    rw [mul_one_div, le_div_iff₀ p]
    rwa [mul_div_assoc', div_le_one (by positivity)] at t
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left (inv_sq_sum M) (by positivity : (0 : ℝ) ≤ 3 * M ^ 2)
  nlinarith [pow_pos m0 3]

end E8Action.LightPrice
