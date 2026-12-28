import E8Transitions.OneWave

/-!
# Why has light the speed of matter?

Light on the twelve silent roots has a price of its own, so its speed `a`, in units of the speed of matter, is free at first. Two things can go wrong along an axis:
* **a charge sheds light**, if it can lose rate and momentum to one wave of light;
* **a wave of light breaks**, if it alone has enough for a pair.

This module asks what light matter allows.
* `slower_sheds`: if light is slower than matter, or as fast (`a ≤ 1`), then for light enough matter some charge sheds light.
* `faster_breaks`: if light is faster (`a > 1`), then for light enough matter some wave of light breaks.
* `no_price`: **so no price of light holds each charge and each wave, for matter of each mass.**
* `long_sheds`, `long_breaks`: and this happens at waves as long as one likes, if the matter is light enough for them.

**Then which speed is best?** Take charges by how fast they are, so with the momentum `t m` for a number `t` that does not depend on the mass.
* `sheds_slow`: if light is slower than matter by any part, there is such a `t`, and the charge sheds light to come to rest, for each small mass.
* `equal_holds`: if the speeds are the same, a charge does not shed light to come to rest as long as `24 r³ ≤ m` and `r ≤ 1/4`, where `16 r` is the rate of the light. For a small mass this has room for each `t`.

* `equal_whole`: if the speeds are the same, no wave of light breaks, for each mass and each wave (`OneWave.one_wave_lt`).

**So only at the same speed do charges of each speed below that of light hold, in the limit of light matter.** Nothing of relativity is put in. What is asked is that things last. What fails at the same speed is at the short end. There a fast charge sheds light until it is slower (`w = 1`, `RootHop.even_forced`), and it is still there after it.

**Limits.** Along one axis, with the matter of `RootHop`. For the last two the charge comes to rest. That it stops at a slower motion is by number (`tools/silent_light.py`). "Light enough" depends on `a`.
-/

noncomputable section
namespace E8Transitions.LightSpeed
open SilentPair OpenRoom Filter Topology

/-- The rate of matter with no mass, squared, at the cosine `c` of half the momentum. -/
theorem massless (k : ℝ) : square 0 k = 128 * (1 - Real.cos (k / 2)) * (1 + Real.cos (k / 2)) * (2 - Real.cos (k / 2) ^ 2) := by
  have c := Real.cos_two_mul (k / 2)
  have t := Real.sin_sq_add_cos_sq k
  rw [show 2 * (k / 2) = k by ring] at c
  have s : Real.sin k ^ 2 = 1 - (2 * Real.cos (k / 2) ^ 2 - 1) ^ 2 := by rw [← c]; linarith
  rw [square, s, c]; ring

/-- The rate changes with the mass with no jump. -/
theorem in_mass (q : ℝ) : Continuous fun m => Real.sqrt (square m q) := by unfold square; fun_prop

theorem at_rest_square {m : ℝ} (hm : 0 ≤ m) : Real.sqrt (square m 0) = m := by simp [square, Real.sqrt_sq hm]

theorem light_pos {k : ℝ} (h0 : 0 < k) (h1 : k < Real.pi) : 0 < lightRate k := by
  have := Real.sin_pos_of_pos_of_lt_pi (show 0 < k / 4 by linarith) (by linarith [Real.pi_pos])
  unfold lightRate; positivity

theorem cos_half {k : ℝ} (h0 : 0 < k) (h1 : k < Real.pi) : 0 < Real.cos (k / 2) ∧ Real.cos (k / 2) < 1 :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩, by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos] : k / 2 ≤ Real.pi) (by linarith : (0 : ℝ) < k / 2)⟩

/-- **With no mass matter outruns light of the same speed**, as long as `cos (k/2)` is over `0.62`, so for all long waves. -/
theorem outruns {k : ℝ} (h0 : 0 < k) (h1 : k < Real.pi) (long : 1 < (1 + Real.cos (k / 2)) * (2 - Real.cos (k / 2) ^ 2) / 2) : lightRate k < Real.sqrt (square 0 k) := by
  obtain ⟨c0, c1⟩ := cos_half h0 h1
  refine (Real.lt_sqrt (light_pos h0 h1).le).2 ?_
  rw [light_square, massless]
  nlinarith [sub_pos.2 c1]

theorem long_ok {c : ℝ} (h0 : 3 / 4 ≤ c) (h1 : c < 1) : 1 < (1 + c) * (2 - c ^ 2) / 2 := by nlinarith [mul_pos (sub_pos.2 h1) (show 0 < c ^ 2 + 2 * c by nlinarith)]

/-- Cosines near one: a wave longer than any bound. -/
theorem near_one {c K : ℝ} (hc : c < 1) (hK : 0 < K) : ∃ k, 0 < k ∧ k < K ∧ k < Real.pi ∧ c < Real.cos (k / 2) := by
  have t : Tendsto (fun k : ℝ => Real.cos (k / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun k : ℝ => Real.cos (k / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have e := (t.eventually (lt_mem_nhds hc)).and ((Ioo_mem_nhdsGT (lt_min hK Real.pi_pos)))
  obtain ⟨k, h, h2⟩ := e.exists
  exact ⟨k, h2.1, h2.2.trans_le (min_le_left _ _), h2.2.trans_le (min_le_right _ _), h⟩

/-- **Slow light is shed**: for light matter a charge has enough for itself at rest and one wave of light, at waves as long as one likes. -/
theorem long_sheds {a K : ℝ} (ha : a ≤ 1) (hK : 0 < K) : ∃ k, 0 < k ∧ k < K ∧ k < Real.pi ∧ ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → omega m 0 + a * lightRate k < omega m k := by
  obtain ⟨k, k0, kK, kp, c⟩ := near_one (show (3 / 4 : ℝ) < 1 by norm_num) hK
  refine ⟨k, k0, kK, kp, ?_⟩
  have out := outruns k0 kp (long_ok c.le (cos_half k0 kp).2)
  have l := light_pos k0 kp
  have t : Tendsto (fun m => Real.sqrt (square m k) - m) (𝓝[>] 0) (𝓝 (Real.sqrt (square 0 k) - 0)) :=
    (((in_mass k).sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have e := t.eventually (lt_mem_nhds (show a * lightRate k < Real.sqrt (square 0 k) - 0 by nlinarith))
  obtain ⟨m₀, hm₀, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 e
  refine ⟨m₀, hm₀, fun m m0 mm => ?_⟩
  have := h ⟨m0, mm⟩
  simp only [Set.mem_ofPred_eq] at this
  rw [axis_rate, axis_rate, at_rest_square m0.le]; linarith

/-- **Fast light breaks**: for light matter one wave of it has enough for a pair, at waves as long as one likes. -/
theorem long_breaks {a K : ℝ} (ha : 1 < a) (hK : 0 < K) : ∃ k, 0 < k ∧ k < K ∧ k < Real.pi ∧ ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → omega m (k / 2) + omega m (k - k / 2) < a * lightRate k := by
  have near : (3 - 2 * a ^ 2 : ℝ) < 1 := by nlinarith
  obtain ⟨k, k0, kK, kp, c⟩ := near_one near hK
  refine ⟨k, k0, kK, kp, ?_⟩
  have l := light_pos k0 kp
  have pair : 2 * Real.sqrt (square 0 (k / 2)) < a * lightRate k := by
    have : Real.sqrt (square 0 (k / 2)) < a * lightRate k / 2 := by
      refine (Real.sqrt_lt' (by positivity)).2 ?_
      have q : square 0 (k / 2) = 32 * (1 - Real.cos (k / 2)) * (3 - Real.cos (k / 2)) := by
        have := Real.sin_sq_add_cos_sq (k / 2)
        rw [square]; linear_combination 32 * this
      have li := light_square k
      have c1 := (cos_half k0 kp).2
      rw [q, div_pow, mul_pow, li]
      nlinarith [mul_pos (sub_pos.2 c1) (sub_pos.2 c)]
    linarith
  have t : Tendsto (fun m => 2 * Real.sqrt (square m (k / 2))) (𝓝[>] 0) (𝓝 (2 * Real.sqrt (square 0 (k / 2)))) :=
    ((continuous_const.mul (in_mass (k / 2))).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨m₀, hm₀, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (t.eventually (gt_mem_nhds pair))
  refine ⟨m₀, hm₀, fun m m0 mm => ?_⟩
  have := h ⟨m0, mm⟩
  simp only [Set.mem_ofPred_eq] at this
  rw [show k - k / 2 = k / 2 by ring, axis_rate]; linarith

/-- The mass comes in by itself: what is left is the massless square, and one term with both. -/
theorem split_mass (m k : ℝ) : square m k = square 0 k + m ^ 2 + 32 * m * (1 - Real.cos (k / 2) ^ 2) := by
  have c := Real.cos_two_mul (k / 2)
  rw [show 2 * (k / 2) = k by ring] at c
  rw [square, square, c]; ring

/-- **At the same speed a charge holds itself**, as long as `24 r³ ≤ m`, with `16 r` the rate of the light. -/
theorem equal_holds {m k r : ℝ} (hm : 0 < m) (r0 : 0 ≤ r) (r1 : r ≤ 1 / 4) (is : lightRate k = 16 * r) (small : 24 * r ^ 3 ≤ m) : omega m k ≤ omega m 0 + lightRate k := by
  have u : 1 - Real.cos (k / 2) = r ^ 2 := by have := light_square k; rw [is] at this; linarith
  have c : Real.cos (k / 2) = 1 - r ^ 2 := by linarith
  rw [axis_rate, axis_rate, at_rest_square hm.le, is]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [split_mass, massless, c]
  have r3 : 0 ≤ r ^ 3 := by positivity
  have key : 0 ≤ r * (m - 24 * r ^ 3) := mul_nonneg r0 (by linarith)
  have a : 0 ≤ r * m * (1 / 4 - r) := mul_nonneg (mul_nonneg r0 hm.le) (by linarith)
  have b : 0 ≤ r ^ 6 := by positivity
  have q : r ^ 2 ≤ 1 / 16 := by nlinarith
  have d : 0 ≤ r ^ 6 * (4 - r ^ 2) := mul_nonneg b (by linarith)
  have e : 0 ≤ m * r ^ 4 := by positivity
  nlinarith

/-- **Slower light is shed by charges of a fixed speed**, for each small mass. The momentum is `t` times the mass. -/
theorem sheds_slow {a : ℝ} (a0 : 0 ≤ a) (ha : a < 1) : ∃ t > 0, ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → omega m 0 + a * lightRate (t * m) < omega m (t * m) := by
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have ss : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- a momentum for which the smooth rates already shed
  obtain ⟨t, t0, ht⟩ : ∃ t > 0, (1 + 4 * Real.sqrt 2 * a * t) ^ 2 < 1 + 32 * t ^ 2 := by
    refine ⟨2 * (Real.sqrt 2 / (1 - a)), by have := sub_pos.2 ha; positivity, ?_⟩
    have d := sub_pos.2 ha
    set T := 2 * (Real.sqrt 2 / (1 - a)) with hT
    have T0 : 0 < T := by positivity
    have e : T * (1 - a) = 2 * Real.sqrt 2 := by rw [hT]; field_simp
    have : 32 * T ^ 2 * (1 - a) * (1 + a) - 8 * Real.sqrt 2 * a * T = 8 * Real.sqrt 2 * T * (8 * (1 + a) - a) := by
      linear_combination 32 * T * (1 + a) * e
    have p : 0 < 8 * Real.sqrt 2 * T * (8 * (1 + a) - a) := by have : 0 < 8 * (1 + a) - a := by linarith
                                                               positivity
    have open_ : (1 + 4 * Real.sqrt 2 * a * T) ^ 2 = 1 + 8 * Real.sqrt 2 * a * T + 32 * a ^ 2 * T ^ 2 := by linear_combination 16 * a ^ 2 * T ^ 2 * ss
    rw [open_]; nlinarith
  refine ⟨t, t0, ?_⟩
  have lim : Tendsto (fun m : ℝ => 1 + 32 * t ^ 2 * (1 - (t * m) ^ 2 / 6) ^ 2 - (1 + 4 * Real.sqrt 2 * a * t) ^ 2) (𝓝[>] 0) (𝓝 (1 + 32 * t ^ 2 * (1 - (t * 0) ^ 2 / 6) ^ 2 - (1 + 4 * Real.sqrt 2 * a * t) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have pos : (0 : ℝ) < 1 + 32 * t ^ 2 * (1 - (t * 0) ^ 2 / 6) ^ 2 - (1 + 4 * Real.sqrt 2 * a * t) ^ 2 := by norm_num; linarith
  obtain ⟨m₁, hm₁, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (lim.eventually (lt_mem_nhds pos))
  refine ⟨min m₁ (1 / t), lt_min hm₁ (by positivity), fun m m0 mm => ?_⟩
  have good := h ⟨m0, mm.trans_le (min_le_left _ _)⟩
  simp only [Set.mem_ofPred_eq] at good
  have k0 : 0 < t * m := by positivity
  have k1 : t * m ≤ 1 := by
    have := (mm.trans_le (min_le_right _ _)).le
    calc t * m ≤ t * (1 / t) := mul_le_mul_of_nonneg_left this t0.le
      _ = 1 := by field_simp
  have light : lightRate (t * m) ≤ 4 * Real.sqrt 2 * (t * m) := by
    have := Real.sin_le (show 0 ≤ t * m / 4 by positivity)
    unfold lightRate; nlinarith
  have sin : t * m * (1 - (t * m) ^ 2 / 6) ≤ Real.sin (t * m) := by
    have := abs_le.1 (Real.abs_sub_sin_le (t * m))
    rw [abs_of_pos k0] at this
    nlinarith [this.2]
  have f0 : 0 ≤ t * m * (1 - (t * m) ^ 2 / 6) := mul_nonneg k0.le (by nlinarith)
  rw [axis_rate, axis_rate, at_rest_square m0.le]
  refine (Real.lt_sqrt (by have := light_pos k0 (by linarith [Real.pi_gt_three]); positivity)).2 ?_
  have up : (m + a * lightRate (t * m)) ^ 2 ≤ (m + 4 * Real.sqrt 2 * a * (t * m)) ^ 2 := by
    refine pow_le_pow_left₀ (by have := light_pos k0 (by linarith [Real.pi_gt_three]); positivity) ?_ 2
    nlinarith [mul_le_mul_of_nonneg_left light a0]
  have down : m ^ 2 + 32 * (t * m * (1 - (t * m) ^ 2 / 6)) ^ 2 ≤ square m (t * m) := by
    have := pow_le_pow_left₀ f0 sin 2
    have c := Real.cos_le_one (t * m)
    unfold square; nlinarith
  have mid : (m + 4 * Real.sqrt 2 * a * (t * m)) ^ 2 < m ^ 2 + 32 * (t * m * (1 - (t * m) ^ 2 / 6)) ^ 2 := by
    have := mul_pos (pow_pos m0 2) good
    nlinarith
  linarith

/-- **Light as fast as matter does not break**, however the pair shares the momentum. -/
theorem equal_whole {m k q : ℝ} (hm : 0 < m) (h0 : 0 ≤ k) (h1 : k ≤ Real.pi) : lightRate k < omega m q + omega m (k - q) := by
  have r : lightRate k = 16 * Real.sqrt (1 - Real.cos (k / 2)) := by
    have l : 0 ≤ lightRate k := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ k / 4 by linarith) (by linarith [Real.pi_pos])
      unfold lightRate; positivity
    have c := Real.cos_le_one (k / 2)
    refine (sq_eq_sq₀ l (by positivity)).1 ?_
    rw [light_square, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [r]; exact OneWave.one_wave_lt hm h0 h1

theorem slower_sheds {a : ℝ} (ha : a ≤ 1) : ∃ k, 0 < k ∧ k < Real.pi ∧ ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → omega m 0 + a * lightRate k < omega m k :=
  let ⟨k, h0, _, h1, h⟩ := long_sheds ha one_pos
  ⟨k, h0, h1, h⟩

theorem faster_breaks {a : ℝ} (ha : 1 < a) : ∃ k, 0 < k ∧ k < Real.pi ∧ ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → omega m (k / 2) + omega m (k - k / 2) < a * lightRate k :=
  let ⟨k, h0, _, h1, h⟩ := long_breaks ha one_pos
  ⟨k, h0, h1, h⟩

/-- **No price of light holds each charge and each wave of light**, for matter that is light enough. -/
theorem no_price (a : ℝ) : ∃ k, 0 < k ∧ k < Real.pi ∧ ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ →
    (omega m 0 + a * lightRate k < omega m k ∨ omega m (k / 2) + omega m (k - k / 2) < a * lightRate k) := by
  rcases le_or_gt a 1 with h | h
  · obtain ⟨k, h0, h1, m, hm, H⟩ := slower_sheds h
    exact ⟨k, h0, h1, m, hm, fun x a b => .inl (H x a b)⟩
  · obtain ⟨k, h0, h1, m, hm, H⟩ := faster_breaks h
    exact ⟨k, h0, h1, m, hm, fun x a b => .inr (H x a b)⟩

end E8Transitions.LightSpeed
