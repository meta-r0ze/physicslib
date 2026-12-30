import E8Action.TwinTests

/-!
# Speed of the light species in the twin-free walk

With `μ = 0` (`a = −r`, `b = r`) the trace formula gives `tr W = 2(cos² r · cos k + sin² r)`.
A quasi-energy `ω` with `2 cos ω = tr W` therefore satisfies

  `1 − cos ω = cos² r · (1 − cos k)`   (`massless_dispersion`),

so near `k = 0` the light species moves at speed `|cos r|` (`speed_sq`). It equals the
substrate's unit speed only if `sin r = 0`, and then the twin at `k = π` returns to the
gapless quasi-energy `π` (`unit_speed_ungaps_twin`).

**What a step of longer reach does.** One step of the walk reaches one link.
* `reach_one`: take a step with the half trace `a + b cos k`, a wave of zero gap at `k = 0`, and unit speed.
  Then the half trace is `cos k`, and the twin is there at `k = π`. **With a reach of one link in a tick, no
  choice of `a` and `b` gives unit speed without the twin.** Then all fields have to share the slower speed `|cos r|`.
* `two_steps`, `two_steps_no_twin`: two steps with `cos² r = 1/4` in one tick reach two links. **The speed is one,
  no other wave has the quasi-energy zero, and none comes to `π`**: the half trace is `−1/2` or more.

These walks have an order of steps. A forced hop keeps no bill when links act on it (`E8Transitions.WhichHop.no_bill`),
so this does not choose the step of matter.
-/

noncomputable section
namespace E8Action.WalkSpeed
open E8Action.TwinTests

theorem massless_trace (r k : ℝ) :
    (Wp (-r) r k).trace = 2 * (Real.cos r ^ 2 * Real.cos k + Real.sin r ^ 2) := by
  rw [Wp_trace, Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem massless_dispersion {r k ω : ℝ}
    (h : (2 * Real.cos ω : ℂ) = (Wp (-r) r k).trace) :
    1 - Real.cos ω = Real.cos r ^ 2 * (1 - Real.cos k) := by
  rw [massless_trace] at h
  have h' : 2 * Real.cos ω = 2 * (Real.cos r ^ 2 * Real.cos k + Real.sin r ^ 2) := by
    exact_mod_cast h
  have := Real.sin_sq_add_cos_sq r
  nlinarith

/-- Small-`k` limit: `(1 − cos ω)/(1 − cos k) = cos² r`, i.e. speed `|cos r|`. -/
theorem speed_sq {r k ω : ℝ} (hk : Real.cos k ≠ 1)
    (h : (2 * Real.cos ω : ℂ) = (Wp (-r) r k).trace) :
    (1 - Real.cos ω) / (1 - Real.cos k) = Real.cos r ^ 2 := by
  rw [massless_dispersion h]
  have : 1 - Real.cos k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  field_simp

/-- Unit speed (`cos² r = 1`) puts the twin back at the gapless quasi-energy `π`. -/
theorem unit_speed_ungaps_twin {r : ℝ} (h : Real.cos r ^ 2 = 1) :
    (Wp (0 - r) r Real.pi).trace = -2 := by
  rw [twin_point]
  have hs : Real.sin r ^ 2 = 0 := by have := Real.sin_sq_add_cos_sq r; linarith
  have h2 : Real.cos (2*r - 0) = 1 := by
    rw [sub_zero, Real.cos_two_mul]; linarith
  rw [h2]; push_cast; ring

/-- **Reach one.** Zero gap at `k = 0` is `a + b = 1`. Unit speed is the ratio of `speed_sq` equal to one. -/
theorem reach_one {a b k : ℝ} (hk : Real.cos k ≠ 1) (rest : a + b = 1)
    (speed : (1 - (a + b * Real.cos k)) / (1 - Real.cos k) = 1) :
    a = 0 ∧ b = 1 ∧ a + b * Real.cos Real.pi = -1 := by
  have n : 1 - Real.cos k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  rw [div_eq_one_iff_eq n] at speed
  have h : a * (1 - Real.cos k) = 0 := by linear_combination -speed - Real.cos k * rest
  have ha : a = 0 := (mul_eq_zero.mp h).resolve_right n
  subst ha
  have hb : b = 1 := by linarith
  subst hb
  simp

/-- **Two steps in one tick**, with `cos² r = 1/4`. To second order in `k` this is `2 cos k`, so the speed is one. -/
theorem two_steps {r : ℝ} (hr : Real.cos r ^ 2 = 1 / 4) (k : ℝ) :
    (Wp (-r) r k * Wp (-r) r k).trace = ((2 * (Real.cos k + (1 - Real.cos k) ^ 2 / 8) : ℝ) : ℂ) := by
  have hs : Real.sin r ^ 2 = 3 / 4 := by have := Real.sin_sq_add_cos_sq r; linarith
  have t : (Wp (-r) r k).trace = ((2 * (1 / 4 * Real.cos k + 3 / 4) : ℝ) : ℂ) := by
    rw [massless_trace, ← hr, ← hs]; push_cast; ring
  have d := Wp_det (-r) r k
  generalize Wp (-r) r k = M at t d ⊢
  rw [Matrix.trace_fin_two] at t
  rw [Matrix.det_fin_two] at d
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast at t ⊢
  linear_combination (M 0 0 + M 1 1 + 2 * (1 / 4 * Complex.cos k + 3 / 4)) * t - 2 * d

theorem two_steps_no_twin (k : ℝ) :
    -(1 / 2) ≤ Real.cos k + (1 - Real.cos k) ^ 2 / 8 ∧
      (Real.cos k + (1 - Real.cos k) ^ 2 / 8 = 1 ↔ Real.cos k = 1) := by
  have l := Real.neg_one_le_cos k
  have u := Real.cos_le_one k
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ Real.cos k + 1) (by linarith : 0 ≤ Real.cos k + 5)]
  · constructor
    · intro h
      have p : (1 - Real.cos k) * (7 + Real.cos k) = 0 := by linarith
      rcases mul_eq_zero.mp p with p | p <;> linarith
    · intro h; rw [h]; norm_num

end E8Action.WalkSpeed
