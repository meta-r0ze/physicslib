import E8Transitions.Fill

/-!
# Is "volume counts events" the wrong premise?

A cell has a clock factor `N`, a length factor `b`, and light that goes the free share `f` of a cell for each tick, so `N = f b`. One more statement is needed. "Volume counts events" says `N b³ = 1`. Two questions: does the growth of the sky depend on it, and is it right for gravity?

**The growth does not depend on it.**
* `fixed_length`: if light and the rest phases of records are the same at each tick, the length of a cell is too, for **any** count. A ruler and a clock that are made by a rule that does not change do not change.
* `top_any_count`: if no record runs faster than in empty space, a cell is stretched by `688` at most, for any count. With the count it is `5.2` (`Fill.stretch_has_top`). Both hold only if each refresh keeps a free service, and a share that is a chance does not ask for this (`FreeShare`).

So to give up the count does not open the way to a stretch. **What closes it is that the rest phases do not rise.**

**What a load does to a cell.** Let the load stretch a cell alike in all directions, with the part `s` in the length: `N = f^(1 − s)`, `b = f^(−s)`.

| What is counted | `s` | Length for each part of clock, `bend s` |
| --- | --- | --- |
| Nothing. A busy site skips a tick, and all slows alike | `0` | `0` |
| Volume, `N b³ = 1` (`volume_iff`) | `1/4` | `1/3` |
| Lines, `N b = 1` (`line_iff`) | `1/2` | `1` |

* `bend_one_iff`: General Relativity asks for `1` at first order, and only `s = 1/2` has it. `not_both`: **so a cell that is stretched alike in all directions cannot count volume and bend light as General Relativity does.**
* `sideways`: the solution of `E8Action.CapacityMetric` is not stretched alike. There light goes the share `f` along the radius, and `√f` across it. With this the count of volume gives the exact solution (`CountedEvents.metric_of_count`, `CapacityMetric.schwarzschild`).
* The count of lines in alike cells is right at first order, and wrong at the next: `N² = f` has no second-order part, which gives `4/3` of the turn of an orbit. This number is by hand and not proved here.

**So the count of volume stands only if a load stretches a cell along the radius**, and the free share of a site has no direction. `LoadedHop` gives the other way out, the count of lines: a rest term needs one free site and a hop needs two. The second order is then set by `ShareLaw`, where shares multiply (`N = e^{−φ}`), so `N² = 1 − 2φ + 2φ²`.
-/

noncomputable section
namespace E8Transitions.CellReadings
open E8Substrate

/-- **A rule that does not change gives a length that does not change.** -/
theorem fixed_length {N b b' v : ℝ} (hv : v ≠ 0) (h : N = v * b) (h' : N = v * b') : b = b' := mul_left_cancel₀ hv (h.symm.trans h')

/-- **The top for any count.** -/
theorem top_any_count {N b f : ℝ} (hb : 0 < b) (light : N = f * b) (slow : N ≤ 1) (least : 1 ≤ f * (E8Values.nu * E8Values.Delta)) : b ≤ E8Values.nu * E8Values.Delta := by
  have p : (0 : ℝ) ≤ E8Values.nu * E8Values.Delta := by positivity
  calc b = b * 1 := (mul_one b).symm
    _ ≤ b * (f * (E8Values.nu * E8Values.Delta)) := mul_le_mul_of_nonneg_left least hb.le
    _ = N * (E8Values.nu * E8Values.Delta) := by rw [light]; ring
    _ ≤ _ := mul_le_of_le_one_left p slow

/-- The clock factor and the length factor, with the part `s` in the length. -/
def clock (s f : ℝ) : ℝ := f ^ (1 - s)
def length (s f : ℝ) : ℝ := f ^ (-s)

theorem light (s : ℝ) {f : ℝ} (hf : 0 < f) : clock s f = f * length s f := by
  unfold clock length; rw [sub_eq_add_neg, Real.rpow_add hf, Real.rpow_one]

theorem power_one_iff (k : ℝ) : (∀ f : ℝ, 0 < f → f ≤ 1 → f ^ k = 1) ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h f _ _ => by rw [h, Real.rpow_zero]⟩
  have a := congrArg Real.log (h (1 / 2) (by norm_num) (by norm_num))
  rw [Real.log_rpow (by norm_num), Real.log_one] at a
  exact (mul_eq_zero.1 a).resolve_right (Real.log_neg (by norm_num) (by norm_num)).ne

/-- **To count volume is one quarter.** -/
theorem volume_iff (s : ℝ) : (∀ f : ℝ, 0 < f → f ≤ 1 → clock s f * length s f ^ 3 = 1) ↔ s = 1 / 4 := by
  have e (f : ℝ) (hf : 0 < f) : clock s f * length s f ^ 3 = f ^ (1 - 4 * s) := by
    unfold clock length
    rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le, ← Real.rpow_add hf]; congr 1; push_cast; ring
  rw [show s = 1 / 4 ↔ 1 - 4 * s = 0 by constructor <;> intro h <;> linarith, ← power_one_iff]
  exact forall₂_congr fun f hf => by rw [e f hf]

/-- **To count lines is one half.** -/
theorem line_iff (s : ℝ) : (∀ f : ℝ, 0 < f → f ≤ 1 → clock s f * length s f = 1) ↔ s = 1 / 2 := by
  have e (f : ℝ) (hf : 0 < f) : clock s f * length s f = f ^ (1 - 2 * s) := by
    unfold clock length
    rw [← Real.rpow_add hf]; congr 1; ring
  rw [show s = 1 / 2 ↔ 1 - 2 * s = 0 by constructor <;> intro h <;> linarith, ← power_one_iff]
  exact forall₂_congr fun f hf => by rw [e f hf]

/-- How much a small load stretches, for each part that the clock slows. -/
def bend (s : ℝ) : ℝ := s / (1 - s)

theorem slopes (s : ℝ) : HasDerivAt (clock s) (1 - s) 1 ∧ HasDerivAt (length s) (-s) 1 := by
  have h (k : ℝ) : HasDerivAt (fun f : ℝ => f ^ k) k 1 := by simpa using Real.hasDerivAt_rpow_const (x := 1) (p := k) (Or.inl one_ne_zero)
  exact ⟨h _, h _⟩

theorem bend_values : bend 0 = 0 ∧ bend (1 / 4) = 1 / 3 ∧ bend (1 / 2) = 1 := by unfold bend; norm_num

/-- **General Relativity asks for one half.** -/
theorem bend_one_iff {s : ℝ} (hs : s ≠ 1) : bend s = 1 ↔ s = 1 / 2 := by
  unfold bend; rw [div_eq_one_iff_eq (sub_ne_zero.2 hs.symm)]; constructor <;> intro h <;> linarith

/-- **An alike stretch cannot do both.** -/
theorem not_both {s : ℝ} (hs : s ≠ 1) : ¬ ((∀ f : ℝ, 0 < f → f ≤ 1 → clock s f * length s f ^ 3 = 1) ∧ bend s = 1) := by
  rw [volume_iff, bend_one_iff hs]; rintro ⟨a, b⟩; norm_num [a] at b

/-- **Light across the radius** in the metric with `g_tt = −f`, where a hop across keeps its length. -/
theorem sideways {f w : ℝ} (hf : 0 ≤ f) (hw : 0 ≤ w) : -f + w ^ 2 = 0 ↔ w = √f := by
  rw [eq_comm (a := w), Real.sqrt_eq_iff_mul_self_eq hf hw]; constructor <;> intro h <;> nlinarith

end E8Transitions.CellReadings
