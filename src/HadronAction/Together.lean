import HadronAction.Orbit
import E8Action.ColourPrice

/-!
# Do the prices keep three quarks at one place?

In one total there are the price `k` of a pair with spins alike, and the price `s` of a link with colour. Three quarks can be at one place, or some of them one link away. The hop is left out here.

| | All at one place | Best with links |
| --- | --- | --- |
| Nucleon | `3k/2` | `s`: a pair with spin zero at one place, and the third one link away |
| Δ | `3k` | `2s`: three places, or `k + s` |

* `together_iff`: **the nucleon stays at one place exactly if `3k/2 ≤ s`**, and the Δ if `2k ≤ s`.
* `link`: with the speed of matter and a triangle read once in a step, `s = 8/3` for weak fluxes (`E8Action.CoupledStep.not_half`, `LoopReading.one_event`). One cell alone gives `4.74`.
* `not_together`: **with `k = 3π` this fails.** The price of a flip is three lines for a tick, and the link costs less than two, by both numbers. Then the least nucleon is a pair and a third quark one link away, and the gap to the Δ is one link and not `9/2` lines (`gap_changes`). If a triangle is read six times the link costs still less.

**So the two prices do not go together in one total**, if the three are at one place in both. One of these has to go: that they are at one place, that a flip costs three lines in this total, or that the bill of a link is as in `ColourPrice`.

**The first one goes: a flip is not three lines** (`same_step`). The three lines were read off a turned sign, one for each colour return. One pulse sees a rate only up to whole turns, and `k = 3π` and `k = π` give the same step (`E8Action.TickReading.shift_unseen`). The returns are alternatives of one pair and no lines (`E8Action.PairSubRecord.one_share`). What a flip costs in this total is in `HadronAction.ReturnRate`.
-/

noncomputable section
namespace HadronAction.Together
open Real

/-- The least bill for spin one half, over: all together, a pair with spin zero and one away. -/
def nucleon (k s : ℝ) : ℝ := min (3 / 2 * k) s
/-- The least bill for spins alike, over: all together, a pair and one away, three places. -/
def delta (k s : ℝ) : ℝ := min (3 * k) (min (k + s) (2 * s))

/-- **When do they stay at one place?** The Δ asks for more, since a quark that leaves it takes two pairs with spins alike along. -/
theorem together_iff {k s : ℝ} (hk : 0 ≤ k) : (nucleon k s = 3 / 2 * k ↔ 3 / 2 * k ≤ s) ∧ (delta k s = 3 * k ↔ 2 * k ≤ s) := by
  constructor
  · simp [nucleon]
  · simp only [delta, min_eq_left_iff, le_min_iff]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩

/-- **The price of a link with the colour of one quark, for a tick**: `8/3`, if a triangle of D4 has the bill `1/2`, so a silent one the bill `1` in the pulse, and matter goes one step along an axis in a tick. -/
theorem link {e t : ℝ} (ht : t = 1 / (4 * √2)) (speed : e * 1 = 128 * t ^ 2) : e / 2 * (4 / 3) = 8 / 3 := by
  have h : t ^ 2 = 1 / 32 := by
    rw [ht, div_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num
  rw [h] at speed
  linarith

theorem not_together : ¬ (3 / 2 * (3 * π) ≤ 8 / 3) := by linarith [pi_gt_three]

/-- With these two prices the gap from the nucleon to the Δ is one link. -/
theorem gap_changes : delta (3 * π) (8 / 3) - nucleon (3 * π) (8 / 3) = 8 / 3 := by
  have p := pi_gt_three
  rw [nucleon, delta, min_eq_right (by linarith : (8 / 3 : ℝ) ≤ 3 / 2 * (3 * π)), min_eq_right (by linarith : 2 * (8 / 3 : ℝ) ≤ 3 * π + 8 / 3), min_eq_right (by linarith : 2 * (8 / 3 : ℝ) ≤ 3 * (3 * π))]
  ring

/-- **One pulse can not tell three lines from one.** -/
theorem same_step : Complex.exp (-((3 * π : ℝ) : ℂ) * Complex.I) = Complex.exp (-((π : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

end HadronAction.Together
