import ParticleSubstrate.RecordMotion

/-!
# An update of a record and a hop of space are two things

`E8Substrate.ClockScale` counts `43` updates in the time of the electron. One of them turns its phase by `1/43`. Space has its own step, the hop. This module names how many hops of light fit into one update, `ρ`, and says what follows for the walk.

* `gap_is`: let an update turn a record by `1/43` and take light `ρ` hops. Then the gap of the record over the speed of light, both for one unit of the argument, is `1/(43 ρ)`. So the gap in hops and `ρ` are one number.
* The repo has two choices of it, and both are special cases. `unit_coin`: with the coin `1` it is `ρ = 1/43`, less than one hop (`RecordMotion.record_tick`). `one_hop`: with one hop for an update the gap is `1/43` (`RecordMotion.one_tick`).
* `loss`: a record with the gap `g` on the walk misses the common speed by at most `2 b g √(g (1 + g))` in the square, with `b` the curvature. `fine`: so for each error there is a `ρ` past which all is within it. **The negative square of the speed at the coin `1` (`RecordMotion.electron_speed`) belongs to `ρ = 1/43`, and is gone for large `ρ`.**

**`ρ` is not derived.** PM sets no bound on how far an update reaches (`PersistenceMechanics.Execution.UpdateReach.any_reach`), and nothing here says that the machine has the hops that a large `ρ` needs. At a loaded place a cell is longer by `b` (`E8Transitions.LoadedSite`), so `ρ` is smaller by this factor, and it is a number of a place. What is measured is held against it in the OVERVIEW of E8Transitions.

**What does not depend on `ρ`.** `Δ = 43`, `Z`, `α`, and each value that reads only the phase for an update. The coin `1` of `ElectronCoin` is the gap in units of the electron. It is not the gap in units of a hop, and the walk at that coin is a walk with `ρ = 1/43`.
-/

noncomputable section
namespace ParticleSubstrate.HopsPerUpdate
open E8Action FixedWalk WilsonRoots DetuningGap

/-- **The gap in hops and the hops in an update are one number.** `τ` is the argument of an update, `g` the gap and `v` the speed of light for one unit of it. -/
theorem gap_is {τ g v ρ : ℝ} (hv : v ≠ 0) (hρ : ρ ≠ 0) (turn : τ * g = 1 / 43) (light : τ * v = ρ) : g / v = 1 / (43 * ρ) := by
  have hτ : τ ≠ 0 := by rintro rfl; norm_num at turn
  rw [← light, div_eq_div_iff hv (by rw [light]; positivity)]
  linear_combination 43 * v * turn

/-- **With the coin `1` light goes `1/43` of a hop in an update.** -/
theorem unit_coin : lightGap (W fixedRates - 1) / velocity fixedRates = 1 / (43 * (1 / 43)) :=
  gap_is (by rw [fixed_constraints.2.1]; norm_num) (by norm_num) RecordMotion.record_tick.1 RecordMotion.record_tick.2

/-- With one hop for an update the gap is `1/43`. -/
theorem one_hop {τ g v : ℝ} (hv : v ≠ 0) (turn : τ * g = 1 / 43) (light : τ * v = 1) : g / v = 1 / 43 := by
  simpa using gap_is hv one_ne_zero turn light

/-- **How much a record misses the common speed.** `d` is the detuning, and its gap is `lightGap d`. -/
theorem loss {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) : b * lightGap d * d / √(d ^ 2 + 1 / 4) ≤ 2 * b * lightGap d * √(lightGap d * (1 + lightGap d)) := by
  have r : lightGap d * (1 + lightGap d) = d ^ 2 := by have := gap_relation d; linarith
  have s : (1 / 2 : ℝ) ≤ √(d ^ 2 + 1 / 4) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg d])
  have g0 : 0 ≤ lightGap d := by unfold lightGap; linarith
  rw [r, Real.sqrt_sq hd, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hb g0) hd]

/-- **For fine hops it is as small as one wants.** -/
theorem fine {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) : ∃ ρ₀ > 0, ∀ ρ, ρ₀ ≤ ρ → ∀ d, 0 ≤ d → lightGap d = 1 / (43 * ρ) → b * lightGap d * d / √(d ^ 2 + 1 / 4) ≤ ε := by
  refine ⟨max 1 (4 * b / ε), by positivity, fun ρ h d hd g => (loss hb.le hd).trans ?_⟩
  have r1 : 1 ≤ ρ := (le_max_left _ _).trans h
  have r2 : 4 * b / ε ≤ ρ := (le_max_right _ _).trans h
  have r2' : 4 * b ≤ ρ * ε := (div_le_iff₀ hε).1 r2
  have g0 : 0 < lightGap d := by rw [g]; positivity
  have gr : lightGap d * ρ ≤ 1 := by rw [g, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity)]; norm_num
  have g1 : lightGap d ≤ 1 := by nlinarith
  have s : √(lightGap d * (1 + lightGap d)) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  calc 2 * b * lightGap d * √(lightGap d * (1 + lightGap d)) ≤ 2 * b * lightGap d * 2 := mul_le_mul_of_nonneg_left s (by positivity)
    _ = 4 * b * lightGap d := by ring
    _ ≤ ρ * ε * lightGap d := mul_le_mul_of_nonneg_right r2' g0.le
    _ = lightGap d * ρ * ε := by ring
    _ ≤ ε := by nlinarith

end ParticleSubstrate.HopsPerUpdate
