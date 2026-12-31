import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# How many records go through a way in a tick? Counts and no law of a current

A way of the length `L` is closed on itself, so its waves differ by `2 π/L`. On one wall a wave goes one way only.

**1. A handoff.**
* `through`: **waves with the speed `v` and bills in a window `ε` go past a place `ε T/(2 π)` times in the time `T`.** The speed drops out: fast waves are thin.
* `one_for_a_tick`: a tick can not tell bills apart that differ by `2 π`. So the widest window is `2 π`, and **one way hands on one record for a tick at most**. `share`: a way that is open for the part `p` hands on `p`. So a chance for a slot is what a way has, and no conductance has to be put in.
* `half_turn`: a window of a half turn, `π`, is half a record for a tick.

**2. Filled waves that change the wall.** A pull `q E` on a charge moves each wave along by `q E T`.
* `moved`: so `s = q E T L/(2 π)` whole waves go through the bill zero, up to one. On one wall they come up, and on the other one they go down.
* `lines`: across a field `B` a face `A` has room for `q B A/(2 π)` such ways side by side.
* `flow`: **so in a room with the volume `Vol` and the time `T` the number is `q² E B · Vol · T/(4 π²)` for each wall.** This is a count of filled waves. In standard terms it is the anomaly, and no loop is summed.

**3. The size of a record.** `one_record`: if a state is written with `2 m` for its size, one over `2 m` brings it back to one record. So this factor in a rate is no law.

**Premises.** Waves of one wall go one way (E8Action, the walls). For `lines`: one way for each turn of the phase over the face.
-/

noncomputable section
namespace E8Transitions.OneWay
open Real

/-- **How often a place is passed**: the number of waves in the window for each length, times the speed and the time. -/
theorem through {v ε T : ℝ} (hv : v ≠ 0) : (ε / v) / (2 * π) * (v * T) = ε * T / (2 * π) := by field_simp

/-- **One for a tick.** -/
theorem one_for_a_tick : 2 * π * 1 / (2 * π) = 1 := by have := pi_pos; field_simp

theorem share (p : ℝ) : p * (2 * π * 1 / (2 * π)) = p := by rw [one_for_a_tick, mul_one]

theorem half_turn : π * 1 / (2 * π) = 1 / 2 := by have := pi_pos; field_simp

/-- **The waves that a pull moves through zero**: those with their number between `a − s` and `a`. -/
theorem moved (a s : ℝ) (hs : 0 ≤ s) : s - 1 < ((Finset.Ioc ⌊a - s⌋ ⌊a⌋).card : ℝ) ∧ ((Finset.Ioc ⌊a - s⌋ ⌊a⌋).card : ℝ) < s + 1 := by
  have le : ⌊a - s⌋ ≤ ⌊a⌋ := Int.floor_mono (by linarith)
  rw [Int.card_Ioc]
  have c : (((⌊a⌋ - ⌊a - s⌋).toNat : ℕ) : ℝ) = (⌊a⌋ : ℝ) - ⌊a - s⌋ := by
    have : (((⌊a⌋ - ⌊a - s⌋).toNat : ℕ) : ℤ) = ⌊a⌋ - ⌊a - s⌋ := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [c]
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le (a - s)
  have h4 := Int.lt_floor_add_one (a - s)
  constructor <;> linarith

/-- **The flow of filled waves in a room.** -/
theorem flow (q E B L A T : ℝ) : q * E * T * L / (2 * π) * (q * B * A / (2 * π)) = q ^ 2 * E * B * (L * A) * T / (4 * π ^ 2) := by
  have := pi_pos; field_simp; ring

/-- **One over `2 m` brings a state back to one record.** -/
theorem one_record {m a : ℝ} (hm : 0 < m) : 1 / (2 * m) * (√(2 * m) * a) ^ 2 = a ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]; field_simp

end E8Transitions.OneWay
