import E8Substrate.OccupancyCost

/-!
# Can all rest phases rise together?

If they did, while light and the lattice stay, an observer would see flat space that stretches (`CellReadings`). To stretch by a large factor they must have been much smaller before.

**Events are whole.** `E8Substrate.OccupancyCost` prices a footprint by its number of events for each refresh, and the least record has one. One event is one radian for each refresh of `43` ticks.
* `scale_whole`: let a common factor `x` take the account of the least record to another account of whole events. Then `x` is a whole number.
* `never_smaller`: so if there was a record at all, `x` is at least `1`. **The rest phase of the least record was never smaller than it is.** It has no way to rise from a small value.
* `no_drift`: and it cannot change slowly. A continuous factor that is `1` at one time is `1` at all times.

**Can the radians of an event change?** Not while the count of the vacuum stays. `event_fixed`: a line turns by at most `π` in each of `43` ticks. If an event had `r` radians, this would be `43 π / r` events. It is the Capacity term `43 π` of the count exactly if `r = 1`. **So the size of an event is fixed by the same number that fixes the impedance of the vacuum**, and it can change only if that number does.

**So the common scale is not a way to grow.**

**Premises:** the least record has one event for each refresh, its account is made of whole events only, and the count of the vacuum, with its Capacity term, is the same at all times. Then one event is one radian at all times (`event_fixed`). For heavier records the account also has other parts (`OccupancyCost.Footprint`), so this is about the common factor, which the least record fixes.
-/

noncomputable section
namespace E8Transitions.RestScale
open E8Substrate.OccupancyCost

/-- **The common factor is whole.** -/
theorem scale_whole {x : ℝ} {n : ℕ} (h : x * cost { events := 1 } = cost { events := n }) : x = n := by
  simpa [cost] using h

/-- **It was never smaller.** -/
theorem never_smaller {x : ℝ} {n : ℕ} (there : 0 < x) (h : x * cost { events := 1 } = cost { events := n }) : 1 ≤ x := by
  have e := scale_whole h
  rw [e] at there ⊢
  exact_mod_cast there

/-- **It does not drift.** -/
theorem no_drift {x : ℝ → ℝ} (smooth : Continuous x) (whole : ∀ t, ∃ n : ℕ, x t * cost { events := 1 } = cost { events := n }) {t₀ : ℝ} (now : x t₀ = 1) (t : ℝ) : x t = 1 := by
  choose n hn using whole
  have e (t : ℝ) : x t = n t := scale_whole (hn t)
  have c : Continuous n := by
    refine Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    exact smooth.congr e
  have k : n t = n t₀ := PreconnectedSpace.constant inferInstance c
  rw [e, k, ← e, now]

/-- **An event is one radian**, exactly if the most phase of a line in a refresh is the Capacity term. -/
theorem event_fixed {r : ℝ} (hr : r ≠ 0) : (E8Substrate.E8Values.Delta : ℝ) * Real.pi / r = E8Substrate.capacityTerm E8Substrate.baseline ↔ r = 1 := by
  have e : E8Substrate.capacityTerm E8Substrate.baseline = (E8Substrate.E8Values.Delta : ℝ) * Real.pi := by rw [E8Substrate.capacityTerm, mul_comm]
  have p : (E8Substrate.E8Values.Delta : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num [E8Substrate.E8Values.Delta_eq]) Real.pi_ne_zero
  rw [e, div_eq_iff hr]
  constructor
  · intro h; exact (mul_left_cancel₀ p (by rw [← h, mul_one] : _ * 1 = _ * r)).symm
  · rintro rfl; rw [mul_one]

end E8Transitions.RestScale
