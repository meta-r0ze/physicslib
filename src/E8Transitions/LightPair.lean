import E8Transitions.OwnTurn
import PersistenceMechanics.CapacityPartitioning

/-!
# Light on E8: the pair of a carrier and an empty line

`E8Action.CarrierPair` is the one definition of light in this repo: a carrier and an empty line, both with the step of `E8Action.ForwardStep`. This module says what the pair is as a step of E8. The carrier takes a tick `r` of spacetime and the empty line is that of a tick `r'`. So the pair is the difference `r − r'`.

| Pillar of the pair | What is shown | Where |
| --- | --- | --- |
| Capacity | There are 12 such differences, the links of space | `pair_is_link` |
| Map | Two ticks at a right angle give one link of space, and each link comes from two pairs of ticks | `pair_is_link` |
| Toll | It costs one minimum. It counts no tick | `pair_is_link` |
| Protocol | An account that stays finite makes the two readings of a link opposite | `signed` |
| Governor | **Open.** After a link there is more than one next step | `pair_not_forced` |
| Margin | **Open** | — |

For opposite ticks the pair is no root and costs two minima. For equal ticks it is nothing.

**Premise of `signed`:** that a link has an account which adds up what its two ends read, and that it stays finite.
-/

namespace E8Transitions.LightPair
open Matrix E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment RestTicks Space PersistenceMechanics

/-- **The pair is a link of space.** -/
theorem pair_is_link : (∀ r ∈ spacetimeTicks, ∀ s ∈ spacetimeTicks, place r ⬝ᵥ place s = 0 → r - s ∈ sliceRoots ∧ pairing (r - s) (r - s) = 2 ∧ pairing (r - s) TickCount.count = 0) ∧
    (∀ m ∈ sliceRoots, ((spacetimeTicks.flatMap fun r => spacetimeTicks.map fun s => r - s).filter fun d => d = m).length = 2) ∧
    ∀ r ∈ spacetimeTicks, ∀ s ∈ spacetimeTicks, place r = -place s → pairing (r - s) (r - s) = 4 := by decide +kernel

/-- **Its next step is not forced.** After a link there are pairs of ticks that lead to nothing, and others that lead to another link. -/
theorem pair_not_forced : ∀ m ∈ sliceRoots, (∃ r ∈ spacetimeTicks, ∃ s ∈ spacetimeTicks, m + (r - s) = 0) ∧
    ∃ r ∈ spacetimeTicks, ∃ s ∈ spacetimeTicks, r - s ≠ 0 ∧ m + (r - s) ∈ sliceRoots := by decide +kernel

/-- **Opposite readings.** `R` is what an end reads, `q` the account of the link: each use adds what both ends read. If the account stays finite, the two readings are opposite. -/
theorem signed (R : V → ℝ) (m : V) (q : ℕ → ℝ) (use : ∀ n, q (n + 1) = q n + (R m + R (-m))) {B : ℝ} (finite : ∀ n, |q n| ≤ B) : R (-m) = -R m := by
  have := CapacityPartitioning.bounded_backlog_zero_drift (q 0) _ B fun n => by
    rw [← CapacityPartitioning.constant_drift_formula q _ use n]; exact finite n
  linarith

end E8Transitions.LightPair
