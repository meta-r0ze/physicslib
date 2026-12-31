import Mathlib.Tactic
import E8Substrate.E8Values

/-!
# Which rounds of steps are steps again?

The places of spacetime are the points of D4: four whole numbers with an even sum. Put `m` steps together to one. Is what comes out D4 again, so that a system above has the same kind of links?

* `block`: **for an odd `m` yes, and for an even one no.** With an even `m` each point of four whole numbers comes out, and the hops of D4 are gone.
* `clock_block`: it is enough to put the steps of the clock together and to leave space as it is. The same holds.
* `refresh`: **the refresh is odd, so a whole refresh is a step of a D4 again**, with or without space.
* `least`: the least block that is one is of three.

So it is allowed that a system has its own clock and its own links, a level above. `E8Action.CoupledStep.grouped` says what this does to a bill: for a weak flux nothing, if time and space are put together alike.

**Limits.** This is on places alone. It does not say that a system above takes such steps, nor what its links cost.
-/

namespace E8Action.OddBlock

/-- A point of D4. -/
def Place (x : Fin 4 → ℤ) : Prop := Even (∑ i, x i)

/-- **Blocks of `m` steps in each direction make D4 again exactly if `m` is odd.** -/
theorem block (m : ℤ) : (∀ x : Fin 4 → ℤ, Place (fun i => m * x i) ↔ Place x) ↔ Odd m := by
  unfold Place
  simp only [← Finset.mul_sum, Int.even_mul]
  constructor
  · intro h
    by_contra c
    have := (h ![1, 0, 0, 0]).1 (Or.inl (Int.not_odd_iff_even.1 c))
    simp [Fin.sum_univ_four] at this
  · intro h x
    simp [Int.not_even_iff_odd.2 h]

/-- **It is enough to put the steps of the clock together.** -/
theorem clock_block (m : ℤ) : (∀ x y z t : ℤ, Even (x + y + z + m * t) ↔ Even (x + y + z + t)) ↔ Odd m := by
  constructor
  · intro h
    by_contra c
    have e := Int.not_odd_iff_even.1 c
    have := (h 0 0 0 1).1 (by simpa using e)
    simp at this
  · intro h x y z t
    simp [Int.even_add, Int.even_mul, Int.not_even_iff_odd.2 h]

/-- **A refresh is a step of D4 again.** -/
theorem refresh : Odd (E8Substrate.E8Values.Delta : ℤ) := by
  rw [E8Substrate.E8Values.Delta_eq]; decide

/-- The least block of more than one step is of three. -/
theorem least {m : ℤ} (more : 1 < m) (odd : Odd m) : 3 ≤ m := by
  obtain ⟨k, rfl⟩ := odd; omega

end E8Action.OddBlock
