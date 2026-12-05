import Mathlib.Tactic

/-!
# Dropping or carrying a branch that does not close in time

A record runs one transition per tick. A branch that does not return the
configuration within its phase is not a valid transition (PM-1 Toll). Two
ways to account for it:

* drop it: a Toll loss, one expected count when it occurs;
* carry it: keep it until it closes, one count per tick it is in flight.

Dropping is admissible only if the record still has a branch that closes
(otherwise dropping every branch ends the record). Economy takes the cheapest
admissible choice. For a carried lifetime of at least one tick this gives:
drop when a closing branch exists, carry otherwise (`least_cost`). Over a
refresh of `T` ticks with one long branch per tick, the least admissible total
is at most `T` when a closing branch always exists and at least `L * T` when
none ever does (`refresh_bounds`).

A state with no long branch costs nothing, so Economy keeps it over any state with
one (`rest_strictly_cheapest`).

This is generic accounting. Which branches close, their lifetime and what each
count weighs are inputs.
-/
namespace PersistenceMechanics.BranchPricing

/-- Cost of `n` long branches at one tick: dropped (one count each) or carried
for `L` ticks (one count per tick). -/
def tickCost (n L : ℕ) (drop : Bool) : ℕ := if drop then n else n * L

/-- Dropping is admissible only when a closing branch remains. -/
def Admissible (closing drop : Bool) : Prop := drop = true → closing = true

/-- The least admissible cost at one tick. -/
def leastCost (closing : Bool) (n L : ℕ) : ℕ := if closing then n else n * L

/-- **Economy: drop when a closing branch exists, carry otherwise.** -/
theorem least_cost (closing : Bool) (n L : ℕ) (hL : 1 ≤ L) :
    (∀ drop, Admissible closing drop → leastCost closing n L ≤ tickCost n L drop) ∧
    ∃ drop, Admissible closing drop ∧ tickCost n L drop = leastCost closing n L := by
  refine ⟨fun drop h => ?_, ?_⟩
  · cases closing <;> cases drop
    · show n * L ≤ n * L; exact le_rfl
    · exact absurd (h rfl) (by decide)
    · show n ≤ n * L; exact Nat.le_mul_of_pos_right n hL
    · show n ≤ n; exact le_rfl
  · cases closing
    · exact ⟨false, by simp [Admissible], by simp [tickCost, leastCost]⟩
    · exact ⟨true, by simp [Admissible], by simp [tickCost, leastCost]⟩

/-- Over `T` ticks with one long branch per tick: at most `T` if a closing branch
always exists, `L * T` if none ever does. -/
theorem refresh_bounds (T L : ℕ) :
    (∑ _t ∈ Finset.range T, leastCost true 1 L) = T ∧
    (∑ _t ∈ Finset.range T, leastCost false 1 L) = L * T := by
  constructor
  · simp [leastCost]
  · simp [leastCost, Nat.mul_comm]

/-- A state with no long branch costs nothing per tick. -/
theorem rest_cost_zero (closing : Bool) (L : ℕ) : leastCost closing 0 L = 0 := by
  cases closing <;> simp [leastCost]

/-- A state with a long branch costs at least one count per tick. -/
theorem long_cost_pos (closing : Bool) {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    1 ≤ leastCost closing n L := by
  cases closing
  · show 1 ≤ n * L; nlinarith
  · exact hn

/-- **Economy keeps a rest state.** Over a refresh of `T > 0` ticks, staying in a state with
no long branch is strictly cheaper than staying in any state with one. -/
theorem rest_strictly_cheapest (c c' : Bool) {n L T : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hT : 0 < T) :
    (∑ _t ∈ Finset.range T, leastCost c 0 L) < ∑ _t ∈ Finset.range T, leastCost c' n L := by
  simp only [rest_cost_zero, Finset.sum_const_zero, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  have := long_cost_pos c' hn hL
  nlinarith

end PersistenceMechanics.BranchPricing
