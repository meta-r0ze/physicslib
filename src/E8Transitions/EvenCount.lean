import E8Transitions.OwnCount

/-!
# Can matter that is spread over the fourth direction act on other matter?

`OwnCount`: with all 24 roots of spacetime matter has a fourth direction to go, the count beside the tick. The constants read it through waves that are even along this direction, and such a wave does not show it (`no_own_clock`). This module asks if two such waves can act on each other.

**No, on a count with no end.** Two records act if they are near each other in all that an address holds. An even wave on `N` counts has the share `1/N` at each count.
* `weak`: so the action between two of them is at most `B/N`, if one count acts on all others with the total strength `B`.
* `gone`: **for more and more counts it goes to zero.** The count of E8 has no end (`TickCount.never_home`).
* `full`: at one address, as with the twelve, the action is the whole of it.

**So the reading of the 24 with even waves has no force between charges.** With waves that are not even matter goes off in the fourth direction (`OwnCount.drifts`). Each of the two excludes the 24, if charges act on each other in three directions. What is used here is only this, and not the reading that a hop changes nothing but the place.

**Premise.** The action of two records falls off with the count between them, so that its sum has a bound `B`.
-/

noncomputable section
namespace E8Transitions.EvenCount
open Finset Filter Topology

/-- The mean action of two waves that are even over `N` counts. `K c d` is the action at the counts `c` and `d`. -/
def action {N : ℕ} (K : Fin N → Fin N → ℂ) : ℂ := ∑ c, ∑ d, (1 / N : ℂ) * (1 / N) * K c d

/-- **It is at most one over the number of counts.** -/
theorem weak {N : ℕ} (hN : 0 < N) {K : Fin N → Fin N → ℂ} {B : ℝ} (reach : ∀ c, ∑ d, ‖K c d‖ ≤ B) : ‖action K‖ ≤ B / N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc ‖action K‖ ≤ ∑ c, ∑ d, 1 / (N : ℝ) * (1 / N) * ‖K c d‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_))
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    _ ≤ ∑ _c : Fin N, 1 / (N : ℝ) * (1 / N) * B := by
        refine sum_le_sum fun c _ => ?_
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (reach c) (by positivity)
    _ = B / N := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **On a count with no end nothing is left.** -/
theorem gone {K : ∀ N : ℕ, Fin N → Fin N → ℂ} {B : ℝ} (reach : ∀ N c, ∑ d, ‖K N c d‖ ≤ B) : Tendsto (fun N => action (K N)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat B)
  filter_upwards [eventually_gt_atTop 0] with N hN using weak hN (reach N)

/-- With one count, as for the twelve, it is all there. -/
theorem full (K : Fin 1 → Fin 1 → ℂ) : action K = K 0 0 := by simp [action]

end E8Transitions.EvenCount
