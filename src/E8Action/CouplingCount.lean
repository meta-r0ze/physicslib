import E8Action.WholeRate
import E8Action.LightPrice

/-!
# The count `1/α` and the rule of links

`E8Substrate.Impedance` has `1/α` as a count of six terms: the transitions for each cycle of the smallest defect. The paper sets this count equal to the measured `1/α`. The rule of links has its own `α`, from the pull between two charges (`WholeRate.strength`). Does the count appear in this rule?

**The number `1/α` is a length on the links.** `turn_hops`: one unit on a link costs the phase `q/2` in each tick. In the time in which this phase makes one full turn, light goes `1/α` hops. This holds for every `q`. So the count says: **the light that turns in step with one unit has the wavelength `Z` hops**, with `Z` the count (`count_hops`).
So the step from the count to the coupling is one sentence, and it is a premise: the cycle of the defect is one turn of the toll of its unit, and a transition is one hop of light.

**Term by term.**

| Term | In the rule of links |
| --- | --- |
| Capacity `43 π` | Yes, as a phase. A wave of light turns by at most `π` in one tick. `top`: at the price `1/3` this limit is reached. `below_top`: at a lower price it is not. So a refresh of `43` ticks holds at most `43 π` (`refresh_top`). The number `43` comes from the clock and not from the links |
| Map `2`, Governor `−2/43` | No. The links have no closed surface of their own |
| Protocol `−1/167`, Toll, Margin | No. Nothing in the rule counts the `172` addresses, the `32` channels or the `31` numbers of a defect |

**One unit for all terms.** The phase reading counts radians. Map counts two full turns of the edge (`E8Substrate.Descartes`) and books `2` for them. In radians two full turns are `4π`. So Map does not go over to the phase reading as it is, and the length reading of Capacity fails on ticks (`E8Transitions.Reach`). The sum needs one unit that fits both terms.

**The rule fixes no `q`.** `any_size`: with a field also each multiple of it follows the rule, and with it each size of the charge. So the value of `α` has to come from the defect that carries the charge, and not from light.

**Two cycles.** The cycle of the count has `43` ticks. One turn of the toll has `√3/α`, near `237` ticks. In one refresh the toll turns by `(2/√3) · 43 π α`, near `1.138`, and the electron turns by one. These are not the same cycle, so the premise above is not the reading of the paper. It is open which of the two is meant.
-/

noncomputable section
open Finset
namespace E8Action.CouplingCount
open TickLight WholeRate

/-- **Light goes `1/α` hops while the toll of one unit makes one turn.** The turn takes `2π/(q/2)` ticks, and light goes `1/√3` of a hop in each. -/
theorem turn_hops {q : ℝ} (hq : 0 < q) : 2 * Real.pi / (q / 2) * (1 / √3) = 1 / strength q := by
  have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
  have := Real.pi_pos
  unfold strength; field_simp; norm_num

/-- With the unit of `WholeRate.hopUnit` this is the count of the six terms. -/
theorem count_hops : 2 * Real.pi / (hopUnit / 2) * (1 / √3) = E8Substrate.geometricIndex := by
  have h : 0 < hopUnit := by linarith [unit_bounds.1]
  rw [turn_hops h, hopUnit, unit_of, E8Substrate.causalCoupling, one_div_one_div]

/-- **The top of the band is half a turn in one tick**, at the price `1/3`. -/
theorem top : 4 * Real.sin (Real.pi / 2) ^ 2 = 1 / 3 * size fun _ => Real.pi := by
  rw [size_corner, Real.sin_pi_div_two]; norm_num

theorem size_le (K : Fin 3 → ℝ) : size K ≤ 12 := by
  have h (j) := Real.sin_sq_le_one (K j / 2)
  rw [size, Fin.sum_univ_three]; linarith [h 0, h 1, h 2]

/-- **Below this price no wave reaches it.** -/
theorem below_top {g : ℝ} (g0 : 0 ≤ g) (hg : g < 1 / 3) (K : Fin 3 → ℝ) {ω : ℝ} (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) : ω ≠ Real.pi := by
  rintro rfl
  rw [Real.sin_pi_div_two] at light
  nlinarith [size_le K]

/-- **One refresh** holds the Capacity term. -/
theorem refresh_top : (E8Substrate.E8Values.Delta : ℝ) * Real.pi = E8Substrate.capacityTerm E8Substrate.baseline := by
  rw [E8Substrate.capacityTerm, mul_comm]

/-- **Each size of the field and of the charge.** -/
theorem any_size {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X) (c : ℂ) {g : ℂ} {A : ℕ → Fin 3 → X → ℂ} (h : Moves d g A) (E : Fin 3 → X → ℂ) (q : ℂ) (j : Fin 3) (x : X) :
    Moves d g (fun n i y => c * A n i y) ∧ (fun i y => c * hop E q j x i y) = hop (fun i y => c * E i y) (c * q) j x := by
  constructor
  · intro n i y
    have s : cost d (fun i y => c * A (n + 1) i y) i y = c * cost d (A (n + 1)) i y := by
      simp only [cost, square, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    dsimp only
    rw [s]; linear_combination c * h n i y
  · funext i y
    simp only [hop, mul_sub, mul_ite, mul_zero]

end E8Action.CouplingCount
