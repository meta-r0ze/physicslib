import HadronAction.NucleonGross
import HadronAction.HeldNucleon

/-!
# The cone of a nucleon and the rates of its terms

The cone gives the nucleon `43 · 43 = 1849` units in a refresh. `wall_account`: these are the rates of the three quarks at their walls, and the phases of the eleven lines of the interface.

* `room`: the interface has more than nine lines. So the spin exchange of a nucleon, `9/2` lines, does not fill it.
* `match_iff`: let the whole be the walls, a colour exchange of the strength `c`, the spin exchange and a rest `u`. It is the cone exactly if `u − 3c` is the interface less `9/2` lines.
* `colour_only_negative`: **with no rest, `c` is below zero.** Then the singlet is the dearest state of the colours and not the cheapest. So either there is one more term with a rate above zero, or the singlet is not held as the cheapest state.

**Premise.** That the cone is the rate of the whole total. `HadronAction.NucleonGross` has it as a schedule.
-/

noncomputable section
namespace HadronAction.ConeTest
open HadronSubstrate NucleonInventory NucleonInterface HeldNucleon
open E8Action.Execution.MovingRecord

variable {n : Nucleon} (g : Gross n)

/-- In refresh units the three wall energies use only the part account. -/
theorem wall_account :
    rate n g.q 0 + ((43 * ∑ j, g.f j : ℝ) : ℂ) = 1849 := by
  have h := g.partition
  change (∑ i : Fin 3, lightEnergy (g.q (n.content i)).ε (g.q (n.content i)).m *
    (1/43)) + ∑ j, g.f j = 43 at h
  rw [Fin.sum_univ_three] at h
  simp only [rate, energy]
  push_cast
  have t := congrArg Complex.ofReal h
  push_cast at t
  linear_combination (43 : ℂ) * t

/-- Even three aligned pairs leave positive interface work. -/
theorem room :
    9 * (43 * Real.pi) < 43 * ∑ j, g.f j := by
  have b : (∑ i, (slotParts n g.q (1/43) (by norm_num) i).model.demand) ≤
      3 * Real.pi := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => g.partBound i)
  linarith [g.partition, Real.pi_lt_d2]

/-- Equality to the gross refresh is a separate equation on the common
colour strength c and the aggregate of the other rates u. -/
theorem match_iff (c u : ℝ) :
    rate n g.q c + ((9/2 * (43 * Real.pi) + u : ℝ) : ℂ) = 1849 ↔
      u - 3*c = 43 * (∑ j, g.f j) - 9/2 * (43 * Real.pi) := by
  have e : rate n g.q c = rate n g.q 0 - 3 * c := by
    simp [rate]; ring
  rw [e, ← wall_account g]
  rw [show rate n g.q 0 - 3 * (c : ℂ) + ((9/2 * (43 * Real.pi) + u : ℝ) : ℂ) =
    rate n g.q 0 + ((u - 3*c + 9/2 * (43 * Real.pi) : ℝ) : ℂ) by push_cast; ring]
  rw [add_right_inj, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

theorem colour_only_negative (c : ℝ)
    (h : rate n g.q c + ((9/2 * (43 * Real.pi) + 0 : ℝ) : ℂ) = 1849) : c < 0 := by
  linarith [(match_iff g c 0).mp h, room g, Real.pi_pos]

end HadronAction.ConeTest
