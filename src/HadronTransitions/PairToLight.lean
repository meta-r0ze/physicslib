import HadronTransitions.NeutralPionWidth
import E8Transitions.OneWay
import E8Transitions.WallTurn

/-!
# A held pair that ends as two waves of light

The pair is a turn of the hold (`E8Transitions.WallTurn`). Two waves of light with `E` along `B` move filled waves from one wall to the other (`E8Transitions.OneWay.flow`), and that is a turn of the relation of the walls. So the two are one act, and its strength is a count.

* `strength`: the count for each wall is `q²/(4 π²)`, and with `q² = 4 π α` this is `α/π`. The contents of the pair give the factor one (`NeutralPionWidth.anomalyCoefficient_eq_one`).
* `two_waves`: the rate of the pair, step by step: one record of the pair (`OneWay.one_record`), one half for two waves that are alike, the room of two waves `1/(8 π)`, and the square of the strength over `F` for the two ways of the light, each `m²/2`.
* `width_is`: **this is the width of `NeutralPionWidth`, number for number.** So no loop is a supplied factor there.

**Premises.** The pair is a turn of the hold. The price of its slope is `F²/2` for a real wave (`f² = 2 F²`). The room of two waves of light is that of smooth space.
-/

noncomputable section
namespace HadronTransitions.PairToLight
open Real

/-- **The strength is the count of the flow.** -/
theorem strength {q a : ℝ} (unit : q ^ 2 = 4 * π * a) : q ^ 2 / (4 * π ^ 2) = a / π := by
  have := pi_pos
  rw [unit]; field_simp

/-- The rate, from the count `s` over `F`. -/
def rate (s F m : ℝ) : ℝ := (2 : ℝ)⁻¹ * (1 / (2 * m)) * (1 / (8 * π)) * (2 * (s / F * (m ^ 2 / 2)) ^ 2)

theorem two_waves {a F f m : ℝ} (hm : 0 < m) (hF : 0 < F) (price : f ^ 2 = 2 * F ^ 2) : rate (a / π) F m = a ^ 2 * m ^ 3 / (32 * π ^ 3 * f ^ 2) := by
  have := pi_pos
  rw [price]; unfold rate; field_simp; norm_num; ring

/-- **The width of the neutral pion.** -/
theorem width_is {q F : ℝ} (unit : q ^ 2 = 4 * π * E8Constants.Values.alpha) (hF : 0 < F) (price : PionWidth.pionDecayConstantE8 ^ 2 = 2 * F ^ 2)
    (hm : 0 < HadronConstants.CompositeMasses.pion0) : rate (q ^ 2 / (4 * π ^ 2)) F HadronConstants.CompositeMasses.pion0 = NeutralPionWidth.neutralPionWidthE8 := by
  rw [strength unit, two_waves hm hF price]
  rfl

end HadronTransitions.PairToLight
