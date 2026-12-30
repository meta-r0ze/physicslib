import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A kept bill gives the sign of time

A wave with no source obeys `s A'' = k² A`, with `s = 1` or `s = −1` for the part along time (`TimeSign.ampere_wave_iff`). Here the sign follows from the bill of a link.

* `sign_iff`: **a bill with a positive price on the rate and a positive price on the amplitude is kept exactly if `s < 0`.** With `s > 0` the only such law that is kept has one price above zero and one below, so it has no least state.
* `link_wave`: take the bill of the links, `q p²/2` for the numbers and `K x²/2` for a small flux (`LinkWorld`). Then the wave turns with `A'' = −q K A`. So `s < 0`, and with speed one it is `s = −1`, which is real time.

**This uses less than `TimeSign.sign_of_persistence`.** That theorem asks that each wave persists, and reads the field equation as the rule that moves the field. Here both come from one pulse with a positive bill (`OnePulse.pulse_keeps`). **Premise:** that the links act as this pulse (SCOPE, "The tick of E8 is one pulse of one total"). For waves so weak that the price of the flux is a square.
-/

namespace E8Action.BillSign

/-- **A positive bill is kept exactly with the sign of real time.** `V` is the rate, and `k²/s · A` the change of the rate. -/
theorem sign_iff {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) :
    (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ A V : ℝ, a * V * (k ^ 2 / s * A) + c * A * V = 0) ↔ s < 0 := by
  have k2 : 0 < k ^ 2 := by positivity
  constructor
  · rintro ⟨a, c, ha, hc, h⟩
    have e := h 1 1
    by_contra n
    have p : 0 < s := lt_of_le_of_ne (not_lt.1 n) hs.symm
    have : 0 < a * 1 * (k ^ 2 / s * 1) := by positivity
    linarith
  · intro n
    refine ⟨1, -(k ^ 2 / s), one_pos, neg_pos.2 (div_neg_of_pos_of_neg k2 n), fun A V => by ring⟩

/-- **The bill of the links gives real time.** The amplitude `x` moves with the number `p`, and the number with the flux. -/
theorem link_wave {q K : ℝ} {x p : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (q * p t) t) (hp : ∀ t, HasDerivAt p (-(K * x t)) t) :
    (∀ t, HasDerivAt (deriv x) (-(q * K) * x t) t) ∧ ∀ t, HasDerivAt (fun t => q * p t ^ 2 / 2 + K * x t ^ 2 / 2) 0 t := by
  have d : deriv x = fun t => q * p t := funext fun t => (hx t).deriv
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [d]
    exact ((hp t).const_mul q).congr_deriv (by ring)
  · have a := (((hp t).pow 2).const_mul q).div_const 2
    have b := (((hx t).pow 2).const_mul K).div_const 2
    exact HasDerivAt.congr_deriv (HasDerivAt.add a b) (by push_cast; ring)

end E8Action.BillSign
