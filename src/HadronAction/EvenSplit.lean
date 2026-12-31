import HadronAction.PriceOut

/-!
# What is the join, seen from the balance of the whole?

The join `J` is `W/E`, the part of the bill of a quark that is hold (`E8Transitions.JoinSlope`).

**It is an angle, and a clock.** The motion `V` and the hold `W` are the two sides of a right angle, and the bill `E` is the long side.
* `angle`: `(W/E)² + (V/E)² = 1`. So `J` is how much of the bill goes along time, and the rest goes through space. It is also how fast the own clock of a quark goes, beside the clock of the whole.

**What the balance says.** At rest the hops of a whole cost as much as its lines, if a line costs its length (`PriceOut.balance`). So half of the bill is motion.
* `even`: **if all that a line costs is hold for the quarks, and all quarks have one `V` and one `W`, then `J = 1/√2 = 0.707`.** No strength and no length is in this.

**By number**, for a quark with no hold of its own and a line that is hold:

| | `J` |
| --- | --- |
| One `V` and one `W` (`even`) | `0.707` |
| One quark, the line goes to a fixed middle | `0.731` |
| Three quarks that make the line themselves, each in the mean of the others | `0.83` |
| The line reads only where the quarks are (`HadronAction.WideJoin`) | `0.19` |

**So what a line is read by decides, and not its strength.** If it is hold, `J` is `0.7` to `0.8` with nothing put in. If it is a price for a place, `J` is far too small.

**A line is no hold by itself** (`E8Action.LineWeight.no_join`): it does not tell the walls apart. So the first premise of `even` is not met by a bare line. All hold comes from filled waves that are turned.
**And it is no price for a place alone.** Across, it weighs what it costs (`E8Action.LineWeight.weight`), so the two ends feel each other's motion. By hand, with this put in to first order (`nucleon_wide.py` with `line`, `C = 1/6`), `J` goes from `0.25` to `0.41`, and the gap to the Δ times the size from `0` to `1.7`. `0.715` and `1.4` are asked for. No strength is in this. A quark is fast, so first order is not enough. **And the filled waves have too little hold there.** With the hold that the pion asks for `J` is `0.51` to `0.59`, and the gap to the Δ is `60` to `70` MeV for `294` (`HadronAction.FilledWaves`). So the good number for the gap was luck.
-/

noncomputable section
namespace HadronAction.EvenSplit

/-- **Hold and motion are the two sides of a right angle.** -/
theorem angle {V W E : ℝ} (pos : 0 < E) (rate : E ^ 2 = V ^ 2 + W ^ 2) : (W / E) ^ 2 + (V / E) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, add_comm, ← rate, div_self (by positivity)]

/-- **An even split of the bill.** `V²/E` is the part of motion and `W²/E` that of hold. `K` and `P` are the hops and the line of the whole at its least bill, shared by `n` quarks alike. -/
theorem even {K P V W E n : ℝ} (least : ∀ l : ℝ, 0 < l → K + P ≤ K / l + l * P) (hn : 0 < n) (pos : 0 < E) (hold : 0 < W) (rate : E ^ 2 = V ^ 2 + W ^ 2)
    (hops : K = n * (V ^ 2 / E)) (line : P = n * (W ^ 2 / E)) : W / E = 1 / √2 := by
  have b := PriceOut.balance least
  rw [hops, line] at b
  have vw : V ^ 2 = W ^ 2 := by
    have := mul_left_cancel₀ hn.ne' b
    field_simp at this; exact this
  have e : E = √2 * W := by
    rw [← Real.sqrt_sq pos.le, rate, vw, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hold.le]
  rw [e]; field_simp

end HadronAction.EvenSplit
