import E8Transitions.ChannelReaders
import E8Action.Link.ColourFall

/-!
# Light is two turns, and one of them swaps

`ChannelReaders` gives light `1/134.04` at a link, and colour `g² = 1/4`. Held against one length of a link the two did not go together. The mistake was to take light as one strength all the way in. Here it is taken apart.

**1. Light is two turns** (`two_turns`). The charge of a state is what the left wall reads of its sign, and the rest. Over the 32 states the two do not mix, and the squares add up: `32/3 = 4 + 20/3`. So the readers of light are those of the left turn and those of the rest (`light_is`). The left turn has the strength of colour, `1/(16 π)` (`one_strength`).

**2. Which turns lose readers with length?** Those that swap states. `pairs`: for `N` states that a turn swaps, the squares of all differences are `N` times the squares of the angles. So `N` states take `N/6` of a set away in the bill at flat, and a step of `m` links loses `(1 − 1/m²) N/6` (`loss`). For colour `N = 3`, for the left turn `N = 2`, and for a turn that swaps nothing it is zero.

**3. What matter does to them** (`matter_alike`). If the filled waves are whole places of 32 states, they add to each turn by its own count of squares. So they keep the ratio `3/8`, and only the swaps change it.

**4. So light can get stronger on the way out** (`stronger`). It does so exactly if the swaps take more than matter adds. `TwoStrengths.far_less` is for a turn that swaps nothing. **For light on links that are shorter than the reach of the weak turn it does not hold, and `ChannelReaders.at_most_two` has no force there.**

**By hand, a test with nothing fitted.** Take the length of a link from the row of gravity (`E8Constants.Depth.gravity`, `3 · 10¹⁷` GeV), three generations of 32 states, and the usual size of what swaps and matter do for each factor of length, to first order. At the mass of the Z:

| `1/strength` | From 32 readers | With 16 readers | With 64 | Measured |
| --- | --- | --- | --- | --- |
| Colour | `10.5` | none left | `61` | `8.5` |
| The left turn | `31.3` | `6.2` | `82` | `29.6` |
| The rest, times `3/5` | `73` | `48` | `123` | `59.0` |

**So the count of 32 fits two of the three to two parts in fifty, and half or two times the count does not.** The third fails. This is the known failure of one strength for all with these states alone.

**Where to look.** The right wall has the same two signs on each axis (`E8Constants.CarrierActions.same_axis_iff`), and in the rest they are read and not swapped. If they are swapped on short links too, the rest loses readers there. By hand it then fits if this goes on for half of the way. This is fitted, and it is no evidence. What ends the swap on the right wall is not known here.

**Premises.** Those of `ChannelReaders` and of `Grouped`. That a link has the length of gravity is not derived.
-/

noncomputable section
namespace E8Transitions.ThreeStrengths
open Real Finset E8Constants CarrierChannels ChannelReaders PacketGaugeActions

/-! ## 1. Two turns -/

/-- What the left wall reads of the sign. -/
def left (c : Channels) : ℚ := if wall c then CarrierRepresentation.t3Sign (positiveSign c) else 0

/-- The rest of the charge. -/
def rest (c : Channels) : ℚ := electric c - left c

/-- **The two do not mix, and the squares add up.** -/
theorem two_turns : ∑ s : State, left s.1 * rest s.1 = 0 ∧ ∑ s : State, left s.1 ^ 2 = 4 ∧ ∑ s : State, rest s.1 ^ 2 = 20 / 3 := by
  have h : ∑ c : Channels, left c * rest c = 0 ∧ ∑ c : Channels, left c ^ 2 = 2 ∧ ∑ c : Channels, rest c ^ 2 = 10 / 3 := by decide +kernel
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, h.1, h.2.1, h.2.2]
  norm_num

/-- One over the strength of a turn with the squares `s`. -/
def inverse (s : ℝ) : ℝ := 4 * π * s

/-- **The readers of light are those of the two turns.** -/
theorem light_is : inverse (32 / 3) = inverse 4 + inverse (20 / 3) := by unfold inverse; ring

/-- **Colour has the strength of the left turn at a link.** -/
theorem one_strength {g : ℝ} (eight : g ^ 2 = 2 / 8) : 1 / (g ^ 2 / (4 * π)) = inverse 4 := by
  rw [eight]; unfold inverse; field_simp; norm_num

/-! ## 2. Swaps -/

/-- **All pairs of the states that a turn swaps.** Each pair is there two times. -/
theorem pairs {ι : Type} [Fintype ι] (θ : ι → ℝ) (zero : ∑ i, θ i = 0) : ∑ i, ∑ j, (θ i - θ j) ^ 2 = 2 * (Fintype.card ι * ∑ i, θ i ^ 2) := by
  have e (i j : ι) : (θ i - θ j) ^ 2 = θ i ^ 2 - 2 * (θ i * θ j) + θ j ^ 2 := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, zero, mul_zero, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **What a step loses, for `N` states that are swapped.** The bill at flat of `n` sets is `n/4` of the squares, less `N/24` for the pairs. -/
theorem loss {N m n side row s : ℝ} (hm : m ≠ 0) (hs : s ≠ 0) (beside : side / 4 * s - N / 24 * s = m ^ 2 * (n / 4 * s - N / 24 * s)) (shared : row = side / m ^ 2) :
    row = n - (1 - 1 / m ^ 2) * (N / 6) := by
  have e : side = m ^ 2 * n - (m ^ 2 - 1) * (N / 6) := by
    have : s * (side - (m ^ 2 * n - (m ^ 2 - 1) * (N / 6))) = 0 := by linear_combination 4 * beside
    linarith [(mul_eq_zero.1 this).resolve_left hs]
  rw [shared, e]; field_simp

/-- It is what `ColourFall` has for three. -/
theorem three (m n : ℝ) : n - (1 - 1 / m ^ 2) * (3 / 6) = n - (1 - 1 / m ^ 2) / 2 := by ring

/-! ## 3. Matter and swaps together -/

/-- **Whole places of matter keep the ratio.** `y` is what they add for one unit of squares. -/
theorem matter_alike (y : ℝ) : (inverse 4 + 4 * y) / (inverse (32 / 3) + 32 / 3 * y) = 3 / 8 ∨ inverse 1 + y = 0 := by
  by_cases h : inverse 1 + y = 0
  · exact Or.inr h
  · left
    have a : inverse 4 + 4 * y = 4 * (inverse 1 + y) := by unfold inverse; ring
    have b : inverse (32 / 3) + 32 / 3 * y = 32 / 3 * (inverse 1 + y) := by unfold inverse; ring
    rw [a, b, mul_div_mul_right _ _ h]; norm_num

/-- **When is light stronger far away than at a link?** `y` is what matter adds for a unit of squares, and `p` what the swaps take. -/
theorem stronger {y p : ℝ} (pos : 0 < inverse (32 / 3) + 32 / 3 * y - p) : 1 / inverse (32 / 3) < 1 / (inverse (32 / 3) + 32 / 3 * y - p) ↔ 32 / 3 * y < p := by
  have q : 0 < inverse (32 / 3) := by unfold inverse; positivity
  rw [one_div_lt_one_div q pos]
  constructor <;> intro h <;> linarith

end E8Transitions.ThreeStrengths
