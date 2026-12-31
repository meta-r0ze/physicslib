import E8Transitions.Readers
import E8Constants.CarrierChannels
import E8Substrate.Channels

/-!
# If the channels of E8 are the readers of a link

`Readers`: the number of readers of a triangle is the strength of a link. A reader is a state that the link moves. E8 has a list of such states: the sixteen channels of the inner D4, with their charges (`E8Constants.CarrierChannels`).
So here the readers are counted and not supplied.

**What does not depend on how often a channel reads.**
* `coloured`: twelve channels have a colour, so there are four sets of three. `charges`: the squares of the charges add up to `16/3`.
* `light`, `colour`: with `k` readings for each channel, `α = 1/(4π · 16 k/3)` and `g² = 1/(2 k)`.
* `ratio`: **so `e²/g² = 3/8` at a link, for each `k`.** The reading of `Readers.common` with one factor for all directions of E8 is not asked for: the list of the channels gives the same number.
* `weak`: the left wall has four pairs, so the weak strength at a link is that of colour.

**How often?**
* `room`: a refresh serves each channel in a slot of its own, and there are 32. It has room for one round of them and not for two.
* `at_most_two`: the vacuum of charged matter only weakens the pull on the way to far (`TwoStrengths.far_less`). So with `1/Z` far away `k` is one or two. `two`: with two it is `3/(128 π)`, `1/134.04`, and the vacuum has to take `2.99` to `3`.

`k = 2` is what the two spins of a channel, or the 32 channels with the outer D4, would give. This is not derived.

**What is against one length for all.** By hand, with the usual laws for the strengths: colour with `k = 2` has its value at links far smaller than a nucleon, near the length of gravity, and the charge at links of `0.13` fm. So these counts
and the usual laws do not go with one length of a link.

**Premises.** Each state that a link moves reads it, and all alike. The flag of `E8Action.CommonResponse`, for weak waves (`weak_flag`). The charges of the channels (SCOPE, Representation content).
-/

noncomputable section
namespace E8Transitions.ChannelReaders
open Real E8Constants CarrierChannels PacketGaugeActions

/-! ## The list -/

/-- **Four sets of three.** -/
theorem coloured : (Finset.univ.filter fun c : Channels => axis c ≠ 0).card = 4 * 3 := by decide +kernel

/-- **The squares of the charges add up to `16/3`.** -/
theorem charges : ∑ c : Channels, electric c ^ 2 = 16 / 3 := by decide +kernel

/-- Four pairs on the left wall. -/
theorem weak : (Finset.univ.filter fun c : Channels => wall c = true).card = 4 * 2 := by decide +kernel

/-- **A weak flux `θ` is read with the square of the charge.** The flag of a charge `q` is `q² θ²/4` up to the fourth power. -/
theorem weak_flag {q θ : ℝ} (small : |q * θ| ≤ 1) : |(1 - Real.cos (q * θ)) / 2 - q ^ 2 * θ ^ 2 / 4| ≤ |q * θ| ^ 4 * (5 / 192) := by
  have h := Real.cos_bound small
  have e : (1 - Real.cos (q * θ)) / 2 - q ^ 2 * θ ^ 2 / 4 = -(Real.cos (q * θ) - (1 - (q * θ) ^ 2 / 2)) / 2 := by ring
  rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ## The strengths -/

/-- Light, with `k` readings for each channel. -/
theorem light {e n k : ℝ} (count : n = 16 / 3 * k) (strength : e ^ 2 = 1 / n) : e ^ 2 / (4 * π) = 3 / (64 * π * k) := by
  rw [strength, count]
  rcases eq_or_ne k 0 with h | h
  · simp [h]
  · field_simp; norm_num

/-- Colour, with `k` readings for each channel. -/
theorem colour {g n k : ℝ} (count : n = 4 * k) (strength : g ^ 2 = 2 / n) : g ^ 2 = 1 / (2 * k) := by
  rw [strength, count, show 4 * k = 2 * (2 * k) by ring, ← div_div]; norm_num

/-- **`3/8` at a link, for each number of readings.** -/
theorem ratio {e g k : ℝ} (hk : 0 < k) (light : e ^ 2 = 1 / (16 / 3 * k)) (colour : g ^ 2 = 2 / (4 * k)) : e ^ 2 / g ^ 2 = 3 / 8 := by
  rw [light, colour]; field_simp; norm_num

/-! ## How often -/

/-- **A refresh has room for one round of the 32 channels.** -/
theorem room (k : ℕ) : k * E8Substrate.Channels.channelTotal ≤ E8Substrate.E8Values.Delta ↔ k ≤ 1 := by
  rw [E8Substrate.Channels.channel_total, E8Substrate.E8Values.Delta_eq]; omega

/-- **One or two readings for a channel**, if the strength far away is `1/Z` and not more than that at a link. -/
theorem at_most_two (k : ℕ) (weaker : 64 * π * k / 3 ≤ E8Substrate.geometricIndex) : k ≤ 2 := by
  by_contra h
  have k3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
  have g := E8Substrate.geometricIndex_bounds.2
  nlinarith [pi_gt_three]

/-- **With two readings**: `1/134.04` at a link, and what is left for the vacuum. -/
theorem two : 134.041 < 64 * π * 2 / 3 ∧ 64 * π * 2 / 3 < 134.042 ∧ 2.99 < E8Substrate.geometricIndex - 64 * π * 2 / 3 ∧ E8Substrate.geometricIndex - 64 * π * 2 / 3 < 3 := by
  have g := E8Substrate.geometricIndex_bounds
  have a := pi_gt_d6
  have b := pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [g.1, g.2]

end E8Transitions.ChannelReaders
