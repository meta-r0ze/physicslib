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
* `at_most_two`, `not_four`: **if** the vacuum only weakens the pull on the way to far (`TwoStrengths.far_less`), `k` is one or two with `1/Z` far away. This holds for a turn that swaps no states. Light on short links has a part that swaps (`ThreeStrengths.stronger`), so there this is no bound. `two`: with two it is `3/(128 π)`, `1/134.04`, at a link.

**Two, for a wave of matter has two spins.** A link moves a state at a place, and this is a channel and a spin. The wall is in the channel (`CarrierChannels.wall`).
* `must_read`: if each state has to know for itself if its triangle is flat, no state may go without a reader. More than one for a state is no event of its own (`E8Action.LoopReading.one_event`). So the readers are the states.
* `states`: **these are 32, with eight sets of three colours, and `32/3` for the squares of the charges.** So `k = 2`.
* **So no clock is asked for.** One pulse takes all states at once (`E8Action.OnePulse`), and the readers are not spread over the slots of a refresh. The reading by slots (`Readers.per_slot`) is another one, and the two do not go together: it gives `1/(43 π)` and this one `3/(128 π)`.

**One length for all.** `ThreeStrengths` takes light apart into two turns. By hand 32 readers then fit colour and the left turn at one length of a link, and the third part does not fit.

* `unread_drifts`: a state with no reader drifts at no cost, and PM's Map does not allow this. So each state reads for itself.

**Premises.** The phase that a state gets in a round is a part of its record. All states are read in one tick. The flag of `E8Action.CommonResponse`, for weak waves (`weak_flag`). The charges of the channels (SCOPE, Representation content).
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

/-! ## The states -/

/-- **No state may go without a reader.** `θ` is the flux as each state sees it. If the readers `S` find all flat only when it is flat for each state, then all states are readers. -/
theorem must_read {ι : Type} [DecidableEq ι] (S : Finset ι) : (∀ θ : ι → ℝ, (∀ s ∈ S, (1 - Real.cos (θ s)) / 2 = 0) → ∀ s, Real.cos (θ s) = 1) ↔ ∀ s, s ∈ S := by
  constructor
  · intro h s
    by_contra c
    have := h (Pi.single s π) (fun t ht => by rw [Pi.single_eq_of_ne (fun e => c (by rw [← e]; exact ht))]; simp) s
    rw [Pi.single_eq_same, Real.cos_pi] at this
    norm_num at this
  · intro h θ flat s
    linarith [flat s (h s)]

/-- **A state with no reader drifts.** There is a flux that costs nothing for all readers, and takes the phase of this state past each bound, a little more in each round. So it has no Map (`PersistenceMechanics.PillarNecessity.map_necessary`: with no gain toward its reference a record that drifts does not persist). -/
theorem unread_drifts {ι : Type} [DecidableEq ι] (S : Finset ι) {s : ι} (unread : s ∉ S) : ∃ θ : ι → ℝ, (∀ t ∈ S, (1 - Real.cos (θ t)) / 2 = 0) ∧ ∀ bound : ℝ, ∃ rounds : ℕ, bound < rounds * θ s := by
  refine ⟨Pi.single s 1, fun t ht => ?_, fun B => ?_⟩
  · rw [Pi.single_eq_of_ne (fun e => unread (by rw [← e]; exact ht))]; simp
  · obtain ⟨n, h⟩ := exists_nat_gt B
    exact ⟨n, by rw [Pi.single_eq_same, mul_one]; exact h⟩

/-- A state at a place: a channel and a spin. -/
abbrev State := Channels × Fin 2

/-- **The states of a place are two readings of each channel.** -/
theorem states : Fintype.card State = E8Substrate.Channels.channelTotal ∧ (Finset.univ.filter fun s : State => axis s.1 ≠ 0).card = 4 * 2 * 3 ∧
    ∑ s : State, electric s.1 ^ 2 = 16 / 3 * 2 := by
  refine ⟨by rw [E8Substrate.Channels.channel_total]; decide +kernel, by decide +kernel, ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, charges]
  norm_num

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

/-- Four readings are too many. -/
theorem not_four : ¬ 64 * π * ((4 : ℕ) : ℝ) / 3 ≤ E8Substrate.geometricIndex := fun h => absurd (at_most_two 4 h) (by norm_num)

/-- **With two readings**: `1/134.04` at a link, and what is left for the vacuum. -/
theorem two : 134.041 < 64 * π * 2 / 3 ∧ 64 * π * 2 / 3 < 134.042 ∧ 2.99 < E8Substrate.geometricIndex - 64 * π * 2 / 3 ∧ E8Substrate.geometricIndex - 64 * π * 2 / 3 < 3 := by
  have g := E8Substrate.geometricIndex_bounds
  have a := pi_gt_d6
  have b := pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [g.1, g.2]

end E8Transitions.ChannelReaders
