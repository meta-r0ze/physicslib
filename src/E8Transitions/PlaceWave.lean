import E8Transitions.PlaceRoom

/-!
# Light in an empty place

`PlaceRoom`: messages that meet need a place that is neither empty nor full. How full is the vacuum? **The upkeep of the vacuum cell does not tell.**

**What one service on a line is.** It is one comparison of a channel with the reference, once for each visit (`E8Constants.BlindSchedule`). `E8Constants.BalancedAvailability.executed` counts it for the 16 channels, from the place of the reference and the targets of the channels. What a channel carries does not enter. So an empty line and a line in use have the same upkeep, and `171/172` is the share of visits that do not land on the reference. It is not a filling.

**A vacuum with messages is not forced.** Each message costs one minimum (`PlaceRule.same_price`), an empty place costs none, and meetings keep the number of messages. So messages in the vacuum would be a start condition.

**Light does not need them.** The state of a place is an amplitude for each word, and a reading is a sum over the words (`LinkPillars.signed`). Take the update `mix`: it keeps the part of the state that the two totals read, and changes the sign of the rest.
* `mix_twice`: used twice it gives back the start. It is real and symmetric (`mix_symmetric`). So it loses nothing.
* `keeps_el`, `keeps_mag`: it keeps both totals.
* It acts on one message alone. A message that arrives by itself goes on as a sum of messages, in parts of a half (`parts`). One message in, one message out: the number is kept.

Then each part goes its own way. With `PlaceRoom.own_flow` the long waves are those of light, with a quarter of a hop for each tick. Numerical (`tools/link_message_cone.py`): of the eight updates of this kind that serve the axes alike, this is the only one that moves and has one speed in all directions. **So the vacuum can be empty.** The table of `PlaceRoom` is for messages that are counted and not for amplitudes.

**The energy of a message.** Along an axis the phase is `k/4` for each tick, with `k` the phase for a hop, at each wavelength (numerical), and in long waves it is `|k|/4` in all directions. It goes to zero with `k`. So a message has no rest phase: **it has no mass.** Its line has room for `π` in each tick, which is never used up.

**A second family.** The update also has waves that change sign at each mixing (numerical, phase near a half turn). They have the same speeds. What they are is open.

**Another candidate.** Here a message is a thing of its own, and its speed is lower than that of matter of `E8Action.ForwardStep`, `1/√3` of a hop. A pair of a carrier and an empty line has the speed of matter (`E8Action.CarrierPair`), and `LinkPillars.pair_is_link` says what it is on E8. That is the better candidate.

**Premises:** that the state of a place is an amplitude, and that the update is of this kind: real, its own inverse, and alike for the axes.
-/

noncomputable section
open Matrix
namespace E8Transitions.PlaceWave
open E8Substrate E8Substrate.Lattices E8Action.ClockRing TickSpeeds Space LinkMessage PlaceRule

/-- What two words have in common for the two totals, times `256`. -/
def common (w u : V × V) : ℤ := 4 * (el w ⬝ᵥ el u) + mag w ⬝ᵥ mag u

/-- The update of a place, times `128`: twice the part that the totals read, less one. -/
def mix (w u : V × V) : ℤ := common w u - if u = w then 128 else 0

theorem mix_symmetric : ∀ w ∈ words, ∀ u ∈ words, mix w u = mix u w := by decide +kernel

/-- **Used twice it gives back the start.** `16384 = 128²`. -/
theorem mix_twice : ∀ w ∈ words, ∀ u ∈ words, (words.map fun x => mix w x * mix x u).sum = if u = w then 16384 else 0 := by decide +kernel

/-- **It keeps the electric total.** -/
theorem keeps_el : ∀ w ∈ words, ∀ i, (words.map fun u => mix w u * el u i).sum = 128 * el w i := by decide +kernel

/-- **It keeps the magnetic total.** -/
theorem keeps_mag : ∀ w ∈ words, ∀ i, (words.map fun u => mix w u * mag u i).sum = 128 * mag w i := by decide +kernel

/-- What a reading sees of the update: a word less its opposite. In units of `128` the entries are `0`, `±1/2` for other words, and never the word itself. -/
theorem parts : ∀ w ∈ words, ∀ u ∈ words, ∀ v ∈ words, v.1 = u.1 → el v = -el u →
    (mix w u - mix w v = 0 ∨ mix w u - mix w v = 64 ∨ mix w u - mix w v = -64) ∧ (u.1 = w.1 → mix w u - mix w v = 0) := by decide +kernel

end E8Transitions.PlaceWave
