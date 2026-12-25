import ParticleAction.ChannelPlacement
import E8Transitions.QuietNode

/-!
# Which steps of E8 light and matter see

`E8Transitions.QuietNode`: light on the spacetime D₄ does not see the tick `stillTick`. Does matter see it? The 16 channels of a generation have a place in the internal D₄ (`ChannelPlacement.channelE8`). A meeting acts on a channel by the reflection in the step.

**Matter sees it, and is changed by it.** `quiet_changes`: eight of the 16 channels do not change. The other eight change into another channel:

| Channel | Becomes | Charge |
| --- | --- | --- |
| Left up quark of one colour | Left electron | `2/3` to `−1` |
| Left down quark of that colour | Neutrino | `−1/3` to `0` |
| Right up quark of a colour | Right down quark of another | `2/3` to `−1/3` |

* No one number is the charge that `stillTick` would have to carry in these events (`ChargeMeeting.others_carry_none`, for all 18 steps of this kind). So they can not keep the charge.
* So if each reflection is allowed, a sky with quiet nodes would turn quarks into leptons. If a meeting must keep the charge, they do not act on matter at all (`ChargeMeeting.quiet_idle`).

**No other step does better.** `seen`: each root of E8 overlaps a root of the spacetime D₄ or a channel. So **each single step is seen by light or by matter.** `internal_changes`: each of the 24 internal roots changes the charge or the axis (colour or lepton) of some channel.

`colour_steps`: six internal roots change no charge at all. They exchange two colours, so they are not dark to the strong force. `stillTick` is not one of them in this placement.

**Nor does a sum of steps.** `only_nothing`: a message of any cost that overlaps no spacetime root and no channel is zero. A node that lasts counts ticks, so its sum of steps is not zero (`E8Transitions.TickCount.never_home`). So nothing that lasts on E8 is unseen by both.

**What is left.** To be seen by a channel is less than to have a charge: the neutrino is a channel and has none. So a dark record can still be a neutral record that matter sees weakly. The channels have no heavy one. Or a meeting of `stillTick` with these channels does not occur. `ChargeMeeting.quiet_idle` shows the second case if each meeting must keep the charge.

**Premises:** the placement of the channels, their charges, and that a meeting is the reflection in the step (`E8Transitions.SplitRecord`).
-/

noncomputable section
namespace ParticleAction.DarkStep
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment ChannelPlacement E8Constants E8Transitions.QuietNode

abbrev Channel := PacketGaugeActions.Channels

/-- What a meeting with the step `r` makes of a channel. `channelE8` is twice the minimal vector. -/
def met (r : V) (c : Channel) : V := channelE8 c - pairing (channelE8 c) r • r

/-- The left up quark of the third colour, the left down quark, a right up quark. -/
def upL : Channel := .inl (2, 0)
def downL : Channel := .inl (2, 1)
def upR : Channel := .inr (.inl (0, 0))

/-- **What becomes of matter.** -/
theorem quiet_changes : (Finset.univ.filter fun c : Channel => met E8Transitions.RestTicks.stillTick c = channelE8 c).card = 8 ∧
    met E8Transitions.RestTicks.stillTick upL = channelE8 (.inr (.inr (.inl 1))) ∧ met E8Transitions.RestTicks.stillTick downL = channelE8 (.inr (.inr (.inl 0))) ∧ met E8Transitions.RestTicks.stillTick upR = channelE8 (.inr (.inl (1, 1))) := by decide +kernel

theorem charges : CarrierChannels.electric upL = 2 / 3 ∧ CarrierChannels.electric (.inr (.inr (.inl 1))) = -1 ∧ CarrierChannels.electric downL = -1 / 3 ∧
    CarrierChannels.electric (.inr (.inr (.inl 0))) = 0 ∧ CarrierChannels.electric upR = 2 / 3 ∧ CarrierChannels.electric (.inr (.inl (1, 1))) = -1 / 3 := by decide +kernel

/-- **Each step is seen**, by light or by matter. -/
theorem seen : ∀ r ∈ rootList, (∃ s ∈ spacetimeRoots, pairing r s ≠ 0) ∨ ∃ c : Channel, pairing (channelE8 c) r ≠ 0 := by decide +kernel

/-- **Each internal step changes the charge or the axis of some channel.** -/
theorem internal_changes : ∀ r ∈ internalRoots, ∃ c d : Channel, met r c = channelE8 d ∧ (CarrierChannels.electric c ≠ CarrierChannels.electric d ∨ CarrierChannels.axis c ≠ CarrierChannels.axis d) := by decide +kernel

/-- **Six of them change no charge.** They exchange colours. -/
theorem colour_steps : (internalRoots.filter fun r => ∀ c d : Channel, met r c = channelE8 d → CarrierChannels.electric c = CarrierChannels.electric d).length = 6 ∧
    ∀ r ∈ internalRoots, (∀ c d : Channel, met r c = channelE8 d → CarrierChannels.electric c = CarrierChannels.electric d) →
      ∃ c d : Channel, met r c = channelE8 d ∧ CarrierChannels.axis c ≠ CarrierChannels.axis d ∧ CarrierChannels.axis c ≠ 0 ∧ CarrierChannels.axis d ≠ 0 := by decide +kernel

/-- **Only nothing is unseen.** A message of any cost that overlaps no spacetime root and no channel is zero. -/
theorem only_nothing (z : V) (light : ∀ s ∈ spacetimeRoots, pairing z s = 0) (matter : ∀ c : Channel, pairing z (channelE8 c) = 0) : z = 0 := by
  have g (w u : V) (e : gram.mulVec w = u) : pairing z w = ∑ i, z i * u i := by rw [← e]; rfl
  have h1 := light a (by decide +kernel)
  have h2 := light b (by decide +kernel)
  have h3 := light E8Action.ClockAlignment.c (by decide +kernel)
  have h4 := light beta (by decide +kernel)
  have h5 := matter (.inr (.inr (.inr 0)))
  have h6 := matter (.inr (.inl (0, 1)))
  have h7 := matter (.inr (.inl (1, 1)))
  have h8 := matter (.inr (.inl (2, 1)))
  rw [g _ ![0, 0, 0, 0, 0, 0, 0, -1] (by decide +kernel)] at h1
  rw [g _ ![0, 0, 0, 0, 0, 0, -1, 2] (by decide +kernel)] at h2
  rw [g _ ![0, 0, 0, 0, 0, -1, 2, -1] (by decide +kernel)] at h3
  rw [g _ ![-1, 0, 0, 0, 0, 1, 0, -1] (by decide +kernel)] at h4
  rw [g _ ![1, -2, 0, 0, 0, 1, 0, 0] (by decide +kernel)] at h5
  rw [g _ ![-1, -2, 0, 2, 0, -1, 0, 0] (by decide +kernel)] at h6
  rw [g _ ![-1, 0, 2, -2, 2, -1, 0, 0] (by decide +kernel)] at h7
  rw [g _ ![-1, 0, 2, 0, -2, 1, 0, 0] (by decide +kernel)] at h8
  simp [Fin.sum_univ_succ] at h1 h2 h3 h4 h5 h6 h7 h8
  funext i
  fin_cases i <;> simp <;> omega

end ParticleAction.DarkStep
