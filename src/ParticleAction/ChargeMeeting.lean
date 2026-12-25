import ParticleAction.DarkStep

/-!
# Which meetings keep charge and colour

A meeting of a channel with an internal step is the reflection in the step (`DarkStep.met`). The channel gives off `k` copies of the step. If charge is kept, one number `q` is the charge of the step, for all channels that it meets.

| Internal steps | Number | What they do | Can they carry a charge? |
| --- | --- | --- | --- |
| Colour steps (`DarkStep.colour_steps`) | 6 | Exchange two colours. The charge does not change | Yes, zero (`six_carry`) |
| The others | 18 | Change colour, or quark and lepton, together with the charge | **No.** No number fits (`others_carry_none`) |

**With charge kept, the 18 do nothing at all.** Light on the spacetime D₄ does not see an internal step, so its charge is zero. `others_idle`: a neutral step of the 18 has no event that keeps the charge, with any channel. So **the only single internal events are the six colour exchanges.**

**The quiet node.** `quiet_idle`: `stillTick` is one of the 18. So if a meeting must keep the charge, **a quiet node passes all 16 channels with no event, and light passes it too.** The bad result of `DarkStep.quiet_changes` came from a rule that is too loose. The quiet node is a candidate for a dark record again, not more: its amount, and what a pass without an event costs, are not derived.

**Why no charge fits.** `opposite`: the up quark and the down quark of one colour are opposite internal messages, but their charges are `2/3` and `−1/3`. `not_from_place`: so **the charge is not a linear function of the internal place.** A part of it is kept somewhere else.

**The weak change.** `no_single_weak`: no single internal step turns an up quark into the down quark of the same colour. `two_weak`: two steps at a right angle do. So this event needs two steps, or something that is not an internal step.

**Premises:** the placement of the channels and their charges, that a meeting is a reflection, that it keeps the charge, and that a step which light does not see has none.
-/

noncomputable section
namespace ParticleAction.ChargeMeeting
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment ChannelPlacement E8Constants E8Transitions.QuietNode DarkStep CarrierChannels

/-- The step can carry the charge `q`: each meeting with it keeps the total. -/
def Carries (r : V) (q : ℚ) : Prop := ∀ c d : Channel, met r c = channelE8 d → 2 * (electric c - electric d) = pairing (channelE8 c) r * q

/-- The step changes no charge. -/
def Colour (r : V) : Prop := ∀ c d : Channel, met r c = channelE8 d → electric c = electric d

instance (r : V) : Decidable (Colour r) := inferInstanceAs (Decidable (∀ c d : Channel, met r c = channelE8 d → electric c = electric d))

theorem six_carry {r : V} (h : Colour r) : Carries r 0 := fun c d e => by rw [h c d e]; ring

theorem clash : ∀ r ∈ internalRoots, ¬ Colour r → ∃ c d : Channel, met r c = channelE8 d ∧ ∃ c' d' : Channel, met r c' = channelE8 d' ∧
    (pairing (channelE8 c') r : ℚ) * (electric c - electric d) ≠ pairing (channelE8 c) r * (electric c' - electric d') := by decide +kernel

/-- **No charge fits the other 18.** -/
theorem others_carry_none {r : V} (hr : r ∈ internalRoots) (h : ¬ Colour r) (q : ℚ) : ¬ Carries r q := by
  intro k
  obtain ⟨c, d, e, c', d', e', ne⟩ := clash r hr h
  have a := k c d e
  have b := k c' d' e'
  exact ne (by linear_combination (pairing (channelE8 c') r : ℚ) / 2 * a - (pairing (channelE8 c) r : ℚ) / 2 * b)

/-- **With charge kept, the other 18 have no event.** -/
theorem others_idle : ∀ r ∈ internalRoots, ¬ Colour r → ∀ c d : Channel, met r c = channelE8 d → electric c = electric d → c = d := by decide +kernel

/-- **A quiet node passes all matter**, if a meeting must keep the charge. -/
theorem quiet_idle : E8Transitions.RestTicks.stillTick ∈ internalRoots ∧ ¬ Colour E8Transitions.RestTicks.stillTick ∧ ∀ c d : Channel, met E8Transitions.RestTicks.stillTick c = channelE8 d → electric c = electric d → c = d := by
  have h : E8Transitions.RestTicks.stillTick ∈ internalRoots ∧ ¬ Colour E8Transitions.RestTicks.stillTick := by decide +kernel
  exact ⟨h.1, h.2, others_idle _ h.1 h.2⟩

theorem opposite : channelE8 downL = -channelE8 upL ∧ electric upL + electric downL = 1 / 3 := by decide +kernel

/-- **The charge is not read from the internal place alone.** -/
theorem not_from_place : ¬ ∃ f : V →+ ℚ, ∀ c : Channel, f (channelE8 c) = electric c := by
  rintro ⟨f, h⟩
  have a := opposite.2
  rw [← h, ← h, opposite.1, map_neg] at a
  norm_num at a

theorem no_single_weak : ∀ r ∈ internalRoots, met r upL ≠ channelE8 downL := by decide +kernel

theorem two_weak : ∃ r ∈ internalRoots, ∃ s ∈ internalRoots, pairing r s = 0 ∧ met r upL - pairing (met r upL) s • s = channelE8 downL := by decide +kernel

end ParticleAction.ChargeMeeting
