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

**Is the charge kept?** Yes, if nothing depends on how the local frames are set (`E8Action.TickLight.frame_blind` for the links). `blind_keeps`: a meeting that is blind to one turn of all frames keeps the total charge. `quiet_passes`: so if the quiet node has the same charge before and after, **it leaves each channel as it is.** `no_join`: it does not join with a tick that matter hops with. It can join with ten other ticks (`QuietNode.matter_meets`). That matter never uses these is not derived.

**Why no charge fits.** `opposite`: the up quark and the down quark of one colour are opposite internal messages, but their charges are `2/3` and `−1/3`. `not_from_place`: so **the charge is not a linear function of the internal place.** A part of it is kept somewhere else.

**The weak change.** `no_single_weak`: no single internal step turns an up quark into the down quark of the same colour. `two_weak`: two steps at a right angle do. So this event needs two steps, or something that is not an internal step.

**Premises:** the placement of the channels and their charges, that a meeting is a reflection, that no result depends on the local frames, and that a step which light does not see has no charge.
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

/-- One turn `θ` of all local frames gives a state of charge `q` the phase `θ q`. A meeting is blind to it if the amplitude does not change. -/
def Blind {S : Type*} (q : S → ℝ) (M : S → S → ℂ) : Prop :=
  ∀ (θ : ℝ) (c d : S), Complex.exp ((θ * q d : ℝ) * Complex.I) * M d c = M d c * Complex.exp ((θ * q c : ℝ) * Complex.I)

/-- A meeting that is blind to the frames keeps the total charge. -/
theorem blind_keeps {S : Type*} {q : S → ℝ} {M : S → S → ℂ} (h : Blind q M) {c d : S} (hM : M d c ≠ 0) : q d = q c := by
  by_contra ne
  have k : q d - q c ≠ 0 := sub_ne_zero.2 ne
  have e := h (Real.pi / (q d - q c)) c d
  rw [mul_comm (M d c)] at e
  have e := mul_right_cancel₀ hM e
  have s : ((Real.pi / (q d - q c) * q d : ℝ) : ℂ) * Complex.I = ((Real.pi / (q d - q c) * q c : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    field_simp
    ring
  rw [s, Complex.exp_add, Complex.exp_pi_mul_I] at e
  have z := Complex.exp_ne_zero (((Real.pi / (q d - q c) * q c : ℝ) : ℂ) * Complex.I)
  apply z; linear_combination (-1/2 : ℂ) * e

/-- `n` is the state of the node, `y` all else that takes part. If neither has charge before or after, a blind meeting by the quiet step leaves each channel as it is. -/
theorem quiet_passes {N : Type*} (qN : N → ℝ) (M : Channel × N → Channel × N → ℂ)
    (blind : Blind (fun s => (CarrierChannels.electric s.1 : ℝ) + qN s.2) M) {c d : Channel} {n m : N}
    (neutral : qN n = qN m) (step : met E8Transitions.RestTicks.stillTick c = channelE8 d) (hM : M (d, m) (c, n) ≠ 0) : d = c := by
  have e := blind_keeps blind hM
  simp only [neutral, add_left_inj, Rat.cast_inj] at e
  exact (quiet_idle.2.2 c d step e.symm).symm

/-- The ticks that matter hops with do not join with the quiet tick, and do not change it. -/
theorem no_join : ∀ r ∈ E8Transitions.RestTicks.spacetimeTicks, E8Substrate.Lattices.pairing E8Transitions.RestTicks.stillTick r = 0 ∧ E8Transitions.RestTicks.stillTick + r ∉ rootList := by decide +kernel

end ParticleAction.ChargeMeeting
