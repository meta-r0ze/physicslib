import ParticleAction.DarkStep
import E8Transitions.LinkMeeting

/-!
# The step of matter: axes or corners?

`E8Action.ForwardStep` lets the fermion use the six ticks along the axes, and `E8Action.CornerStep` all eight corners with a spin of two states. Which one is the step of a matter channel? **Neither.**

**E8 gives four corners.** A step carries a channel if its internal part is that of the channel (`Carries`).
* `eight_steps`: each of the 16 channels has eight such roots, and each of them goes to a corner. `axes_carry_none`: a tick of spacetime carries no channel. So **matter goes to corners, and the six ticks along the axes are free for light** (`E8Transitions.LinkMessage.lights`).
* `forward_four`: four of the eight go forward in time, and the other four go back.
* `hands`: the four forward corners are one tetrahedron for the six left quark channels and the two left leptons, and the opposite one for the right channels. **So left and right are the two tetrahedra.** A mirror of space exchanges them. This was not put in.

**Each carrier goes its own way.** Let a step be lossless on the lattice (`Lossless`). `own_way`: if no two pairs of places have the same difference, the parts of the step have nothing in common: what goes to one corner never mixes with what goes to another. The four corners are such places (`apart`).
* `four_states`: **so a step to four corners needs at least four states.** They are the four carriers, one for each corner. The spin of two states of `CornerStep` is too small, and it needs the corners that go back or belong to the other hand.
* So the most general step is a mixing at a site and then each carrier its own way (`E8Transitions.OwnRoute` has the second part).

**The speed.** Without a mixing a carrier goes straight to its corner. Numerical (`tools/link_message_cone.py`): with a mixing that treats the four corners alike there are two kinds.
* Plain: the massless waves have different speeds in different directions.
* With the signs of a spin (the carriers turn as the units of the quaternions): one speed in all directions, `1/(2√3)` of a hop for each tick, for each angle of the mixing.

A message goes one hop in two ticks, and its waves have half of that speed: `1/4` of a hop. So **light and matter do not yet have one speed: 0.250 and 0.289.** The ratio is `√3/2`, the length of a step to a corner in hops. Along one axis with no mixing the message and an end of it do agree (`LinkMessage.half`).

**Three ways to close the gap, and none does** (numerical: `tools/link_message_cone.py`).
* Let each end mix as a carrier of matter does, and stay in the codebook. Then the waves have the speed `0.289`. But they are waves along their direction, like sound, and the patterns across it stand still. This is not light.
* Let both ends also go to one corner. Then there are waves across the direction with the speed `0.289`. But a third of the wave is in pairs that a link cannot hold (`E8Transitions.LinkPillars.same_corner`, `nothing_read`).
* Let nothing mix in an empty place. Then light goes `1/2` along six directions only and matter `√3/2` to its corners. Light is slower again, and it has preferred directions.

So the open thing is not the link. **It is what a place does with the messages and carriers that meet in it.** For messages the two totals fix the speed `1/4`, however often they turn (`E8Transitions.PlaceRule`). For the carriers of a channel no such rule is known, and `0.289` belongs to a mixing that is put in by hand.

**Premises:** the placement of the channels, and that the step of a carrier has the internal part of its channel.
-/

noncomputable section
open Matrix Finset
namespace ParticleAction.MatterStep
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment ChannelPlacement DarkStep E8Transitions E8Transitions.Space

/-! ## Where a channel can go -/

/-- The step `a` has the internal part of the channel. `channelE8` is twice the internal message. -/
def Carries (c : Channel) (a : V) : Prop := ∀ d ∈ internalRoots, pairing (channelE8 c) d = 2 * pairing a d
instance (c : Channel) (a : V) : Decidable (Carries c a) := inferInstanceAs (Decidable (∀ d ∈ internalRoots, _))

/-- The steps that carry a channel. -/
def steps (c : Channel) : List V := rootList.filter fun a => Carries c a

/-- The channels on the left side. -/
def Left (c : Channel) : Prop := (∃ q, c = .inl q) ∨ ∃ l, c = .inr (.inr (.inl l))
instance (c : Channel) : Decidable (Left c) := inferInstanceAs (Decidable (_ ∨ _))

/-- One tetrahedron of corners. The opposite one is `−tetra`. -/
def tetra : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem eight_steps : ∀ c : Channel, (steps c).length = 8 ∧ ∀ a ∈ steps c, ∀ i, place a i = 1 ∨ place a i = -1 := by decide +kernel

theorem axes_carry_none : ∀ r ∈ LinkMessage.lights, ∀ c : Channel, ¬ Carries c r := by decide +kernel

theorem forward_four : ∀ c : Channel, ((steps c).filter fun a => pairing a RestTicks.rest = 1).length = 4 ∧ ((steps c).filter fun a => pairing a RestTicks.rest = -1).length = 4 := by decide +kernel

/-- **Left and right are the two tetrahedra.** -/
theorem hands : ∀ c : Channel, ∀ a ∈ steps c, pairing a RestTicks.rest = 1 → if Left c then ∃ i, place a = tetra i else ∃ i, place a = -tetra i := by decide +kernel

/-! ## Each carrier goes its own way -/

section general
variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- A step to the places `p i` with the parts `A i` loses nothing on the lattice: what comes back from a place `d` away is all for `d = 0` and nothing else. -/
def Lossless (p : ι → Fin 3 → ℤ) (A : ι → Matrix n n ℂ) : Prop := ∀ d, ∑ i, ∑ j, (if p j - p i = d then (A i)ᴴ * A j else 0) = if d = 0 then 1 else 0

/-- No two pairs of places have the same difference. -/
def Apart (p : ι → Fin 3 → ℤ) : Prop := ∀ i j k l, i ≠ j → p j - p i = p l - p k → k = i ∧ l = j

/-- **Each carrier goes its own way.** -/
theorem own_way [DecidableEq ι] {p : ι → Fin 3 → ℤ} {A : ι → Matrix n n ℂ} (h : Lossless p A) (ap : Apart p) {i j : ι} (ne : i ≠ j) : (A i)ᴴ * A j = 0 := by
  have z : p j - p i ≠ 0 := fun e => ne (ap i j i i ne (by rw [e, sub_self])).2
  have k := h (p j - p i)
  rw [ite_eq_right z, sum_eq_single i, sum_eq_single j, ite_eq_left rfl] at k
  · exact k
  · exact fun l _ hl => ite_eq_right fun e => hl (ap i j i l ne e.symm).2
  · exact fun e => absurd (mem_univ j) e
  · exact fun l _ hl => sum_eq_zero fun m _ => ite_eq_right fun e => hl (ap i j l m ne e.symm).1
  · exact fun e => absurd (mem_univ i) e

/-- **As many states as places.** -/
theorem states_needed [DecidableEq ι] {p : ι → Fin 3 → ℤ} {A : ι → Matrix n n ℂ} (h : Lossless p A) (ap : Apart p) (used : ∀ i, A i ≠ 0) : Fintype.card ι ≤ Fintype.card n := by
  have col (i : ι) : ∃ x, (fun y => A i y x) ≠ 0 := by
    by_contra q
    push Not at q
    exact used i (by ext y x; exact congrFun (q x) y)
  choose x hx using col
  let w : ι → EuclideanSpace ℂ n := fun i => WithLp.toLp 2 fun y => A i y (x i)
  have li : LinearIndependent ℂ w := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i e => hx i (congrArg WithLp.ofLp e)) fun i j ne => ?_
    have := congrFun (congrFun (own_way h ap ne) (x i)) (x j)
    simpa [w, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using this
  simpa using li.fintype_card_le_finrank

end general

theorem apart : Apart tetra ∧ Apart fun i => -tetra i := by
  constructor <;> (unfold Apart; decide +kernel)

/-- **Matter needs four states**, one for each corner. -/
theorem four_states {n : Type*} [Fintype n] [DecidableEq n] {A : Fin 4 → Matrix n n ℂ} (h : Lossless tetra A) (used : ∀ i, A i ≠ 0) : 4 ≤ Fintype.card n := by
  simpa using states_needed h apart.1 used

end ParticleAction.MatterStep
