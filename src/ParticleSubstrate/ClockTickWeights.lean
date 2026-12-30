import E8Transitions.RestTicks
import E8Action.Machine.SubstrateWeylRoots

/-!
# Equal tick weights from the aligned slice symmetries

`ClockAlignment` certifies one aligned spacetime `D4`, its twelve clock-silent
slice roots, and the six clock-axis roots at reading `+1` and six at reading
`-1`.

This module proves that reflections in the slice roots fix the clock reading
and act transitively on each six-root tick set. The six forward tick steps are
therefore one orbit of the substrate symmetries that fix the clock, and so are
the six backward steps.

The closure step is the same premise as in `SliceHop`: a weight defined inside
the substrate is invariant under the substrate's symmetries that fix the clock.
`SliceHop.silent_words_eq_orbit` shows the four clock-silent hop words are one
orbit of the clock-fixing swaps `swap01`, `swap23`, and `SliceHop.slice_uniform`
turns invariance under those swaps into a uniform weight. Given that premise,
the six forward steps carry equal weight and the six backward steps carry equal
weight. Closure itself is not proved here.

**All 22 forward roots.** `cu_keeps`, `classes_swap`: the reflection in `cu` keeps the clock and changes the two projection classes of
`ClockRing.plus_split` into each other. By number the 22 are two orbits, of `2` and of `20` (`tools/clock_stabilizer_orbits.py`, with this
reflection added). So one ratio is left free by the symmetries of the clock, and it is not the one between the classes.

The finite orbit checks are `forward_closed`, `forward_one_orbit`,
`backward_closed` and `backward_one_orbit`; the clock invariance of a slice
reflection is `clockReading_reflect`.
-/

namespace ParticleSubstrate.ClockTickWeights

open E8Action.ClockRing
open E8Action.ClockAlignment
open E8Substrate

open E8Action.SubstrateWeylRoots (reflectIn)

/-- Reflecting a root in itself gives its negative. -/
theorem pair_reflect_self (alpha : V) (h : E8Substrate.Lattices.pairing alpha alpha = 2) :
    reflectIn alpha alpha = -alpha := by
  funext i
  simp [reflectIn, Pi.neg_apply, h]
  ring

/-- The clock reading is linear under integer scaling. -/
theorem clockReading_smul (k : ℤ) (x : V) :
    clockReading (k • x) = (k : ZMod 43) * clockReading x := by
  unfold clockReading
  rw [pair_smul_left, pair_smul_left]
  push_cast
  ring

/-- **A slice reflection fixes the clock reading.** The slice root is
clock-silent, so subtracting its integer multiple leaves the reading unchanged. -/
theorem clockReading_reflect (v alpha : V) (h : clockReading alpha = 0) :
    clockReading (reflectIn alpha v) = clockReading v := by
  unfold reflectIn
  rw [sub_eq_add_neg, clockReading_add, clockReading_neg, clockReading_smul, h,
    mul_zero, neg_zero, add_zero]

/-- The six backward clock-axis roots. -/
def backwardRoots : List V := clockAxisRoots.filter fun r => clockReading r = -1

theorem backwardRoots_length : backwardRoots.length = 6 := by decide +kernel

/-- **The forward tick set is closed under slice reflections.** -/
theorem forward_closed :
    ∀ alpha ∈ sliceRoots, ∀ f ∈ E8Transitions.RestTicks.spacetimeTicks, reflectIn alpha f ∈ E8Transitions.RestTicks.spacetimeTicks := by
  decide +kernel

/-- **The backward tick set is closed under slice reflections.** -/
theorem backward_closed :
    ∀ alpha ∈ sliceRoots, ∀ f ∈ backwardRoots, reflectIn alpha f ∈ backwardRoots := by
  decide +kernel

/-- The first forward tick root. -/
def f0 : V := E8Transitions.RestTicks.spacetimeTicks.headD 0

/-- The first backward tick root. -/
def b0 : V := backwardRoots.headD 0

theorem f0_mem : f0 ∈ E8Transitions.RestTicks.spacetimeTicks := by decide +kernel
theorem b0_mem : b0 ∈ backwardRoots := by decide +kernel

/-- The finite check that two slice reflections carry `f0` to each forward root. -/
def forwardHit (f : V) : Bool :=
  sliceRoots.any fun alpha =>
    sliceRoots.any fun beta => decide (reflectIn beta (reflectIn alpha f0) = f)

/-- The finite check that two slice reflections carry `b0` to each backward root. -/
def backwardHit (f : V) : Bool :=
  sliceRoots.any fun alpha =>
    sliceRoots.any fun beta => decide (reflectIn beta (reflectIn alpha b0) = f)

theorem forward_hits_by_two :
    ∀ f ∈ E8Transitions.RestTicks.spacetimeTicks, forwardHit f = true := by
  decide +kernel

theorem backward_hits_by_two :
    ∀ f ∈ backwardRoots, backwardHit f = true := by
  decide +kernel

/-- **One forward orbit.** Every forward tick root is two slice reflections
from `f0`. The two reflections may include a reflection that fixes the root. -/
theorem forward_one_orbit (f : V) (hf : f ∈ E8Transitions.RestTicks.spacetimeTicks) :
    ∃ alpha ∈ sliceRoots, ∃ beta ∈ sliceRoots,
      reflectIn beta (reflectIn alpha f0) = f := by
  have h := List.any_eq_true.mp (forward_hits_by_two f hf)
  obtain ⟨alpha, ha, h2⟩ := h
  rw [List.any_eq_true] at h2
  obtain ⟨beta, hb, h3⟩ := h2
  exact ⟨alpha, ha, beta, hb, of_decide_eq_true h3⟩

/-- **One backward orbit.** Every backward tick root is two slice reflections
from `b0`. -/
theorem backward_one_orbit (f : V) (hf : f ∈ backwardRoots) :
    ∃ alpha ∈ sliceRoots, ∃ beta ∈ sliceRoots,
      reflectIn beta (reflectIn alpha b0) = f := by
  have h := List.any_eq_true.mp (backward_hits_by_two f hf)
  obtain ⟨alpha, ha, h2⟩ := h
  rw [List.any_eq_true] at h2
  obtain ⟨beta, hb, h3⟩ := h2
  exact ⟨alpha, ha, beta, hb, of_decide_eq_true h3⟩

/-! ## The two projection classes of the forward roots -/

open E8Action.ClockRing in
theorem cu_silent : clockReading E8Substrate.ClockPlane.cu = 0 := by decide +kernel

open E8Action.ClockRing in
/-- The reflection in `cu`, a root that the clock does not read, keeps the reading. -/
theorem cu_keeps (z : V) :
    clockReading (z + (-E8Substrate.Lattices.pairing z E8Substrate.ClockPlane.cu) • E8Substrate.ClockPlane.cu) = clockReading z := by
  rw [clockReading_add]
  have h : ∀ n : ℤ, clockReading (n • E8Substrate.ClockPlane.cu) = 0 := fun n => by
    have c := cu_silent
    unfold clockReading at c ⊢
    rw [pair_smul_left, pair_smul_left]
    push_cast at c ⊢
    linear_combination (n : ZMod 43) * c
  rw [h, add_zero]

open E8Action.ClockRing in
/-- **It changes the two projection classes of `ClockRing.plus_split` into each other.** So a weight that keeps the symmetries of the clock is the
same for both, eleven and eleven. -/
theorem classes_swap : ∀ r ∈ rootList, clockReading r = 1 →
    let s := r + (-E8Substrate.Lattices.pairing r E8Substrate.ClockPlane.cu) • E8Substrate.ClockPlane.cu
    s ∈ rootList ∧ E8Substrate.Lattices.pairing s E8Substrate.ClockPlane.cu = -E8Substrate.Lattices.pairing r E8Substrate.ClockPlane.cu := by
  decide +kernel

end ParticleSubstrate.ClockTickWeights
