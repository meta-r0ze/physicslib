import E8Transitions.TickRecord
import E8Transitions.TickSpeeds
import E8Transitions.RestTicks

/-!
# A node that light does not see

Is there something on E8 that uses capacity, and so pulls, but that light does not see? Take light as a message on the spacetime D₄, whose ticks are the links of the field (`E8Action.LinkWorld`).

**There is one such tick.** `stillTick` is one of the two settled ticks that stand still in space.
* `quiet_tick`: it is a forward tick of the least cost, and it does not move in space. A node that takes it stays where it is. It is cold.
* `light_passes`: it is at a right angle to all 24 roots of the spacetime D₄. A message there and a quiet node do not change each other. So no record of the meeting is left on either (`TickRecord.who_records`).
* `only_quiet`: **no other settled tick has this property.** The other still tick, `loud`, overlaps each spacetime tick by `−1` (`loud_seen`).
* `quiet_quiet`: two quiet nodes are in step, so they do not change each other.

**It is not free of matter.** `matter_meets`: it overlaps four of the eight corner ticks and the six fast ticks outside spacetime by `−1`, so it can join with them (`Meeting.fuse_iff`).

| Asked of a dark record | Here |
| --- | --- |
| Uses capacity | One tick for each tick, as each node |
| Light does not see it | On the premise that light is on the spacetime D₄, and that a meeting acts by the reflection in the root (`SplitRecord`) |
| Stays, and is slow | It stands still |
| How much of it there is | Not derived here |
| Leaves matter alone | Yes, if a meeting does not depend on the local frames (`ParticleAction.ChargeMeeting.quiet_passes`) |
| Goes with the sky | **No.** `keeps_place`, `no_sky` |

**It is not the dark matter of a sky.** `keeps_place`: a quiet node never leaves its place, at any tick. `no_phase`: its phase has no slope in the momentum, so it has no speed and no wave can carry it. In a sky that grows by motion there is a further reason, `no_sky`: quiet nodes that follow one law have the rate zero. A record that moves leaves each quiet node behind for good (`PMCosmology.Neighbours.link_ends`). So quiet nodes cannot stay with a galaxy. They would be a still ground that all things pass.

**On the side of the particles** the 16 channels of a generation have one with no hypercharge (`E8Constants.RequirementTable`), the right partner of the neutrino. It is the partner in a light mass, so it does not serve.
-/

noncomputable section
open Matrix
namespace E8Transitions.QuietNode
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Action.ClockRing E8Action.ClockAlignment Space TickSpeeds RestTicks

/-- The other tick that stands still. -/
def loud : V := ![-1, 0, -1, -1, -1, 0, 0, 0]

/-- **It is a tick and stands still.** -/
theorem quiet_tick : RestTicks.stillTick ∈ ticks ∧ place RestTicks.stillTick = 0 ∧ loud ∈ ticks ∧ place loud = 0 ∧ ∀ r ∈ ticks, place r = 0 → r = RestTicks.stillTick ∨ r = loud := by decide +kernel

theorem right_angle : spacetimeRoots.length = 24 ∧ ∀ r ∈ spacetimeRoots, B gram RestTicks.stillTick r = 0 ∧ B gram r RestTicks.stillTick = 0 := by decide +kernel

/-- **Light passes.** Neither changes the other. -/
theorem light_passes : ∀ r ∈ spacetimeRoots, Splitting.flip gram RestTicks.stillTick r = r ∧ Splitting.flip gram r RestTicks.stillTick = RestTicks.stillTick := by
  intro r hr
  obtain ⟨a, b⟩ := right_angle.2 r hr
  constructor <;> simp [Splitting.flip, a, b]

/-- **It is the only one.** -/
theorem only_quiet : ∀ r ∈ ticks, (∀ s ∈ spacetimeTicks, pairing r s = 0) ↔ r = RestTicks.stillTick := by decide +kernel

/-- The other still tick is seen by each spacetime tick. -/
theorem loud_seen : ∀ s ∈ spacetimeTicks, pairing loud s = -1 := by decide +kernel

/-- **Two of them are in step.** -/
theorem quiet_quiet (x y : V) (n : ℕ) : (y + n • RestTicks.stillTick) - (x + n • RestTicks.stillTick) = y - x := by abel

theorem keeps_place (x : V) (n : ℕ) : place (x + n • RestTicks.stillTick) = place x := by
  have h := quiet_tick.2.1
  ext i
  rw [place_add, place_nsmul, h]
  simp

/-- Its phase does not depend on the momentum `k`. -/
theorem no_phase (k : Fin 3 → ℝ) : ∑ i, k i * (place RestTicks.stillTick i : ℝ) = 0 := by rw [quiet_tick.2.1]; simp

/-- **Quiet nodes do not follow a sky.** If the steps of two of them at different places obey one law, its rate is zero. -/
theorem no_sky {x y : V} (ne : point x ≠ point y) {H : ℝ} (law : point RestTicks.stillTick - point RestTicks.stillTick = H • (point x - point y)) : H = 0 := by
  rw [sub_self] at law
  exact (smul_eq_zero.1 law.symm).resolve_right (sub_ne_zero.2 ne)

/-- **What it can join with.** -/
theorem matter_meets : (ticks.filter fun r => pairing RestTicks.stillTick r = -1).length = 10 ∧ (ticks.filter fun r => pairing RestTicks.stillTick r = -1 ∧ far r = 3).length = 4 ∧
    (ticks.filter fun r => pairing RestTicks.stillTick r = -1 ∧ far r = 4).length = 6 := by decide +kernel

end E8Transitions.QuietNode
