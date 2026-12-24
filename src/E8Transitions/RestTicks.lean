import E8Transitions.TickRecord

/-!
# A node at rest is at the tipping point

Six of the forward ticks lie in spacetime. No symmetry that keeps the clock prefers one of them
(`ParticleSubstrate.ClockTickWeights.forward_one_orbit`).

* `every_tick_hops`: each of them also moves in space. So one tick is never rest.
* `overlaps`: of the six, one is the tick itself, four are one minimum out of step with it, and one is at a right angle to it.
* `rest_ways`: a tick and the one at a right angle to it go to opposite sides. Together they are always the same step `rest`. It has no
  part in space. There are three such pairs, one for each axis.
* `rest_tips`: `rest` costs twice the least cost. So a node that stays where it is has, every two ticks, a free split into two nodes that
  go to opposite sides.

**Is that growth?** Without a record it is not (`TickRecord`). Neighbours that can record are common: four ticks of six.
* `record_unpaid`: but a record costs one minimum more than the node and its neighbour have together. A node at rest has nothing over, since
  its split is exactly free. So nobody pays, and nothing grows, unless a message above the tipping point is near
  (`Threshold.releases_minimum`).

In PM's terms a neighbour out of step is a Protocol matter (`Pillars.decoherence`, `protocol_coheres`). What stops growth is the price of
the record, which is a Toll.
-/

noncomputable section
open Matrix
namespace E8Transitions.RestTicks
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing E8Action.ClockAlignment
  TickCount TickRecord SplitRecord

/-- The six forward ticks in spacetime. -/
def spacetimeTicks : List V := clockAxisRoots.filter fun r => clockReading r = 1

theorem six : spacetimeTicks.length = 6 ∧ ∀ r ∈ spacetimeTicks, r ∈ rootList ∧ clockReading r = 1 := by decide +kernel

/-- The step of a node that stays where it is. -/
def rest : V := ![2, 1, 2, 2, 1, 0, 0, 0]

/-- **Every spacetime tick moves in space.** -/
theorem every_tick_hops : ∀ r ∈ spacetimeTicks, ∃ d ∈ sliceRoots, pairing r d ≠ 0 := by decide +kernel

/-- **One in step, four one minimum out of step, one at a right angle.** -/
theorem overlaps : ∀ r ∈ spacetimeTicks,
    (spacetimeTicks.filter fun p => pairing p r = 2) = [r] ∧
    (spacetimeTicks.filter fun p => pairing p r = 1).length = 4 ∧
    (spacetimeTicks.filter fun p => pairing p r = 0).length = 1 := by decide +kernel

/-- **Two opposite ticks are rest**, whichever axis they use. -/
theorem rest_ways : ∀ r ∈ spacetimeTicks, ∀ s ∈ spacetimeTicks, pairing r s = 0 ↔ r + s = rest := by decide +kernel

/-- `rest` has no part in space, and it takes two ticks. -/
theorem rest_still : (∀ d ∈ sliceRoots, pairing rest d = 0) ∧ pairing rest count = 2 ∧ clockReading rest = 2 := by decide +kernel

/-- **Rest is at the tipping point.** -/
theorem rest_tips : pairing rest rest = 4 ∧ Nat.card {c // Half gram rest c} = 14 :=
  ⟨by decide +kernel, halves_card hyp_gram (by decide +kernel : B gram rest rest = 4)⟩

/-- **Nobody pays for the record.** A node at rest splits into `r` and `s` for exactly its own cost. A neighbour `p` that records `r` then
costs one minimum more than it had. -/
theorem record_unpaid {p r s : V} (hr : r ∈ spacetimeTicks) (hs : s ∈ spacetimeTicks) (hp : Tick p)
    (h : B gram p r = 1) :
    pairing r r + pairing s s + (pairing (p - r) (p - r) + pairing r r) = pairing rest rest + pairing p p + 2 := by
  have tr := six.2 r hr
  have ts := six.2 s hs
  rw [(the_record hp tr h).2.1, rootList_roots r tr.1, rootList_roots s ts.1, rootList_roots p hp.1, rest_tips.1]
  norm_num

end E8Transitions.RestTicks
