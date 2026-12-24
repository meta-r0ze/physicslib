import E8Transitions.TickRecord

/-!
# A node at rest is at the tipping point

Six of the forward ticks lie in spacetime. No symmetry that keeps the clock prefers one of them
(`ParticleSubstrate.ClockTickWeights.forward_one_orbit`).

* `every_tick_hops`: each of them also moves in space. This fails outside the six (`internal_still_tick`).
* `overlaps`: of the six, one is the tick itself, four are one minimum out of step with it, and one is at a right angle to it.
* `rest_ways`: a tick and the one at a right angle to it go to opposite sides. Together they are always the same step `rest`. It has no
  part in space. There are three such pairs, one for each axis.
* `rest_tips`: `rest` costs twice the least cost. So a node that stays where it is has, every two ticks, a free split into two nodes that
  go to opposite sides.

`record_unpaid` counts one isolated copy. `pool_short` excludes even pooled payment
from rest alone. `wide_funds` exhibits a balanced alternative with additional forward
inputs. Neither determines the available inputs of the vacuum.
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

/-- **Isolated shortfall.** A node at rest splits into `r` and `s` for exactly its own cost. A neighbour `p` that records `r` then
costs one minimum more than it had. -/
theorem record_unpaid {p r s : V} (hr : r ∈ spacetimeTicks) (hs : s ∈ spacetimeTicks) (hp : Tick p)
    (h : B gram p r = 1) :
    pairing r r + pairing s s + (pairing (p - r) (p - r) + pairing r r) = pairing rest rest + pairing p p + 2 := by
  have tr := six.2 r hr
  have ts := six.2 s hs
  rw [(the_record hp tr h).2.1, rootList_roots r tr.1, rootList_roots s ts.1, rootList_roots p hp.1, rest_tips.1]
  norm_num

/-- Each message costs at least its projection against rest. The two exceptional
points are the endpoints of the diameter from zero to rest. -/
theorem rest_bound (x : V) : pairing x rest ≤ pairing x x := by
  by_cases h : x = 0
  · subst x
    simp [pairing]
  by_cases e : x = rest
  · exact le_of_eq (by rw [e])
  have a := Splitting.least hyp_gram h
  have b := Splitting.least hyp_gram (sub_ne_zero.mpr e)
  rw [Q_sub hyp_gram] at b
  have c : B gram rest rest = 4 := rest_tips.1
  change B gram x rest ≤ B gram x x
  omega

/-- A closed pool of rest packets cannot fund the silent residue of a copy
of a spacetime tick. The other outputs may be arbitrary lattice vectors. -/
theorem pool_short {ι : Type*} (s : Finset ι) (out : ι → V) (n : ℕ)
    {p r : V} (hp : Tick p) (hr : r ∈ spacetimeTicks) (h : B gram p r = 1)
    (balance : (p - r) + ∑ i ∈ s, out i = (n : ℤ) • rest) :
    4 * (n : ℤ) + 2 ≤ pairing (p - r) (p - r) + ∑ i ∈ s, pairing (out i) (out i) := by
  have e : ∀ x ∈ spacetimeTicks, pairing x rest = 2 := by decide +kernel
  have b := congrArg (fun x => pairing x rest) balance
  have sc : pairing ((n : ℤ) • rest) rest = (n : ℤ) * 4 := by
    change B gram _ _ = _
    rw [B_smul_left, show B gram rest rest = 4 from rest_tips.1]
  have sm : pairing (∑ i ∈ s, out i) rest = ∑ i ∈ s, pairing (out i) rest := by
    simp only [pairing, sum_dotProduct]
  change pairing _ _ = pairing _ _ at b
  rw [pair_add_left, sub_eq_add_neg, pair_add_left, pair_neg_left, e r hr, sc, sm] at b
  have lo := Finset.sum_le_sum (s := s) (fun i _ => rest_bound (out i))
  have hi := rest_bound p
  rw [rootList_roots p hp.1] at hi
  rw [(the_record hp (six.2 r hr) h).2.1]
  omega

/-- Zero spatial projection alone permits even a single forward tick. -/
theorem internal_still_tick : ∃ x ∈ internalRoots, Tick x ∧
    ∀ d ∈ sliceRoots, pairing x d = 0 := by
  refine ⟨![0,0,-1,-1,-1,0,0,0], ?_⟩
  unfold Tick
  decide +kernel

/-- A wide fusion can fund an odd probe in one joint balance. The fused
minimum carries two ticks. This is kinematics only, with no gate asserted. -/
theorem wide_funds : ∃ r s p a b : V,
    r ∈ spacetimeTicks ∧ s ∈ spacetimeTicks ∧ r + s = rest ∧
    Tick p ∧ Tick a ∧ Tick b ∧ pairing p rest = 1 ∧ pairing p r = 1 ∧
    meet gram r s p = p - r ∧ pairing (p-r) count = 0 ∧
    (∀ d ∈ sliceRoots, pairing (a+b) d = 0) ∧
    pairing a b = -1 ∧ pairing (a+b) count = 2 ∧ pairing (a+b) (a+b) = 2 ∧
    rest + p + a + b = r + s + (p-r) + r + (a+b) ∧
    pairing rest rest + pairing p p + pairing a a + pairing b b =
      pairing r r + pairing s s + pairing (p-r) (p-r) + pairing r r + pairing (a+b) (a+b) := by
  refine ⟨![0,-1,-1,-2,-2,-2,-1,0], ![2,2,3,4,3,2,1,0],
    ![-1,-2,-3,-4,-3,-3,-2,-1], ![-1,-1,-1,-2,-2,-2,-2,-1],
    ![2,2,3,4,3,2,2,1], ?_⟩
  unfold Tick
  decide +kernel

/-- Equal amplitudes on all halves populate a backwards end at rest. -/
theorem fair_backwards {ψ : V → ℂ} (fair : Split.Fair gram rest ψ)
    (live : ∃ a, Half gram rest a ∧ ψ a ≠ 0) :
    ∃ c, Half gram rest c ∧ pairing c count = -1 ∧ ψ c ≠ 0 := by
  obtain ⟨a, ha, h⟩ := live
  let c : V := ![1,0,1,0,0,0,0,0]
  have hc : Half gram rest c := by unfold Half; decide +kernel
  exact ⟨c, hc, by decide +kernel, (Split.even_split hyp_gram rest_tips.1 fair hc ha).symm ▸ h⟩

end E8Transitions.RestTicks
