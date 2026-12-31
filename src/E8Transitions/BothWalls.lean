import E8Transitions.ThreeStrengths
import E8Constants.CarrierActions
import E8Action.D4Gauge

/-!
# Does E8 swap the two signs on the right wall too?

`ThreeStrengths`: of the three strengths the third does not fit, and it would if the two signs on an axis were swapped on both walls for a part of the way. Here E8 is asked.

**What the roots do.** A carrier is one axis with a sign, on each of the two walls.
* `colour_one`: one root takes a carrier to another axis.
* `not_one`: **no root swaps the sign.** `two`: two roots do, one after the other, and there are six ways, each over a carrier of another axis.
* The carriers of the two walls are the same list, and the roots know no wall. **So E8 allows the swap on the right wall just as on the left one.**

**What picks the left wall is the reference, and no root.** The swap is there because the reference has to be repaired, and the reference is on one wall. The least change that moves it leaves the other wall alone (`left_only`, from `E8Constants.CarrierActions.weak_chiral`).

**So the right swap is allowed and not asked for.** And if it were there, nothing here would end it: the reference is what gives the left swap its price (`E8Constants.LinkMass`), and it does not sit on the right wall. **The lead of `ThreeStrengths` has no reason in E8 or in PM, and it is dropped.** The third strength stays open.

**Where else to look.** The left turn and colour are swaps, and each has a whole count of states by itself. The rest is no swap. It is what is left of the charge, and it was taken to be read by the same count. So ask how a turn that swaps nothing is read.
-/

noncomputable section
namespace E8Transitions.BothWalls
open Finset E8Action.D4Gauge E8Constants CarrierActions CarrierRepresentation

/-- The carrier on the axis `i` with a sign. -/
def carrier (i : Fin 4) (s : Bool) : Fin 4 → ℤ := fun j => if j = i then (if s then 1 else -1) else 0

/-- **One root to another axis**, for each pair of signs. -/
theorem colour_one : ∀ i j : Fin 4, i ≠ j → ∀ s t, ∃ r ∈ roots, carrier i s + vec r = carrier j t := by decide +kernel

/-- **No root swaps the sign.** -/
theorem not_one : ∀ i : Fin 4, ∀ s, ∀ r ∈ roots, carrier i s + vec r ≠ carrier i (!s) := by decide +kernel

/-- **Two roots do, in six ways**, and each way goes over a carrier of another axis. -/
theorem two (i : Fin 4) (s : Bool) : (univ.filter fun p : Fin 4 × Bool => p.1 ≠ i).card = 6 ∧
    ∀ j t, j ≠ i → ∃ r ∈ roots, ∃ r' ∈ roots, carrier i s + vec r = carrier j t ∧ carrier j t + vec r' = carrier i (!s) := by
  refine ⟨by revert i; decide, fun j t h => ?_⟩
  obtain ⟨r, a, b⟩ := colour_one i j h.symm s t
  obtain ⟨r', c, d⟩ := colour_one j i h t (!s)
  exact ⟨r, a, r', c, b, d⟩

/-- **The least change that moves the reference leaves the right wall alone.** -/
theorem left_only (a b : Bool) (moves : ∃ v : V, sectorSign a b (Sum.inl v) ≠ Sum.inl v) (least : (univ.filter fun p => sectorSign a b p ≠ p).card = weakSupport.card) (v : V) :
    sectorSign a b (Sum.inr v) = Sum.inr v := by
  rw [(weak_chiral a b moves).2 least]; rfl

end E8Transitions.BothWalls
