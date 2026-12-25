import E8Transitions.LinkMessage
import Mathlib.LinearAlgebra.CrossProduct

/-!
# What the ends of a message do when they meet

`LinkMessage`: a message is a tick `r = a + b` split into two spinor carriers, and `m = a − b` is the link between them. Three questions.

**1. Which totals does a meeting keep?** The simplest meeting of two messages is a change of partners: `a₁b₁, a₂b₂` becomes `a₁b₂, a₂b₁`. No carrier changes its step.
* `sum_kept`: the sum of `r` and **the sum of `m` are kept, for nothing**. The sum of `m` is what `tools/link_message_cone.py` calls the electric field.
* `turns`: this can turn two messages that meet head-on into another direction.
* `area`: the second total, `r × m`, is minus twice the area `a × b` of the pair. `area_change`: a change of partners does not always keep it, and the meeting of `turns` does not. **So this rule gives the first total and not the second.**
* What selects the second one: numerical, `tools/link_message_cone.py`. Of all real mixings that serve all directions alike and give back the start when used twice, only the one that keeps both has moving long waves with one speed in all directions. So it follows from "no preferred direction", for waves. `PlaceRule.reversed` and `label` give the reason from Map: without the second total a place cannot tell a message from the same one that goes the opposite way.
* `other_hand`: that mixing leaves nothing of a message in its own hand. The messages of one hand are those with ends of one spinor class (`one_hand`). **So at each mixing light goes from left pairs to right pairs and back.**

**2. What keeps the two ends together? The cost.** `apart_costs`: together the two ends cost one minimum, as one step `r`. Read as two records they cost two. **So if the cost is kept, they cannot part unless one more minimum comes in.** Then they part as a carrier and one with the opposite internal part. With `LinkMessage.only_two` they exchange at each tick.

**3. How does a charge meet a message?**
* `no_lone`: a spinor carrier that goes forward cannot give off a message and still go forward. So a free charge does not send light.
* `takes_place`: a carrier with the same internal part can take the place of an end. The sum stays, nothing is paid, and the message goes on with another direction or another link. Besides the end itself there are three forward carriers of this kind. **Two change the message**, and with the third there is none (`three_others`, `beside_alike`). So light is scattered by charges.
* **The label.** This works only for a carrier with the internal part of an end. A message with one label passes all other matter. So light that all charges see is a sum over the labels, with an equal part for each if no label is preferred. That is a reading, and its weight is not derived here.

**Premises:** those of `LinkMessage`, that the cost is kept, and that two ends that are apart are billed one by one.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.LinkMeeting
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space LinkMessage

/-! ## The totals -/

/-- **The first two totals are kept by a change of partners.** -/
theorem sum_kept (a₁ b₁ a₂ b₂ : V) : (a₁ + b₁) + (a₂ + b₂) = (a₁ + b₂) + (a₂ + b₁) ∧ (a₁ - b₁) + (a₂ - b₂) = (a₁ - b₂) + (a₂ - b₁) := by constructor <;> abel

/-- Two messages that meet head-on: the ticks, and the first part of each. -/
def r₀ : V := ![0, -1, -1, -2, -2, -2, -2, -1]
def s₀ : V := ![2, 2, 3, 4, 3, 2, 2, 1]
def a₀ : V := ![-1, -3, -3, -5, -4, -3, -2, -1]
def c₀ : V := ![1, 0, 1, 1, 1, 1, 1, 0]

/-- **It can turn two messages that meet head-on.** The last part is what `area_change` needs: this meeting does not keep the area. -/
theorem turns : r₀ ∈ lights ∧ s₀ ∈ lights ∧ place s₀ = -place r₀ ∧ a₀ ∈ splits r₀ ∧ c₀ ∈ splits s₀ ∧ Spinor a₀ ∧ Spinor c₀ ∧ a₀ + (s₀ - c₀) ∈ lights ∧ c₀ + (r₀ - a₀) ∈ lights ∧
    place (a₀ + (s₀ - c₀)) ≠ place r₀ ∧ place (a₀ + (s₀ - c₀)) ≠ place s₀ ∧ crossProduct (place a₀ - place c₀) (place (r₀ - a₀) - place (s₀ - c₀)) ≠ 0 := by decide +kernel

/-- **The second total is the area of the pair.** -/
theorem area (a b : Fin 3 → ℤ) : crossProduct (a + b) (a - b) = -2 • crossProduct a b := by
  simp only [cross_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- What a change of partners does to it. -/
theorem area_change (a₁ b₁ a₂ b₂ : Fin 3 → ℤ) : (crossProduct a₁ b₁ + crossProduct a₂ b₂) - (crossProduct a₁ b₂ + crossProduct a₂ b₁) = crossProduct (a₁ - a₂) (b₁ - b₂) := by
  simp only [cross_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The hand of a message: the sign of the corner to which its first end goes, seen with the direction of time. -/
def hand (r m : V) : ℤ := ((place r 0 + place m 0) / 2) * ((place r 1 + place m 1) / 2) * ((place r 2 + place m 2) / 2)

theorem one_hand : ∀ r ∈ lights, ∀ a ∈ splits r, ∀ m ∈ messages r, Ends r a m → hand r m = if glueKey a = (1, 1) then 1 else -1 := by decide +kernel

/-- **To the other hand.** The part that keeps both sums has the entry `(m·n + (r × m)·(s × n)/4)/4` between two messages, with `|r| = 2`. Between two messages of one hand it is zero, unless they are one message. The mixing is twice this part less one, and its entry for a message with itself is then zero too. -/
theorem other_hand : ∀ r ∈ lights, ∀ m ∈ messages r, ∀ s ∈ lights, ∀ n ∈ messages s, hand r m = hand s n → (s = r ∧ (n = m ∨ n = -m)) ∨
    4 * (place m ⬝ᵥ place n) + crossProduct (place r) (place m) ⬝ᵥ crossProduct (place s) (place n) = 0 := by decide +kernel

/-! ## The cost -/

/-- **Together one minimum, apart two.** -/
theorem apart_costs : ∀ r ∈ lights, ∀ a ∈ splits r, pairing r r = 2 ∧ pairing a a + pairing (r - a) (r - a) = 4 := by decide +kernel

/-- **With the cost kept they do not part.** `extra` is what comes in from outside. -/
theorem no_parting {r a : V} (hr : r ∈ lights) (ha : a ∈ splits r) {extra : ℤ} (kept : pairing r r + extra = pairing a a + pairing (r - a) (r - a)) : extra = 2 := by
  obtain ⟨h, k⟩ := apart_costs r hr a ha
  omega

/-! ## A charge -/

/-- **A lone carrier cannot give off a message and go on forward.** `RestTicks.rest` reads the direction of time. What is left is a root exactly if `pairing a r = 1`. -/
theorem no_lone : ∀ r ∈ lights, ∀ a ∈ rootList, pairing a r = 1 → Spinor a → pairing (a - r) RestTicks.rest < 0 := by decide +kernel

/-- The links of space that take the carrier `b` to another one. A link has no internal part, so the new carrier has that of `b`. -/
def beside (b : V) : List V := sliceRoots.filter fun d => pairing b d = -1

/-- **A carrier takes the place of an end.** Three others have its internal part and go forward as it does. Two of them change the message, and with the third there is none. -/
theorem three_others : ∀ r ∈ lights, ∀ a ∈ splits r, Spinor a → (beside (r - a)).length = 3 ∧ ((beside (r - a)).filter fun d => r + d ∈ lights).length = 2 := by decide +kernel

theorem beside_alike : (∀ d ∈ sliceRoots, pairing d RestTicks.rest = 0 ∧ ∀ i ∈ internalRoots, pairing d i = 0) ∧ ∀ b ∈ rootList, ∀ d ∈ beside b, pairing (b + d) (b + d) = 2 := by decide +kernel

/-- The charge that is set free is the old end, and nothing is lost. -/
theorem takes_place (r a c : V) : r + c = (a + c) + (r - a) := by abel

end E8Transitions.LinkMeeting
