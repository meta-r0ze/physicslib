import E8Transitions.AllAxes

/-!
# The codebook of a link

`E8Action.LinkRecord`: a link needs a finite list of whole messages. Two candidates were a root message and a pair of spinor carriers. **On E8 they are one object.**

Take one of the six ticks of spacetime, `r` (`lights`). It moves along an axis of space. Split it into two roots, `r = a + b`. There are 56 ordered ways (`ways`):

| The two parts | Ways | How far apart they are after one tick |
| --- | --- | --- |
| Two roots of spacetime | 8 | Not a link of space |
| Two vector carriers | 16 | Along the direction of `r` (`vector_along`). Not a link of space |
| **Two spinor carriers** | **32** | **One link of space, at a right angle to `r`** |

`split_iff`: so the parts are the two ends of a link of space exactly if they are spinor carriers. The two internal parts cancel (`neutral`). So the pair has no internal message.

**The codebook.** `four_messages`: for each `r` the offset is one of four links, `±m` and `±m'`, at a right angle to `r` and to each other. Each has 8 splits, one for each internal label. This is the message, and `r` is the direction in which it goes.
* **Two polarizations.** A link read from its other end has the opposite sign. `two_states`: so an amplitude on the four messages has two free numbers. These are the two transverse waves.
* A single root cannot do this. `r` alone has no sideways direction, and `m` alone does not count a tick (`alone`).

**An update that takes whole messages to whole messages.** Each end goes its own way. Then the two ends exchange their steps in space: the reflection in the message `m`. It keeps the sum and the internal parts (`exchange`).
* `goes`: after `2n` ticks both ends are at one place, `n` steps `r` further. One tick later they are the two ends of the link `m`. **So the pair stays together, keeps its message and moves at a right angle to it.**
* `parts_go`: with no exchange the two ends are `n` links apart after `n` ticks.
* `only_two`: if each end keeps its internal part and the sum stays `r`, there is nothing else that they can do: pass or exchange. **So if the update is the same at each tick and the two ends stay near, they exchange at each tick.**

| Pillar | For a channel | Here |
| --- | --- | --- |
| Capacity | Channel capacity | Four messages for each direction, two bits |
| Map | Codebook | The offset of the two ends |
| Protocol | Framing | Both ends read one link, with opposite signs |
| Governor | Power limit | The two ends are never more than one link apart |
| Toll | Overhead | Two parts cost one minimum more than `r` (`price`) |
| Margin | Link margin | Two messages differ by two minima or more (`margin`) |

**Not derived.**
* That the two ends stay near. If they do, the exchange follows. It is the known meeting rule, but between two ends that are one link apart.
* The speed. Each end goes half a hop along the axis for each tick (`half`), and the sum of the two goes one hop. The fermion of `E8Action.ForwardStep` goes `1/√3` of a hop. 
* The mixing. Only six directions occur here, so a wave in another direction needs a mixing of them at a site. Numerical (`tools/link_message_cone.py`): six directions with two polarizations are 12 states. **If the mixing keeps the sum of the messages and the sum of `r × m`, and is the same for all directions, then long waves are those of light**: two transverse waves with one speed in all directions, half a step for each tick, and two patterns that stand still. The mixing is an assumption.
* The clock of the two ends. Together they count one tick, so they never count the same (`one_tick`).
* The label. Light has no internal label, and here there are 8 to choose from.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.LinkMessage
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space Opening

/-- The ticks of spacetime. -/
def lights : List V := spacetimeRoots.filter fun r => clockReading r = 1

/-- The links of space at a right angle to `r`. -/
def messages (r : V) : List V := sliceRoots.filter fun m => pairing m r = 0

/-- The first part of each split of `r` into two roots. -/
def splits (r : V) : List V := rootList.filter fun a => pairing a r = 1

def Spinor (a : V) : Prop := glueKey a = (1, 0) ∨ glueKey a = (1, 1)
instance (a : V) : Decidable (Spinor a) := inferInstanceAs (Decidable (_ ∨ _))

/-- `m` is the offset of the two parts after one tick. -/
def Ends (r a m : V) : Prop := place a - place (r - a) = place m
instance (r a m : V) : Decidable (Ends r a m) := inferInstanceAs (Decidable (_ = _))

theorem lights_six : lights.length = 6 ∧ ∀ r ∈ lights, r ∈ ticks := by decide +kernel

theorem ways : ∀ r ∈ lights, (splits r).length = 56 ∧ (∀ a ∈ splits r, r - a ∈ rootList) ∧ ((splits r).filter fun a => glueKey a = 0).length = 8 ∧
    ((splits r).filter fun a => glueKey a = (0, 1)).length = 16 ∧ ((splits r).filter fun a => Spinor a).length = 32 := by decide +kernel

/-- The parts of two vector carriers are apart along `r` itself. -/
theorem vector_along : ∀ r ∈ lights, ∀ a ∈ splits r, glueKey a = (0, 1) → place a - place (r - a) = place r ∨ place a - place (r - a) = -place r := by decide +kernel

/-- **The parts are the ends of a link of space exactly if they are spinor carriers.** -/
theorem split_iff : ∀ r ∈ lights, ∀ a ∈ splits r, (∃ m ∈ sliceRoots, Ends r a m) ↔ Spinor a := by decide +kernel

/-- The link is at a right angle to the direction. -/
theorem sideways : ∀ r ∈ lights, ∀ a ∈ splits r, ∀ m ∈ sliceRoots, Ends r a m → m ∈ messages r ∧ place m ⬝ᵥ place r = 0 := by decide +kernel

/-- The internal parts cancel. -/
theorem neutral : ∀ r ∈ lights, ∀ d ∈ internalRoots, ∀ a : V, pairing a d + pairing (r - a) d = 0 := by
  intro r hr d hd a
  have h : pairing r d = 0 := by revert r d; decide +kernel
  rw [← pair_add_left, add_sub_cancel, h]

/-- **Four messages, 8 splits for each.** -/
theorem four_messages : ∀ r ∈ lights, (messages r).length = 4 ∧ (∀ m ∈ messages r, -m ∈ messages r ∧ ((splits r).filter fun a => Ends r a m).length = 8) := by decide +kernel

/-- **Margin.** Two messages differ by at least two minima. -/
theorem margin : ∀ r ∈ lights, ∀ m ∈ messages r, ∀ n ∈ messages r, m ≠ n → 4 ≤ pairing (m - n) (m - n) := by decide +kernel

/-- **Two free numbers.** An amplitude that changes sign with the direction of reading is fixed by two messages. -/
theorem two_messages : ∀ r ∈ lights, ∃ m ∈ messages r, ∃ n ∈ messages r, pairing m n = 0 ∧ ∀ x ∈ messages r, x = m ∨ x = -m ∨ x = n ∨ x = -n := by decide +kernel

theorem two_states {r : V} (hr : r ∈ lights) : ∃ m ∈ messages r, ∃ n ∈ messages r, pairing m n = 0 ∧ ∀ f g : V → ℂ, (∀ x, f (-x) = -f x) → (∀ x, g (-x) = -g x) → f m = g m → f n = g n → ∀ x ∈ messages r, f x = g x := by
  obtain ⟨m, hm, n, hn, o, h⟩ := two_messages r hr
  refine ⟨m, hm, n, hn, o, fun f g hf hg a b x hx => ?_⟩
  rcases h x hx with rfl | rfl | rfl | rfl
  · exact a
  · rw [hf, hg, a]
  · exact b
  · rw [hf, hg, b]

/-- A message alone counts no tick. -/
theorem alone : ∀ r ∈ lights, ∀ m ∈ messages r, pairing m count = 0 ∧ clockReading m = 0 := by decide +kernel

/-- Two roots cost one minimum more than their sum. -/
theorem price : ∀ r ∈ lights, ∀ a ∈ splits r, pairing a a + pairing (r - a) (r - a) = pairing r r + 2 := by decide +kernel

/-- **The two ends share one tick.** Their counts differ. -/
theorem one_tick : ∀ r ∈ lights, ∀ a ∈ splits r, pairing a count + pairing (r - a) count = 1 ∧ pairing a count ≠ pairing (r - a) count := by decide +kernel

/-- Each end goes half as far along the axis as `r`. The place counts half hops, so `r` goes two. -/
theorem half : ∀ r ∈ lights, ∀ a ∈ splits r, Spinor a → 2 * (place a ⬝ᵥ place r) = place r ⬝ᵥ place r := by decide +kernel

/-! ## The exchange -/

/-- **The exchange.** The reflection in the message gives each end the step in space of the other. It keeps the sum and the internal part. -/
theorem exchange : ∀ r ∈ lights, ∀ a ∈ splits r, ∀ m ∈ messages r, Ends r a m → place (mirror m a) = place (r - a) ∧ place (mirror m (r - a)) = place a ∧
    mirror m a + mirror m (r - a) = r ∧ mirror m (mirror m a) = a ∧ mirror m (mirror m (r - a)) = r - a ∧ ∀ d ∈ internalRoots, pairing (mirror m a) d = pairing a d := by decide +kernel

/-- **Pass or exchange.** An end keeps its internal part, and the two steps still add up to `r`. Then its new step is the old one or the exchanged one. -/
theorem only_two : ∀ r ∈ lights, ∀ a ∈ splits r, ∀ m ∈ messages r, Ends r a m → ∀ b ∈ splits r, (∀ d ∈ internalRoots, pairing b d = pairing a d) → b = a ∨ b = mirror m a := by decide +kernel

/-- Two places and two steps. -/
abbrev Pair := ((Fin 3 → ℤ) × V) × ((Fin 3 → ℤ) × V)

/-- One tick: each end goes its own way, then they exchange across `m`. -/
def tick (m : V) (s : Pair) : Pair := ((s.1.1 + place s.1.2, mirror m s.1.2), (s.2.1 + place s.2.2, mirror m s.2.2))

variable {r a m : V} (hr : r ∈ lights) (ha : a ∈ splits r) (hm : m ∈ messages r) (h : Ends r a m) (x : Fin 3 → ℤ)
include hr ha hm h

theorem two_ticks : tick m (tick m ((x, a), (x, r - a))) = ((x + place r, a), (x + place r, r - a)) := by
  obtain ⟨e1, e2, -, e4, e5, -⟩ := exchange r hr a ha m hm h
  have s : place a + place (r - a) = place r := by
    funext i
    simp only [place, Pi.add_apply]
    rw [← pair_add_left, add_sub_cancel]
  simp only [tick, e1, e2, e4, e5, add_assoc, s]
  rw [add_comm (place (r - a)), s]

/-- **The pair goes along `r` and keeps its message.** -/
theorem goes (n : ℕ) : (tick m)^[2 * n] ((x, a), (x, r - a)) = ((x + n • place r, a), (x + n • place r, r - a)) ∧
    ((tick m)^[2 * n + 1] ((x, a), (x, r - a))).1.1 - ((tick m)^[2 * n + 1] ((x, a), (x, r - a))).2.1 = place m := by
  have e : (tick m)^[2 * n] ((x, a), (x, r - a)) = ((x + n • place r, a), (x + n • place r, r - a)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply, ih]
                   change tick m (tick m _) = _
                   rw [two_ticks hr ha hm h, add_assoc, ← succ_nsmul]
  refine ⟨e, ?_⟩
  rw [Function.iterate_succ_apply', e]
  simp only [tick, add_sub_add_left_eq_sub]
  exact h

omit hr ha hm in
/-- **With no exchange the two ends part.** -/
theorem parts_go (n : ℕ) : (x + n • place a) - (x + n • place (r - a)) = n • place m := by
  rw [add_sub_add_left_eq_sub, ← nsmul_sub, h]

end E8Transitions.LinkMessage
