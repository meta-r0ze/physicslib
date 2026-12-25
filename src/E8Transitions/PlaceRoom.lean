import E8Transitions.PlaceRule

/-!
# How much a place can hold, and what light needs from the vacuum

`PlaceRule` did not find the capacity of a place. It looked at the words. The place holds **lines**: the eight steps of one internal label in one hand, four forward in time and four back. With both hands these are `16` lines, the channels of `E8Substrate.Channels`.

**A message is a jump from a line to a line.** `jump`: let `r = a + b`. Then `a` goes forward, `a − r = −b` goes back, and both have the same internal part. So a message takes a carrier from a line that goes back to a line that goes forward, by the root `r`. It needs both lines for itself.
* So a place holds **four messages for each hand and eight in all**, for one label. This is Capacity.

**A full place carries no light.** `full_dark`: if the messages of a hand use all its lines, their electric parts add up to zero, however the lines are paired. So a field needs free lines.

**An empty place carries no wave.** A message needs a partner to turn (`PlaceRule`).

**So light needs a place that is neither empty nor full.** Numerical (`tools/place_meetings.py`), all arrangements of the 16 lines:

| Messages in the place | What the meetings keep, of what has a sign |
| --- | --- |
| 0, 1 | All 12 numbers. No partner. The axes of the lattice show |
| **2 to 6** | **The 6 numbers of `E` and `B`, and nothing else** |
| 7, 8 | 9 numbers. No room to turn. The axes show |

**The speed does not depend on the filling.** `own_flow`: for each message the oriented part of its flow of `m` is `r × m`, and that of its flow of `r × m` is `−|r|² m`. This holds for one message, so it holds for each sum of them. The long waves have a quarter of a hop for each tick at each filling, if the parts of the flow that prefer the axes even out.

**What does the vacuum hold?** Not settled. The vacuum cell of the repo has 16 lines, a budget of `π` for each line and tick, and a demand of `171/172` (`E8Constants.BalancedAvailability.vacuum_cell_serves`).
* If one service is one end of a message, a place holds `8 · 171/172 = 7.95` messages. This is too full for light.
* If the budget is the measure, a line is in use for the share `(171/172)/π`, about a third. This is `2.5` messages, and light is possible.

The two readings differ in what a line can hold in one tick. A line that holds one carrier at a time is a premise here.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.PlaceRoom
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickSpeeds Space LinkMessage PlaceRule

/-- **A message is a jump from a line that goes back to one that goes forward**, with the same internal part. -/
theorem jump : ∀ r ∈ lights, ∀ a ∈ splits r, Spinor a → (∀ d ∈ internalRoots, pairing (a - r) d = pairing a d) ∧ pairing a RestTicks.rest = 1 ∧ pairing (a - r) RestTicks.rest = -1 := by decide +kernel

/-- **A full place has no electric part.** The lines of a hand go to the places `c i`. A full pairing `σ` uses each of them once at each end. -/
theorem full_dark {ι : Type*} [Fintype ι] (c : ι → Fin 3 → ℤ) (σ : Equiv.Perm ι) : ∑ i, (c i - c (σ i)) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp σ c, sub_self]

/-- **Each message carries the two totals through each other.** -/
theorem own_flow : ∀ w ∈ words, crossProduct (place w.1) (el w) = mag w ∧ crossProduct (place w.1) (mag w) = -4 • el w ∧ place w.1 ⬝ᵥ place w.1 = 4 := by decide +kernel

/-- So it holds for each number of messages. `n w` is how many there are of the word `w`. -/
theorem flow_sum (n : V × V → ℤ) : (words.map fun w => n w • crossProduct (place w.1) (el w)).sum = (words.map fun w => n w • mag w).sum ∧
    (words.map fun w => n w • crossProduct (place w.1) (mag w)).sum = -4 • (words.map fun w => n w • el w).sum := by
  constructor
  · exact congrArg List.sum (List.map_congr_left fun w hw => by rw [(own_flow w hw).1])
  · rw [List.smul_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun w hw => by rw [(own_flow w hw).2.1, Function.comp_apply, smul_comm])

end E8Transitions.PlaceRoom
