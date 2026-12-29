import E8Action.Link.LinkRate

/-!
# The six pillars of a link

A link sends a message from one node to the next. So its pillars are those of a channel in information theory (*Persistence Mechanics*, "Architecture of persistence": channel capacity, codebook, framing, power limit, overhead, link margin). The best link rule in the repo is `LinkRate`: a phase and a rate, both real numbers.

| Pillar | For a channel | What a link must have | `LinkRate` |
| --- | --- | --- | --- |
| Capacity | Channel capacity | A finite number of states for each tick | **Missing.** A real number has no limit |
| Map | Codebook | A list of messages that the two ends share | **Missing.** The rate is supplied, no record is known |
| Protocol | Framing | The same result in each local frame | Has it: `LinkRate.step_frame` |
| Governor | Power limit | Feedback that does not run away | Has it only for a price `g < 1/2`: `top_runs` |
| Toll | Overhead | A price for each use | Supplied: `g` |
| Margin | Link margin | Two messages differ by a least amount | **Missing.** Two rates can be as near as you like |

**This table is for a phase and a rate that are real numbers. `LinkPillars` has the table for the link of the pulse, and it is the one to read first. In `WholeRate` the three gaps are closed for the older step:** the partner of the phase is a whole number of units.

**Capacity, Map and Margin are one gap here: the link has no codebook.** E8 has one to offer: messages are whole steps of the lattice, two of them differ by at least one minimum, and a finite cost allows a finite number.

**With this codebook the rule with a rate is dead.** `whole_price`: if whole messages stay whole, the price `g` is a whole number. `no_whole_rule`: so either `g = 0`, and the links do not act on one another, or a field runs away. **Codebook and Governor exclude each other for this rule, at each price.**

So the update of a link is not a rule that adds a small part of the triangle cost to a rate. It must take whole messages to whole messages with no small factor. Meetings on E8 already do so: a reflection moves a message by a whole number of steps. This is a direction to try and not a derivation. The rule of light has the small price `1/3`. It gets its codebook in another way (`WholeRate`): the state is an amplitude on whole numbers, one for each link.

**Premises:** the slice, and that the record on a link is made of whole units.
-/

noncomputable section
namespace E8Action.LinkRecord
open LinkRate

/-- A field of whole messages. A link read from its other end has the opposite sign. -/
def Whole (θ : Place → Place → ℝ) : Prop := (∀ x r, ∃ n : ℤ, θ x r = n) ∧ ∀ x r, θ (x + r) (-r) = -θ x r

/-- The rule keeps whole messages whole. -/
def Keeps (g : ℝ) : Prop := ∀ θ, Whole θ → ∀ x, ∀ r ∈ slice, ∃ n : ℤ, g * cost θ x r = n

def p : Place := ![1, 1, 0]
def q : Place := ![1, 0, 1]

/-- One message on one link, from the origin along `q`. -/
def one (x r : Place) : ℝ := (if x = 0 ∧ r = q then 1 else 0) - if x = q ∧ r = -q then 1 else 0

theorem one_whole : Whole one := by
  refine ⟨fun x r => ⟨(if x = 0 ∧ r = q then 1 else 0) - if x = q ∧ r = -q then 1 else 0, by simp [one]⟩, fun x r => ?_⟩
  have a : (x + r = 0 ∧ -r = q) ↔ (x = q ∧ r = -q) :=
    ⟨fun ⟨h, k⟩ => by have e : r = -q := by rw [← k, neg_neg]
                      exact ⟨by rw [e, add_neg_eq_zero] at h; exact h, e⟩, fun ⟨h, k⟩ => by simp [h, k]⟩
  have b : (x + r = q ∧ -r = -q) ↔ (x = 0 ∧ r = q) :=
    ⟨fun ⟨h, k⟩ => by have e : r = q := neg_inj.1 k
                      exact ⟨by rw [e] at h; simpa using h, e⟩, fun ⟨h, k⟩ => by simp [h, k]⟩
  simp only [one, a, b]
  ring

/-- The message costs one unit on the link beside it. -/
theorem one_cost : cost one 0 p = -1 := by
  have n : near p = [![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1]] := by decide +kernel
  have f : ∀ b ∈ near p, ((if (0 : Place) = 0 ∧ p = q then (1 : ℤ) else 0) - if (0 : Place) = q ∧ p = -q then 1 else 0) + ((if 0 + p = 0 ∧ b - p = q then 1 else 0) - if 0 + p = q ∧ b - p = -q then 1 else 0)
      - ((if (0 : Place) = 0 ∧ b = q then 1 else 0) - if (0 : Place) = q ∧ b = -q then 1 else 0) = if b = q then -1 else 0 := by decide +kernel
  have g : ∀ b ∈ near p, one 0 p + one (0 + p) (b - p) - one 0 b = ((if b = q then -1 else 0 : ℤ) : ℝ) := fun b hb => by rw [← f b hb]; simp only [one]; push_cast; ring
  rw [cost, List.map_congr_left g, n]
  simp [q]

/-- **Whole messages need a whole price.** -/
theorem whole_price {g : ℝ} (h : Keeps g) : ∃ n : ℤ, g = n := by
  obtain ⟨n, e⟩ := h one one_whole 0 p (by decide +kernel)
  rw [one_cost] at e
  exact ⟨-n, by push_cast; linarith⟩

/-- **No price has both a codebook and a Governor.** The links do not act on one another, or a field runs away. -/
theorem no_whole_rule {g : ℝ} (h0 : 0 ≤ g) (h : Keeps g) : g = 0 ∨ ((Moves g fun n _ r => (run g n).1 * top r) ∧ ∀ n : ℕ, (n : ℝ) ≤ |(run g n).1|) := by
  obtain ⟨n, e⟩ := whole_price h
  rcases eq_or_ne n 0 with z | z
  · exact .inl (by rw [e, z]; simp)
  · refine .inr (top_runs ?_)
    have : (0 : ℝ) ≤ n := e ▸ h0
    have k : 1 ≤ n := by have : 0 ≤ n := by exact_mod_cast this
                         omega
    have : (1 : ℝ) ≤ n := by exact_mod_cast k
    rw [e]; linarith

end E8Action.LinkRecord
