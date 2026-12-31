import E8Transfer.NodeElimination

/-!
# A link that costs far more than what goes through it

Two parts read each other by a link with the bill `ω` for one unit on it. What they have to give is `e`, far less than `ω`. The link is written by one part and read by the other, and is then empty again. There are two orders: the first part writes, or the second one.

* `one_order`: with the leg `t` the link is a node that is passed, and it goes out exactly (`NodeElimination.eliminate_node`). What is left is `t²/(e − ω)`.
* `both_orders`: **the two orders together are `−g²/(ω² − e²)`**, if a leg has the square `g²/(2 ω)`. This leg is one unit written on a link that swings with the rate `ω`.
* `with_motion`: if the link takes the momentum `k`, `ω² = M² + k²`.
* `contact`: **if nothing is given, only `−g²/M²` is left**, and `near_contact` says how near this is. So two labels change as if at one place.

**This is the change of a label at one wall.** A link that reads one wall and costs much is over in a short time. In standard terms this is the exchange of a W, and `g²/M²` is the strength of the contact.

**Premise.** The link swings as one record with the rate `ω`, so that a leg has the square `g²/(2 ω)`.
-/

namespace E8Transfer.HeavyLink

/-- One order: the link as a node that is passed. -/
theorem one_order {t e ω x₁ x₂ z : ℝ} (ne : e ≠ ω) (node : e * z = t * x₁ + t * x₂ + ω * z) : z = (t * x₁ + t * x₂) / (e - ω) := by
  have h : e - ω ≠ 0 := sub_ne_zero.2 ne
  rw [eq_div_iff h]; linarith

/-- **Both orders.** -/
theorem both_orders {g ω e : ℝ} (hω : 0 < ω) (low : |e| < ω) : g ^ 2 / (2 * ω) / (e - ω) + g ^ 2 / (2 * ω) / (-e - ω) = -(g ^ 2 / (ω ^ 2 - e ^ 2)) := by
  obtain ⟨a, b⟩ := abs_lt.1 low
  have h1 : e - ω ≠ 0 := by linarith
  have h2 : -e - ω ≠ 0 := by linarith
  have h3 : ω ^ 2 - e ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- With the momentum `k` on the link. -/
theorem with_motion {g M k e ω : ℝ} (rate : ω ^ 2 = M ^ 2 + k ^ 2) : g ^ 2 / (ω ^ 2 - e ^ 2) = g ^ 2 / (M ^ 2 - (e ^ 2 - k ^ 2)) := by rw [rate]; congr 1; ring

/-- **Nothing given: one contact.** -/
theorem contact (g M : ℝ) : g ^ 2 / (M ^ 2 - 0) = g ^ 2 / M ^ 2 := by rw [sub_zero]

/-- **How near it is**: the part that is left out goes as what is given over the bill, squared. -/
theorem near_contact {g M q : ℝ} (hM : 0 < M) (small : q < M ^ 2) : g ^ 2 / (M ^ 2 - q) - g ^ 2 / M ^ 2 = g ^ 2 / M ^ 2 * (q / (M ^ 2 - q)) := by
  have h : M ^ 2 - q ≠ 0 := by linarith
  field_simp
  ring

end E8Transfer.HeavyLink
