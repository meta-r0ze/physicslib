import E8Action.Link.LineWeight
import E8Action.Link.TickTransfer

/-!
# Does the bill of a line go by the area, and when does a line break?

**1. The area** (Protocol and Toll of a line). A line over time is a sheet, and its bill is one price for each triangle of it.
* `flat`: **in the plane of two roots that make a triangle this is the area, exactly**, for a line along each direction of the plane and a step along each other one. `count` is the number of triangles.
* `square`: for a line and a step at a right angle there is no triangle in the plane. Such a cell has four triangles (`TickTransfer.apex`), and two are what its area asks for, up to the factor `2/√3`. **So there a sheet costs `√3` times as much.**
* So on few links the rule of the area holds in some planes and not in all. For a line that is long beside a link the sheet is rough and takes all directions. The roots have no direction up to the fourth power (`QuietLink.four`), so the difference goes away then. That a long sheet is rough is the premise of `LineWeight`.

**2. When does it break?** (Margin of a line.) A filled wave beside the line can be lifted, and the pair ends the line. Then two wholes are left.
* `breaks`: this costs less than the line exactly if the line is longer than `(a + b)/s`, with `a` and `b` the bills of the two ends that come in, and `s` the price for a length.
* `safe`: **a line that costs less than two gaps can not break.** Each end that is lifted costs one gap at least (`HadronAction.VacuumRoom.least_cost`).
* `held`: so a line has a longest length, and with a price below that it is held. It is no line without end.
-/

noncomputable section
namespace E8Action.LineSheet
open Real

/-- The product of two steps `x₁ r + x₂ t` in the plane of two roots with `r·r = t·t = 2` and `r·t = 1`. -/
def dot (x y : ℝ × ℝ) : ℝ := 2 * x.1 * y.1 + x.1 * y.2 + x.2 * y.1 + 2 * x.2 * y.2

/-- The triangles of the sheet that `x` and `y` span: two for each cell. -/
def count (x y : ℝ × ℝ) : ℝ := 2 * |x.1 * y.2 - x.2 * y.1|

/-- **In the plane of a triangle the area is the number of triangles**, times the area of one. -/
theorem flat (x y : ℝ × ℝ) : √(dot x x * dot y y - dot x y ^ 2) = √3 / 2 * count x y := by
  have e : dot x x * dot y y - dot x y ^ 2 = 3 * (x.1 * y.2 - x.2 * y.1) ^ 2 := by unfold dot; ring
  rw [e, sqrt_mul (by norm_num), sqrt_sq_eq_abs, count]; ring

/-- One triangle: the area is `√3/2`. -/
theorem one : √(dot (1, 0) (1, 0) * dot (0, 1) (0, 1) - dot (1, 0) (0, 1) ^ 2) / 2 = √3 / 2 := by
  rw [flat]; simp [count]

/-- **At a right angle the four triangles are `√3` times what the area asks for.** Two roots have the length `√2` each, so the area is `2`. -/
theorem square : (4 : ℝ) = √3 * (2 / (√3 / 2)) := by
  have : √3 ≠ 0 := by positivity
  field_simp; norm_num

/-! ## The break -/

/-- **When is a break cheaper?** -/
theorem breaks {s l a b : ℝ} (hs : 0 < s) : a + b < s * l ↔ (a + b) / s < l := by rw [div_lt_iff₀ hs, mul_comm]

/-- **A line that costs less than two gaps holds.** -/
theorem safe {s l a b g : ℝ} (ha : g ≤ a) (hb : g ≤ b) (short : s * l < 2 * g) : s * l < a + b := by linarith

theorem held {s g : ℝ} (hs : 0 < s) (hg : 0 < g) : 0 < 2 * g / s ∧ ∀ l < 2 * g / s, ∀ a b, g ≤ a → g ≤ b → s * l < a + b := by
  refine ⟨by positivity, fun l h a b ha hb => safe ha hb ?_⟩
  rwa [lt_div_iff₀ hs, mul_comm] at h

end E8Action.LineSheet
