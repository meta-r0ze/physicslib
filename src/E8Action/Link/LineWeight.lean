import E8Action.Link.ColourLine
import E8Action.ConcreteFermion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A line is a system of its own: what it weighs

There are three sizes in the link system, and they are not one thing.

| Size | What it is | Where |
| --- | --- | --- |
| **A link** | One link, with its number | `LinkPillars`, `PriceFromReading` |
| **A line** | Many links in a row with one number, from a charge to another one | here, `ColourLine` |
| **The field** | All links with small numbers. Light is a wave of it | `CoupledStep`, `E8Transitions.OneNumber`, `SilentLight` |

**A line as three systems.**

| Pillar | A. The room beside it | B. The record: the line | C. The interface: its two ends |
| --- | --- | --- | --- |
| Protocol | Two ways to go on for each length (`ColourLine.two_lines`) | One number all the way (`LinkWorld.law`) | A charge writes it as it hops (`LinkWorld.must_write`) |
| Map | A reader for each state, as for a link (`E8Transitions.ChannelReaders`) | It is as long as its ends are apart (`ColourLine.straight`) | The two ends read opposite numbers (`LinkPillars.ends_read`). An end does not tell the walls apart (`no_join`) |
| Margin | No width of its own: it gets wider with its length, slowly (`LineSwing.wider`, `not_much`) | It breaks if a pair costs less, so it has a longest length (`LineSheet.breaks`, `held`) | Two ends differ by a whole unit (`LinkPillars.one_apart`) |
| Toll | The rate for a link (`ColourLine.long`) | One price for each triangle of its sheet (`LineSheet.flat`) | A fixed part for the ends (`LineSwing.swing_high`, the part `1/2`) |
| Governor | It swings, and this pulls the ends together by `π/24` over the length for each way (`LineSwing.all`) | It weighs what it costs, across and not along (`sheet`, `weight`) | An end takes one third of it (`ends`) |
| Capacity | **What the filled waves beside it do. No module has this** | Bounded by the kept bill (`HadronAction.TotalPillars.few_links`) | One line for a charge, and three that meet for a whole of three (`E8Action.SingletJunction`) |

**What a line weighs.** A line that goes on over time is a sheet of triangles, and its bill goes by the area of the sheet.
* `sheet`: the area of the sheet of a line `ℓ` with the speed `v` is `ℓ² (1 − v²) + (v·ℓ)²`. `along`: **along itself a line has no motion**: its bill does not change. `across`: across it has the factor `√(1 − v²)` of a record.
* `weight`: **so across, a line has the inertia of its price.** Its bill and its momentum go together as for a record at rest with that bill.
* `ends`: if the two ends go across with `a` and `b`, the mean square of the speed over the line is `(a² + a b + b²)/3`. So an end that moves alone drags one third, and **two ends feel each other's motion through the line**, with half of that.

**Is it hold for the charge at its end?** `no_join`: **not by itself.** A hop writes alike for both walls. So a total of hops and lines does not see a turn of the walls, and then a wave that is not turned has no join at all. All hold has to come from filled waves that are turned (`HadronAction.TurnedVacuum`).

**So a price by place alone is the wrong bill for a line with ends that move.** It leaves out the weight across, and with it all that one end feels of the motion of the other.

**Premise: a long sheet is rough**, so its pieces go along all roots alike. Then no direction is preferred, up to the fourth power of a step (`QuietLink.two`, `four`), and its bill goes by the area. In the plane of a triangle this holds with no premise (`LineSheet.flat`).

**Limits.** For links as long as a nucleon the price differs by direction (`ColourLine`). The line is straight.
-/

noncomputable section
namespace E8Action.LineWeight
open Matrix

/-! ## The sheet -/

/-- The product of two steps in time and space. The time counts with the other sign. -/
def cross (s : ℝ) (x : Fin 3 → ℝ) (t : ℝ) (y : Fin 3 → ℝ) : ℝ := s * t - ∑ i, x i * y i

/-- **The square of the area** of a line `l` that goes with the speed `v` for one unit of time. -/
theorem sheet (v l : Fin 3 → ℝ) : cross 1 v 0 l ^ 2 - cross 1 v 1 v * cross 0 l 0 l = (∑ i, l i ^ 2) * (1 - ∑ i, v i ^ 2) + (∑ i, v i * l i) ^ 2 := by
  simp only [cross, Fin.sum_univ_three]; ring

/-- **Along itself a line has no motion.** -/
theorem along (l : Fin 3 → ℝ) (c : ℝ) : (∑ i, l i ^ 2) * (1 - ∑ i, (c * l i) ^ 2) + (∑ i, c * l i * l i) ^ 2 = ∑ i, l i ^ 2 := by
  simp only [Fin.sum_univ_three]; ring

/-- **Across it is like a record.** -/
theorem across {v l : Fin 3 → ℝ} (right : ∑ i, v i * l i = 0) : √((∑ i, l i ^ 2) * (1 - ∑ i, v i ^ 2) + (∑ i, v i * l i) ^ 2) = √(∑ i, l i ^ 2) * √(1 - ∑ i, v i ^ 2) := by
  rw [right, zero_pow two_ne_zero, add_zero, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-! ## The weight -/

/-- What a line with the price `P` counts for each tick at the speed `v` across. -/
def count (P v : ℝ) : ℝ := -(P * √(1 - v ^ 2))

def momentum (P v : ℝ) : ℝ := P * v / √(1 - v ^ 2)
def cost (P v : ℝ) : ℝ := P / √(1 - v ^ 2)

theorem momentum_is {P v : ℝ} (h : v ^ 2 < 1) : HasDerivAt (count P) (momentum P v) v := by
  have p : 0 < 1 - v ^ 2 := by linarith
  have a : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := by simpa using (hasDerivAt_pow 2 v).const_sub 1
  have b := ((a.sqrt p.ne').const_mul P).neg
  refine b.congr_deriv ?_
  unfold momentum
  have s : √(1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.2 p).ne'
  field_simp

/-- **A line weighs what it costs.** The bill is what is left of momentum times speed, and bill and momentum go together as for a record at rest with the bill `P`. -/
theorem weight {P v : ℝ} (h : v ^ 2 < 1) : cost P v = momentum P v * v - count P v ∧ cost P v ^ 2 = momentum P v ^ 2 + P ^ 2 ∧ cost P 0 = P := by
  have p : 0 < 1 - v ^ 2 := by linarith
  have s : √(1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.2 p).ne'
  have q : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt p.le
  refine ⟨?_, ?_, by simp [cost]⟩
  · unfold cost momentum count; field_simp; rw [q]; ring
  · unfold cost momentum; field_simp; rw [q]; ring

/-- **What an end drags.** At the part `x` of the line the speed across is `x a + (1 − x) b`. -/
theorem ends (a b : ℝ) : ∫ x in (0 : ℝ)..1, (x * a + (1 - x) * b) ^ 2 = (a ^ 2 + a * b + b ^ 2) / 3 := by
  have e : ∀ x : ℝ, (x * a + (1 - x) * b) ^ 2 = (a - b) ^ 2 * x ^ 2 + 2 * b * (a - b) * x + b ^ 2 := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num; ring

/-! ## The ends and the walls -/

/-- **No join from what does not tell the walls apart.** `Γ` turns the walls, `β` joins them, and `ψ` keeps its wall. -/
theorem no_join {ι : Type} [Fintype ι] [DecidableEq ι] {Γ β : Matrix ι ι ℂ} {ψ : ι → ℂ} {η : ℂ} (herm : Γᴴ = Γ) (joins : β * Γ = -(Γ * β)) (wall : Γ *ᵥ ψ = η • ψ) (real : star η = η) (sign : η ≠ 0) :
    star ψ ⬝ᵥ (β *ᵥ ψ) = 0 := by
  have l : star ψ ᵥ* Γ = η • star ψ := by
    have := congrArg star wall
    rwa [star_mulVec, herm, star_smul, real] at this
  have a : star ψ ⬝ᵥ ((β * Γ) *ᵥ ψ) = η * (star ψ ⬝ᵥ (β *ᵥ ψ)) := by rw [← mulVec_mulVec, wall, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have b : star ψ ⬝ᵥ ((Γ * β) *ᵥ ψ) = η * (star ψ ⬝ᵥ (β *ᵥ ψ)) := by rw [← mulVec_mulVec, dotProduct_mulVec, l, smul_dotProduct, smul_eq_mul]
  rw [joins, neg_mulVec, dotProduct_neg, b] at a
  have : η * (star ψ ⬝ᵥ (β *ᵥ ψ)) = 0 := by linear_combination (-1 / 2 : ℂ) * a
  exact (mul_eq_zero.1 this).resolve_left sign

end E8Action.LineWeight
