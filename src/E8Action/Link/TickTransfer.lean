import E8Action.D4Gauge
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The step of a link over one tick, from the triangles of D4

A link of space goes over a tick to the same link, moved by a forward root `t`. What weight has the step from the value `s` of the link to the value `s'`?

**1. The triangles** (`two_or_four`). For a silent root `r` there are six forward roots. For four of them a diagonal closes the cell with two triangles. For the other two there is none: the cell is a square, and one of four places next to all its corners closes it with four triangles (`apex`).

**2. The weight** (`kernel`). The two triangles share the diagonal `d`, and no other triangle of the cell has it. Take the ends of the link in one frame. Sum over `d`: the weight is `∑ w(s + d) w(s' + d)`. The rule for a single cell is exact, and no small number is asked for.

**3. Its rates** (`transfer`). Each way to wind `χ` keeps its form in the step and gets the factor `ŵ(χ)²`, with `ŵ(χ) = ∑ w(e) χ(e)`. `positive`: no factor is below zero. **So the step has rates, `−2 log (ŵ(χ)/ŵ(1))` for a tick** (`many_ticks`), and `E8Action.Reconstruction` goes on from there to `exp(−i E t)`.

This is written for values that commute, as the three of the centre of colour. For all of `SU(3)` the sum over `d` is the same convolution, and `ŵ` is the mean colour. By number (`tools/colour_link_price.py`), with a triangle read once in a tick:

| Colour on the link | Rate for a tick, two triangles | Over the usual factor of the colour |
| --- | --- | --- |
| of a quark | `4.74` | `3.56` |
| of a gluon | `9.41` | `3.14` |
| of two quarks, symmetric | `10.06` | `3.02` |

**So the bill of a link in the pulse, a price times the usual factor, is right to about one part in seven.** With the square cells the mean over the six forward roots is `6.3` or less. For weak fluxes and all links together it is `8/3` (`E8Action.CoupledStep.price`).

**Limits.** One cell for itself. The links next to it, and the triangles of space, are left out. The six forward roots are not weighed here.
-/

noncomputable section
namespace E8Action.TickTransfer
open Finset

/-! ## The triangles -/

open D4Gauge in
/-- For each silent root: four forward roots with a diagonal, and two with none. -/
theorem two_or_four : ∀ r ∈ roots, vec r 0 = 0 →
    (roots.filter fun t => vec t 0 = 1 ∧ dot (vec t) (vec r) ≠ 0).card = 4 ∧ (roots.filter fun t => vec t 0 = 1 ∧ dot (vec t) (vec r) = 0).card = 2 := by
  decide +kernel

open D4Gauge in
/-- A square cell has four places that are next to all four corners `0, r, t, r + t`. -/
theorem apex : ∀ r ∈ roots, vec r 0 = 0 → ∀ t ∈ roots, vec t 0 = 1 → dot (vec t) (vec r) = 0 →
    (roots.filter fun p => dot (vec p) (vec r) = 1 ∧ dot (vec p) (vec t) = 1).card = 4 := by
  decide +kernel

/-! ## The weight of a step -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The weight of a step from `s` to `s'`: two triangles that share a diagonal. -/
def kernel (w : G → ℂ) (s s' : G) : ℂ := ∑ d, w (s + d) * w (s' + d)

/-- The mean of a winding over the weight of a triangle, times the sum of the weights. -/
def winding (w : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ e, w e * χ e

/-- **Each winding keeps its form**, and gets the square of its mean. The weight does not see the way round (`LoopReading.reverse`). -/
theorem transfer (w : G → ℂ) (even : ∀ e, w (-e) = w e) (χ : AddChar G ℂ) (s : G) : ∑ s', kernel w s s' * χ s' = winding w χ ^ 2 * χ s := by
  have shift (d : G) : ∑ s', w (s' + d) * χ s' = winding w χ * χ (-d) := by
    rw [winding, sum_mul, ← Equiv.sum_comp (Equiv.addRight d) fun e => w e * χ e * χ (-d)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel_right]
  have back : ∑ d, w (s + d) * χ (-d) = winding w χ * χ s := by
    rw [winding, sum_mul, ← Equiv.sum_comp ((Equiv.addLeft s).trans (Equiv.neg G)) fun e => w e * χ e * χ s]
    refine sum_congr rfl fun d _ => ?_
    simp only [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply]
    rw [even, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; abel
  calc ∑ s', kernel w s s' * χ s' = ∑ d, w (s + d) * ∑ s', w (s' + d) * χ s' := by
        simp only [kernel, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun d _ => sum_congr rfl fun x _ => by ring
    _ = winding w χ * ∑ d, w (s + d) * χ (-d) := by
        simp only [shift, mul_sum]
        exact sum_congr rfl fun d _ => by ring
    _ = _ := by rw [back]; ring

/-- **No rate is missing**: the weight of a step is a sum of squares. -/
theorem positive (w : G → ℝ) (f : G → ℝ) : 0 ≤ ∑ s, ∑ s', f s * (∑ d, w (s + d) * w (s' + d)) * f s' := by
  have e : ∑ s, ∑ s', f s * (∑ d, w (s + d) * w (s' + d)) * f s' = ∑ d, (∑ s, f s * w (s + d)) ^ 2 := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun d _ => sq_nonneg _

/-- **After `n` ticks** the winding `χ` has the weight `exp(−n E)` against no winding, with `E = −2 log u`. Here `u` is the mean of `χ` over that of no winding. -/
theorem many_ticks {u : ℝ} (hu : 0 < u) (n : ℕ) : (u ^ 2) ^ n = Real.exp (-(n * (-2 * Real.log u))) := by
  rw [show -(n * (-2 * Real.log u)) = ((n * 2 : ℕ) : ℝ) * Real.log u by push_cast; ring, Real.exp_nat_mul, Real.exp_log hu, ← pow_mul, mul_comm]

end E8Action.TickTransfer
