import E8Action.GaugePriceScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# What does a link with colour cost, over the price of a hop?

A total for colour on the silent links has three prices: `t` for a hop, `(e/2) C` for a link with colour, where `C` is `4/3` for the colour of one quark (`fundamental`), and `B Re tr(1 − U)` for each triangle.

**1. The speed leaves one number** (`matching`, `ratio`, `rescale`). Waves of the links have the speed of matter if `e B = 128 t²`. Then a link with the colour of one quark costs `256/(3 B/t)` prices of a hop. This is a relation for weak fields (`curvature`).

**2. The triangles over a tick give the price too** (`over_a_tick`). A silent link goes on for one tick over two triangles, and there are four ways. If each triangle has the weight `u`, the mean colour at the bill `B`, the first term of the rate is `−2 log u` for a tick.

**What is `B` for the weight of a triangle of D4?** The triangles that cross the clock make the links stiffer too, as much as the silent ones. So a bill `w` for each triangle of D4 is `B = 2 w` here (`CoupledStep.stiffness`). `GaugePriceScale` has `w = 1/2` if each triangle is read once in a step, and `3` if it is read six times. By `LoopReading.one_event` it is once, so `B = 1`.

**The two ways differ by number** (`tools/colour_link_price.py`), with one step along an axis for a step of the clock, `t = 1/(4√2)`. In prices of a hop:

| `w` for one triangle | From the speed, weak waves | From the triangles, one cell, first term |
| --- | --- | --- |
| `1/2` | `15` | `27` |
| `3` | `2.5` | `6` |

The first is right for weak fluxes and the second for strong ones. **At `w = 1/2` the fluxes are strong, and the second holds** (`ColourLine`): `4.7` for a step.

**Premises.** The weight of a tick and the pulse belong to one total: the weight of a step from a configuration to the next gives rates (`TickTransfer` for one link, `Reconstruction`), and these are taken as those of the pulse. The form of the bill of a link. Matter goes one step along an axis in a tick.
-/

noncomputable section
namespace E8Action.ColourPrice
open Matrix

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

/-- The traceless contraction in the supplied trace convention
tr(Ta Tb) = δab/2. The nine matrix units contract against their duals,
then the scalar direction is removed. -/
theorem fundamental :
    ((∑ i : Fin 3, ∑ j : Fin 3, (single i j 1 : M) * single j i 1) -
      (1/3 : ℂ) • (1 : M)) = (8/3 : ℂ) • (1 : M) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_three, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply]

/-- With t the hop, e/2 the coefficient of the quadratic electric
operator and B the coefficient on the raw trace per silent triangle,
the normalized one-direction stiffness is B/2. -/
theorem matching {e B t x : ℝ} (hx : x ≠ 0) :
    e * (B/2) * x = 64 * t^2 * x ↔ e * B = 128 * t^2 := by
  rw [mul_left_inj' hx]
  constructor <;> intro h <;> linarith

/-- A supplied raw trace price relative to the hop closes the quadratic model. -/
theorem ratio {e B t : ℝ} (ht : 0 < t) (hB : 0 < B) (h : e * B = 128 * t^2) :
    (e/2 * (4/3)) / t = 256 / (3 * (B/t)) := by
  field_simp
  nlinarith

/-- Same wave speeds and same survival weight at two different link prices. -/
theorem rescale {e B t : ℝ} (he : 0 < e) (ht : 0 < t)
    (h : e * B = 128 * t^2) :
    (2*e) * (B/2) = 128 * t^2 ∧
    (2*e/2 * (4/3)) / t ≠ (e/2 * (4/3)) / t := by
  constructor
  · linarith
  · rw [ne_eq, div_left_inj' ht.ne']
    linarith

/--
The triangle trace for diag(exp(ix/2), exp(-ix/2), 1) is 2(1-cos(x/2)).
The second derivative at the origin gives the stiffness. -/
theorem curvature :
    HasDerivAt (fun x : ℝ => 2 * (1 - Real.cos (x/2))) 0 0 ∧
    HasDerivAt (fun x : ℝ => Real.sin (x/2)) (1/2) 0 ∧
    ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 * (1 - Real.cos (y/2))) (Real.sin (x/2)) x := by
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => 2 * (1 - Real.cos (y/2))) (Real.sin (x/2)) x := by
    convert ((((hasDerivAt_id' x).div_const 2).cos.const_sub 1).const_mul 2) using 1
    ring
  refine ⟨by simpa using d 0, ?_, d⟩
  simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin

/-! ## The triangles over a tick -/

open D4Gauge in
/-- The coordinate `0` is time here. For each silent root there are four ways over a tick with two triangles: a forward root `t` whose sum or difference with `r` is a root. -/
theorem over_a_tick : ∀ r ∈ roots, vec r 0 = 0 →
    ((roots.filter fun t => vec t 0 = 1 ∧ dot (vec t) (vec r) = 1).card + (roots.filter fun t => vec t 0 = 1 ∧ dot (vec t) (vec r) = -1).card = 4) := by
  decide +kernel

end E8Action.ColourPrice
