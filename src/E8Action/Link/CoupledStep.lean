import E8Action.D4Gauge
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# All links over one step of the clock

`TickTransfer` has the step of one link alone. Here are all of them, for weak waves. Each triangle of D4 has one bill. Of the 32 at a place 8 are silent and 24 cross the clock (`kinds`). The forward links are free, and the least bill over them is taken.

* `eliminate`: this is exact. **The triangles that cross the clock do two things.** They give the links their inertia, and they make them stiffer.
* `stiffness`: for long waves they add as much stiffness as the silent ones. **So the silent triangles count two times in the pulse.** A bill `B` for a triangle of D4 is the bill `2 B` for a silent triangle in the total of `LinkWorld`.
* `pole`, `speed`: **light goes one link along an axis in one step of the clock.** No hop of matter and no price goes in. For the generic direction this holds by number (`tools/coupled_step.py`).
* `uniform`: at long waves four links move as one. The other ways to move them have no inertia.
* `price`: so the bill of `n` units is `e n²/2` with `e = 2/B`, if the four share it alike. **With a triangle read once, `B = 1/2`, a link with the colour of a quark costs `8/3` for a step.** `not_half`: the relation with the silent triangles alone gives two times this.
* `no_single`: one link by itself has no number of its own in this step, since only the sum of the inertia is there. So `8/3` is the share of one link, and no rate of one link that is read alone.

**When the links are put together to longer ones** (`grouped`, `cosine`): the bill of a weak flux does not change with the length, since four directions give `n⁴`. The bill of a large flux does. So the length where `g² = 2` holds has to come from large fluxes.

**By number** the two waves of light have two rates in this step at short waves in a generic direction. The part is `7 · 10⁻⁵` at a momentum of `1.26`, and it goes with the eighth power of the momentum or so. On the silent triangles alone the rates are one (`E8Transitions.NoTwist.two_waves`).

**Limits.** Weak waves. At `g² = 2` the fluxes are not weak, and one cell alone gives `4.74` (`TickTransfer`). Which of the two is nearer for a link with colour is open. (Codex, with the count of the triangles added.)
-/

noncomputable section
namespace E8Action.CoupledStep
open Real

open D4Gauge in
/-- Each triangle leaves out one axis, and each axis is left out by eight. The axis `0` is the clock. -/
theorem kinds : ∀ i : Fin 4, (tri.filter fun p => vec p.1 i = 0 ∧ vec p.2 i = 0).card = 6 * 8 := by
  decide +kernel

/-- Mean square of the two transverse legs of a face. The two
independent midpoint signs have cosines c and d. -/
def leg (a b c s d t : ℝ) :=
  (a*c-b*d)^2 + ((a*s-b*t)^2 + (a*s+b*t)^2)/2

theorem mean (a b c s d t : ℝ) (u : c^2+s^2=1) (v : d^2+t^2=1) :
    leg a b c s d t = a^2+b^2-2*c*d*a*b := by
  unfold leg
  linear_combination a^2*u + b^2*v

/-- Axial momentum q, y polarization. a,b,h are the y components on
yx,yz,yt respectively. c and d are cosines of half the x and t momenta.
Each of the three terms represents eight faces per place. -/
def block (a b h c d : ℝ) :=
  (a^2+b^2-2*c*a*b)+(a^2+h^2-2*c*d*a*h)+(b^2+h^2-2*d*b*h)

/-- Completing the square removes the shared forward field h.
The remaining temporal difference has rank one. -/
theorem eliminate (a b h c d : ℝ) :
    block a b h c d = 2*(h-d*(c*a+b)/2)^2 +
    (2*a^2+2*b^2-2*c*a*b-(c*a+b)^2/2) + (1-d^2)*(c*a+b)^2/2 := by
  unfold block
  ring

theorem determinant (c d : ℝ) :
    (2-d^2*c^2/2)*(2-d^2/2)-(-c-d^2*c/2)^2 =
      4-c^2-(1+2*c^2)*d^2 := by ring

/-- At zero spatial momentum the common amplitude has four links.
The other combination has no time difference. -/
theorem uniform (a b d : ℝ) :
    block a b (d*(a+b)/2) 1 d =
      3/2*(a-b)^2 + 2*(1-d^2)*((a+b)/2)^2 := by
  unfold block
  ring

/-- At zero temporal frequency the clock faces add the same leading
spatial stiffness as the silent ones. -/
theorem stiffness (c : ℝ) :
    block 1 1 ((c+1)/2) c 1 = 2*(2-2*c) - (1-c)^2/2 := by
  unfold block
  ring

/-- Signed branch for the time-transfer pole. -/
def energy (q : ℝ) := 2*arsinh (sin (q/2)*√(3/(1+2*cos (q/2)^2)))

theorem pole (q : ℝ) :
    let c := cos (q/2)
    4-c^2-(1+2*c^2)*cosh (energy q/2)^2 = 0 := by
  dsimp [energy]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq,sinh_arsinh,mul_pow,
      sq_sqrt (by positivity)]
  have h := sin_sq_add_cos_sq (q/2)
  rw [show sin (q/2)^2 = 1-cos (q/2)^2 by linarith]
  field_simp
  ring

theorem speed : HasDerivAt energy 1 0 := by
  have h : HasDerivAt (fun q : ℝ => q / 2) (1 / 2) 0 := (hasDerivAt_id' (0:ℝ)).div_const 2
  have v : HasDerivAt (fun q : ℝ => sin (q / 2)) (1 / 2) 0 := by
    convert HasDerivAt.sin h using 1
    norm_num
  have w : HasDerivAt (fun q : ℝ => cos (q / 2)) 0 0 := by
    convert HasDerivAt.cos h using 1
    norm_num
  have g : HasDerivAt (fun q : ℝ => 1 + 2 * cos (q / 2) ^ 2) 0 0 := by
    convert ((HasDerivAt.pow w 2).const_mul 2).const_add 1 using 1
    norm_num
  have j : HasDerivAt (fun q : ℝ => 3 / (1 + 2 * cos (q / 2) ^ 2)) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) (3:ℝ)).div g (by norm_num) using 1
    norm_num
  have r : HasDerivAt (fun q : ℝ => √(3 / (1 + 2 * cos (q / 2) ^ 2))) 0 0 := by
    convert HasDerivAt.sqrt j (by norm_num) using 1
    norm_num
  have m : HasDerivAt (fun q : ℝ => sin (q / 2) * √(3 / (1 + 2 * cos (q / 2) ^ 2))) (1 / 2) 0 := by
    convert v.mul r using 1
    norm_num
  convert (HasDerivAt.arsinh m).const_mul 2 using 1
  · rfl
  · norm_num

/-- The bill of a difference `x` that four links have alike, summed over the triangles that cross the clock. -/
theorem kinetic (B x : ℝ) : B/4*8*(2*(x^2/4)) = 4*(B/4*x^2) := by ring

/-- **The price of a link.** A step that changes the phase of one link by `x`, for one part of colour, has the bill `B x²/4` (`kinetic`). The price of `n` units is `e n²/2`, and its step has `x²/(2e)`. -/
theorem price {e B : ℝ} (hB : 0 < B) (inertia : 1/(2*e) = B/4) : e = 2/B ∧ e/2*(4/3) = 4/(3*B) := by
  have h : e ≠ 0 := by rintro rfl; norm_num at inertia; linarith
  have p : e*B = 2 := by field_simp at inertia; linarith
  have q : e = 2/B := by field_simp; linarith
  refine ⟨q, ?_⟩
  rw [q]; field_simp

/-- With a triangle read once: `8/3`. With the silent triangles alone the speed would ask for `16/3`. -/
theorem not_half {t e x : ℝ} (ht : t = 1/(4*√2)) (all : e*(2*(1/2)) = 128*t^2) (silent : x*(1/2) = 128*t^2) :
    e/2*(4/3) = 8/3 ∧ x/2*(4/3) = 16/3 := by
  have h : t^2 = 1/32 := by rw [ht, div_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num
  rw [h] at all silent
  constructor <;> linarith

/-- A link from i to j is shifted by the difference of the two
frames. This applies also to links between consecutive slices. -/
theorem gauge (a b c i j k : ℝ) :
    (a+j-i)+(b+k-j)+(c+i-k) = a+b+c := by ring

/-- A single component cannot be the momentum conjugate to the
time difference of the two amplitudes. The kinetic matrix has image
spanned by (c,1). -/
theorem no_single (c : ℝ) :
    ¬ ∃ x y : ℝ, c*(c*x+y) = 1 ∧ c*x+y = 0 := by
  rintro ⟨x,y,h,k⟩
  rw [k,mul_zero] at h
  exact zero_ne_one h

/-- For a block of side n the same uniform flux has n² times
the phase and there are n⁴ fewer four-cells. -/
theorem grouped (n B f : ℝ) :
    B*(n^2*f)^2 = n^4*(B*f^2) := by ring

/-- A cosine does not have this scaling at finite flux. -/
theorem cosine :
    1-Real.cos ((2:ℝ)^2*Real.pi) ≠ (2:ℝ)^4*(1-Real.cos Real.pi) := by
  rw [show (2:ℝ)^2*Real.pi = 2*(2*Real.pi) by ring,Real.cos_two_mul,Real.cos_two_pi,Real.cos_pi]
  norm_num

end E8Action.CoupledStep
