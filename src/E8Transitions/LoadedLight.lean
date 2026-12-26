import E8Transitions.Brightness
import E8Transitions.OneLaw

/-!
# How bright a far light looks, with matter on the way

`Brightness.curve`: with no load the distance from brightness is `(K² − 1)/2` of the age, for the shift `K`. What does matter do to it?

**Follow the light back from the eye.** `s` is the length along the ray, measured so that its unit is that of the ruler at the eye. `K` is the shift at `s`, `v` the speed at which things part there, and `D` the size of a ruler over the angle that it fills. The distance from brightness is `K² D` (`Brightness.weaker`).

**An even sky** (`Ray`). With what is left of the steps as the unit (`E = 1` in `OneLaw`), space has the bend of `TwoAccounts.own_clocks`, and `D = x sinh χ`.
* `ray_shift`: `K' = K³ v / x₀`. `ray_speed`: `v' = K N/(6x²)`. Things parted faster before, since a load slows them.
* `focus`: `D'' = −(N/x³) K² D / 2`. **Matter bends the rays together.**

**Any sky in which matter only pulls** (`Pulled`): `v` does not fall along the ray and `D` does not bend up. An even sky is of this kind (`ray_pulled`).
* `not_fainter`: **matter makes a far light look brighter or leaves it as it is, and never fainter.** The distance from brightness is at most `(K² − 1)/2` over the rate, at each shift. This is what an empty sky gives.
* `bends_down`: with `y = (1 − K⁻²)/2` for the shift, the slope `dD/dy` falls all the way while it is not negative. So **the picture of `D` over `y` never bends up**, for each amount of matter. This test needs no amount, no rate and no brightness of the source.

**So matter on the way does not turn a slowing into a speeding up.** It goes the other way.

**The test** is in `tools/supernova_test.py`, and its result is in the TODO. It uses the measured brightness itself and no fitted `q₀`.

**Premises.** Light and rulers follow the metric of the own clocks, with a load as without. For matter in lumps, `Pulled` is the reading: a load in the ray bends it together, a load beside the ray shears it, and both make `D''` smaller. Here it is proved for an even sky. The brightness of a source at rest does not depend on its age.
-/

noncomputable section
open Set
namespace E8Transitions.LoadedLight
open Differences

/-- A ray in an even sky, from the eye back. `x` is the length that grows, `v` its speed in own time, `χ` the angle of the bent space, `x₀` the length now. -/
structure Ray (N x₀ : ℝ) (x v χ : ℝ → ℝ) : Prop where
  now : 0 < x₀
  pos : ∀ s, 0 < x s
  back : ∀ s, HasDerivAt x (-(x₀ / x s) * v s) s
  pulled : ∀ s, HasDerivAt v (-(x₀ / x s) * patch 0 N (x s)) s
  light : ∀ s, HasDerivAt χ (x₀ / x s / x s) s
  left : ∀ s, OneLaw.energy N 0 (x s) (v s) = 1

variable {N x₀ : ℝ} {x v χ : ℝ → ℝ}

/-- The slope of the size `x sinh χ`. -/
def slope (x₀ : ℝ) (x v χ : ℝ → ℝ) (s : ℝ) : ℝ := x₀ / x s * (Real.cosh (χ s) - v s * Real.sinh (χ s))

theorem ray_shift (r : Ray N x₀ x v χ) (s : ℝ) : HasDerivAt (fun s => x₀ / x s) ((x₀ / x s) ^ 3 * (v s / x₀)) s := by
  have p := (r.pos s).ne'
  have q := r.now.ne'
  refine ((hasDerivAt_const s x₀).fun_div (r.back s) p).congr_deriv ?_
  field_simp; ring

/-- **Things parted faster before.** -/
theorem ray_speed (r : Ray N x₀ x v χ) (s : ℝ) : HasDerivAt v (x₀ / x s * (N / (6 * x s ^ 2))) s :=
  (r.pulled s).congr_deriv (by unfold patch; ring)

theorem ray_size (r : Ray N x₀ x v χ) (s : ℝ) : HasDerivAt (fun s => x s * Real.sinh (χ s)) (slope x₀ x v χ s) s := by
  have p := (r.pos s).ne'
  refine ((r.back s).fun_mul (r.light s).sinh).congr_deriv ?_
  unfold slope; field_simp; ring

/-- **Matter bends the rays together.** `N / x³` is the density. -/
theorem focus (r : Ray N x₀ x v χ) (s : ℝ) : HasDerivAt (slope x₀ x v χ) (-(N / x s ^ 3 * (x₀ / x s) ^ 2 / 2) * (x s * Real.sinh (χ s))) s := by
  have p := (r.pos s).ne'
  have q := r.now.ne'
  have e : v s ^ 2 = 1 + N / (3 * x s) := by have := r.left s; unfold OneLaw.energy at this; linarith
  refine ((ray_shift r s).fun_mul ((r.light s).cosh.fun_sub ((r.pulled s).fun_mul (r.light s).sinh))).congr_deriv ?_
  have : (x₀ / x s) ^ 3 * (v s / x₀) * (Real.cosh (χ s) - v s * Real.sinh (χ s)) + x₀ / x s * (Real.sinh (χ s) * (x₀ / x s / x s) - (-(x₀ / x s) * patch 0 N (x s) * Real.sinh (χ s) + v s * (Real.cosh (χ s) * (x₀ / x s / x s))))
      = x₀ ^ 2 / x s ^ 3 * Real.sinh (χ s) * (1 - v s ^ 2 + x s * patch 0 N (x s)) := by field_simp; ring
  rw [this, e]; unfold patch; field_simp; ring

/-- **A sky in which matter only pulls**, seen along one ray. `V` is the speed over the length now, so `V 0` is the rate now. `D₁` is the slope of `D`. -/
structure Pulled (K V D D₁ : ℝ → ℝ) : Prop where
  shift : ∀ s, HasDerivAt K (K s ^ 3 * V s) s
  size : ∀ s, HasDerivAt D (D₁ s) s
  red : ∀ s, 0 ≤ s → 0 < K s
  slowed : MonotoneOn V (Ici 0)
  bent : AntitoneOn D₁ (Ici 0)
  eyeK : K 0 = 1
  eyeD : D 0 = 0
  eye1 : D₁ 0 = 1
  rate : 0 < V 0

variable {K V D D₁ : ℝ → ℝ}

/-- The picture for the shift. -/
def red (K : ℝ) : ℝ := (1 - (K ^ 2)⁻¹) / 2

theorem red_deriv (h : Pulled K V D D₁) {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (fun s => red (K s)) (V s) s := by
  have p := (h.red s hs).ne'
  refine ((((h.shift s).fun_pow 2).fun_inv (pow_ne_zero 2 p)).const_sub 1).div_const 2 |>.congr_deriv ?_
  push_cast; field_simp

private theorem grows {f f' : ℝ → ℝ} (d : ∀ s, 0 ≤ s → HasDerivAt f (f' s) s) (p : ∀ s, 0 ≤ s → 0 ≤ f' s) {s : ℝ} (hs : 0 ≤ s) : f 0 ≤ f s := by
  have m : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by rw [(d t (interior_subset ht)).deriv]; exact p t (interior_subset ht)
  exact m self_mem_Ici hs hs

/-- **Never fainter than in an empty sky.** -/
theorem not_fainter (h : Pulled K V D D₁) {s : ℝ} (hs : 0 ≤ s) : K s ^ 2 * D s ≤ (K s ^ 2 - 1) / 2 / V 0 := by
  have a := grows (f := fun s => s - D s) (fun s _ => (hasDerivAt_id' s).fun_sub (h.size s)) (fun s hs => by have := h.bent self_mem_Ici hs hs; rw [h.eye1] at this; linarith) hs
  have b := grows (f := fun s => red (K s) - V 0 * s) (fun s hs => (red_deriv h hs).fun_sub ((hasDerivAt_id' s).const_mul (V 0))) (fun s hs => by have := h.slowed self_mem_Ici hs hs; linarith) hs
  simp only [h.eyeD, h.eyeK, red] at a b
  have p := h.red s hs
  have v := h.rate
  have c : D s ≤ (1 - (K s ^ 2)⁻¹) / 2 / V 0 := by rw [le_div_iff₀ v]; nlinarith
  calc K s ^ 2 * D s ≤ K s ^ 2 * ((1 - (K s ^ 2)⁻¹) / 2 / V 0) := by gcongr
    _ = _ := by field_simp

/-- **The picture never bends up.** `D₁ / V` is the slope of `D` over `red K`. -/
theorem bends_down (h : Pulled K V D D₁) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : 0 ≤ D₁ t) : D₁ t / V t ≤ D₁ s / V s := by
  have v := h.rate.trans_le (h.slowed self_mem_Ici hs hs)
  have w := h.slowed hs (hs.trans st) st
  have b := h.bent hs (hs.trans st) st
  exact div_le_div₀ (ht.trans b) b v w

/-- **An even sky is of this kind**, as far as the first ruler looks larger than nothing. -/
theorem ray_pulled (r : Ray N x₀ x v χ) (hN : 0 ≤ N) (x0 : x 0 = x₀) (c0 : χ 0 = 0) (v0 : 0 < v 0) :
    Pulled (fun s => x₀ / x s) (fun s => v s / x₀) (fun s => x s * Real.sinh (χ s)) (slope x₀ x v χ) := by
  have n := r.now
  have mono (f f' : ℝ → ℝ) (d : ∀ s, HasDerivAt f (f' s) s) (p : ∀ s, 0 ≤ s → 0 ≤ f' s) : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).differentiableAt.differentiableWithinAt)
      fun t ht => by rw [(d t).deriv]; exact p t (interior_subset ht)
  have cm := mono χ _ r.light fun s _ => by have := r.pos s; positivity
  have cp (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Real.sinh (χ s) := Real.sinh_nonneg_iff.2 (by simpa [c0] using cm self_mem_Ici hs hs)
  refine ⟨ray_shift r, ray_size r, fun s _ => div_pos n (r.pos s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mono _ _ (fun s => (ray_speed r s).div_const x₀) fun s _ => by have := r.pos s; positivity
  · have := mono (fun s => -slope x₀ x v χ s) _ (fun s => (focus r s).fun_neg) fun s hs => by
      have := r.pos s
      have := cp s hs
      rw [neg_mul, neg_neg]; positivity
    exact fun a ha b hb ab => neg_le_neg_iff.1 (this ha hb ab)
  · simp [x0, n.ne']
  · simp [c0]
  · simp [slope, x0, c0, n.ne']
  · positivity

end E8Transitions.LoadedLight
