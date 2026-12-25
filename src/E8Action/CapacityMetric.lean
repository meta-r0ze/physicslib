import E8Action.WeakField
import E8Action.ResponseLaw
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# A load on capacity curves space as in General Relativity

A persistent load `K` leaves the free capacity `ν - K` (Paper II, section 7). Three statements about it
fix the geometry around a single round load.

1. Radial light moves at the free share, `(ν - K)/ν`.
2. Clocks slow by the same factor by which radial lengths stretch (equal shares: `CountedEvents`).
3. The deficit's flux is conserved. This is the lattice Gauss law (`CoulombKernel.dipole_cut`).

Then:

* `metric_forced`: (1) and (2) give `g_tt = -(1 - K/ν)` and `g_rr = 1/(1 - K/ν)`.
* `conserved_flux_profile`: (3) gives `K/ν = ρ/r`.
* `einstein_of_load`: the Einstein tensor of this metric is the flux and the Laplacian of `K`. So
  Einstein's vacuum equations say that the deficit's flux is conserved.
* `schwarzschild`: a point load solves them exactly, in the strong field too.
* `light_stops_iff`: radial light stops exactly where capacity is full. That is the horizon.
* `point_load`, `closed_background`: a closed lattice must balance the load by a uniform background,
  and that background acts as a positive cosmological constant.

The Einstein tensor is not assumed. It is computed from the metric through its Christoffel symbols and
Ricci tensor (`christoffel`, `ricci`, `einstein`), in coordinates `(t, r, u, φ)` with `u = cos θ`.

Equal shares hold exactly when a load leaves the count of events alone (`CountedEvents`). Not covered:
loads that are not round, moving loads, and the size of `ρ` for a given mass. With equal shares dropped so that only clocks slow, the vacuum equations fail
(symbolic check). The background has the size of Einstein's static universe and does not give the
measured dark energy.
-/

noncomputable section
namespace E8Action.CapacityMetric
open Filter Topology WeakField

/-! ## The Einstein tensor of a diagonal metric, by definition -/

/-- A point `(t, r, u, φ)`, with `u = cos θ`. -/
abbrev Point := Fin 4 → ℝ

/-- Partial derivative along one coordinate. -/
def pd (i : Fin 4) (F : Point → ℝ) (x : Point) : ℝ :=
  deriv (fun s => F (Function.update x i s)) (x i)

/-- Christoffel symbol `Γ^a_bc` of the diagonal metric `g`. -/
def christoffel (g : Fin 4 → Point → ℝ) (a b c : Fin 4) (x : Point) : ℝ :=
  ((if a = b then pd c (g a) x else 0) + (if a = c then pd b (g a) x else 0) -
    (if b = c then pd a (g b) x else 0)) / (2 * g a x)

/-- Ricci tensor `R_bc`. -/
def ricci (g : Fin 4 → Point → ℝ) (b c : Fin 4) (x : Point) : ℝ :=
  ∑ a, (pd a (christoffel g a b c) x - pd c (christoffel g a b a) x +
    ∑ d, (christoffel g a a d x * christoffel g d b c x -
      christoffel g a c d x * christoffel g d b a x))

/-- Einstein tensor with one index raised, `G^a_b`. -/
def einstein (g : Fin 4 → Point → ℝ) (a b : Fin 4) (x : Point) : ℝ :=
  ricci g a b x / g a x - if a = b then (∑ c, ricci g c c x / g c x) / 2 else 0

/-- Clocks run at `√f` and radial lengths stretch by `1/√f`. Angles are those of a round sphere. -/
def metric (f : ℝ → ℝ) : Fin 4 → Point → ℝ :=
  ![fun x => -f (x 1), fun x => 1 / f (x 1), fun x => x 1 ^ 2 / (1 - x 2 ^ 2),
    fun x => x 1 ^ 2 * (1 - x 2 ^ 2)]

/-- Which closed form a Christoffel symbol takes. -/
private def kind : Fin 4 → Fin 4 → Fin 4 → Fin 10
  | 0, 0, 1 | 0, 1, 0 => 1
  | 1, 0, 0 => 2
  | 1, 1, 1 => 3
  | 1, 2, 2 => 4
  | 1, 3, 3 => 5
  | 2, 1, 2 | 2, 2, 1 | 3, 1, 3 | 3, 3, 1 => 6
  | 2, 2, 2 => 7
  | 2, 3, 3 => 8
  | 3, 2, 3 | 3, 3, 2 => 9
  | _, _, _ => 0

/-- The ten closed forms. -/
private def form (f f₁ : ℝ → ℝ) (x : Point) : Fin 10 → ℝ
  | 0 => 0
  | 1 => f₁ (x 1) / (2 * f (x 1))
  | 2 => f (x 1) * f₁ (x 1) / 2
  | 3 => -(f₁ (x 1) / (2 * f (x 1)))
  | 4 => -(x 1 * f (x 1)) / (1 - x 2 ^ 2)
  | 5 => -(x 1 * f (x 1)) * (1 - x 2 ^ 2)
  | 6 => 1 / x 1
  | 7 => x 2 / (1 - x 2 ^ 2)
  | 8 => x 2 * (1 - x 2 ^ 2)
  | 9 => -(x 2 / (1 - x 2 ^ 2))

/-- Their radial derivatives. -/
private def formR (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point) : Fin 10 → ℝ
  | 1 => (f₂ * (2 * f (x 1)) - f₁ (x 1) * (2 * f₁ (x 1))) / (2 * f (x 1)) ^ 2
  | 2 => (f₁ (x 1) * f₁ (x 1) + f (x 1) * f₂) / 2
  | 3 => -((f₂ * (2 * f (x 1)) - f₁ (x 1) * (2 * f₁ (x 1))) / (2 * f (x 1)) ^ 2)
  | 4 => -(1 * f (x 1) + x 1 * f₁ (x 1)) / (1 - x 2 ^ 2)
  | 5 => -(1 * f (x 1) + x 1 * f₁ (x 1)) * (1 - x 2 ^ 2)
  | 6 => -1 / x 1 ^ 2
  | 0 | 7 | 8 | 9 => 0

/-- Their derivatives along `u`. -/
private def formU (f : ℝ → ℝ) (x : Point) : Fin 10 → ℝ
  | 4 => -(x 1 * f (x 1)) * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2)
  | 5 => -(x 1 * f (x 1)) * -(2 * x 2)
  | 7 => (1 * (1 - x 2 ^ 2) - x 2 * -(2 * x 2)) / (1 - x 2 ^ 2) ^ 2
  | 8 => 1 * (1 - x 2 ^ 2) + x 2 * -(2 * x 2)
  | 9 => -((1 * (1 - x 2 ^ 2) - x 2 * -(2 * x 2)) / (1 - x 2 ^ 2) ^ 2)
  | 0 | 1 | 2 | 3 | 6 => 0

/-- Their derivatives along each coordinate. -/
private def formD (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point) (k : Fin 10) : Fin 4 → ℝ
  | 1 => formR f f₁ f₂ x k
  | 2 => formU f x k
  | 0 | 3 => 0

/-- Away from the centre, the poles and a full shell. -/
structure Regular (f f₁ : ℝ → ℝ) (x : Point) : Prop where
  radius : x 1 ≠ 0
  pole : 1 - x 2 ^ 2 ≠ 0
  full : f (x 1) ≠ 0
  slope : HasDerivAt f (f₁ (x 1)) (x 1)

/-- **Only what is near counts.** Two fields that agree near `x` have the same slope there. -/
theorem pd_congr {F G : Point → ℝ} {x : Point} (i : Fin 4) (h : ∀ᶠ y in 𝓝 x, F y = G y) :
    pd i F x = pd i G x := by
  unfold pd
  apply EventuallyEq.deriv_eq
  have hc : Tendsto (fun s => Function.update x i s) (𝓝 (x i)) (𝓝 x) := by
    have : Continuous fun s : ℝ => Function.update x i s := continuous_const.update i continuous_id
    simpa using this.tendsto (x i)
  exact hc.eventually h

/-- Partial derivatives of the metric: `∂_i g_j`. -/
private def metricD (f f₁ : ℝ → ℝ) (x : Point) : Fin 4 → Fin 4 → ℝ := ![
  ![0, 0, 0, 0],
  ![-f₁ (x 1), -f₁ (x 1) / f (x 1) ^ 2, 2 * x 1 / (1 - x 2 ^ 2), 2 * x 1 * (1 - x 2 ^ 2)],
  ![0, 0, x 1 ^ 2 * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2), x 1 ^ 2 * -(2 * x 2)],
  ![0, 0, 0, 0]]

private theorem square_deriv (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
  simpa [pow_two, two_mul] using (hasDerivAt_id r).fun_mul (hasDerivAt_id r)

private theorem sphere_deriv (u : ℝ) : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * u)) u :=
  (square_deriv u).const_sub 1

private theorem pd_const (F : Point → ℝ) (x : Point) (i : Fin 4)
    (h : ∀ s, F (Function.update x i s) = F x) : pd i F x = 0 := by
  unfold pd
  simp only [h, deriv_const]

private theorem metric_pd (f f₁ : ℝ → ℝ) (x : Point) (h : Regular f f₁ x) (i j : Fin 4) :
    pd i (metric f j) x = metricD f f₁ x i j := by
  obtain ⟨-, hu, hf, hs⟩ := h
  have h10 : deriv (fun s => -f s) (x 1) = -f₁ (x 1) := hs.neg.deriv
  have h11 : deriv (fun s => 1 / f s) (x 1) = -f₁ (x 1) / f (x 1) ^ 2 := by
    simpa only [one_div] using (hs.fun_inv hf).deriv
  have h12 : deriv (fun s => s ^ 2 / (1 - x 2 ^ 2)) (x 1) = 2 * x 1 / (1 - x 2 ^ 2) :=
    ((square_deriv (x 1)).div_const _).deriv
  have h13 : deriv (fun s => s ^ 2 * (1 - x 2 ^ 2)) (x 1) = 2 * x 1 * (1 - x 2 ^ 2) :=
    ((square_deriv (x 1)).mul_const _).deriv
  have h22 : deriv (fun s => x 1 ^ 2 / (1 - s ^ 2)) (x 2) =
      x 1 ^ 2 * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2) := by
    simpa only [div_eq_mul_inv] using (((sphere_deriv (x 2)).fun_inv hu).const_mul (x 1 ^ 2)).deriv
  have h23 : deriv (fun s => x 1 ^ 2 * (1 - s ^ 2)) (x 2) = x 1 ^ 2 * -(2 * x 2) :=
    ((sphere_deriv (x 2)).const_mul (x 1 ^ 2)).deriv
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h10 | exact h11 | exact h12 | exact h13 | exact h22 | exact h23
    | exact pd_const _ _ _ fun _ => rfl


private theorem christoffel_eq (f f₁ : ℝ → ℝ) (x : Point) (h : Regular f f₁ x) (a b c : Fin 4) :
    christoffel (metric f) a b c x = form f f₁ x (kind a b c) := by
  have hp := metric_pd f f₁ x h
  obtain ⟨hr, hu, hf, -⟩ := h
  have hz : ∀ y : ℝ, (0 + 0 - 0) / (2 * y) = 0 := fun y => by simp
  have h0 : (-f₁ (x 1) + 0 - 0) / (2 * -f (x 1)) = f₁ (x 1) / (2 * f (x 1)) := by field_simp; ring
  have h0' : (0 + -f₁ (x 1) - 0) / (2 * -f (x 1)) = f₁ (x 1) / (2 * f (x 1)) := by field_simp; ring
  have h1 : (0 + 0 - -f₁ (x 1)) / (2 * (1 / f (x 1))) = f (x 1) * f₁ (x 1) / 2 := by
    field_simp; ring
  have h2 : (-f₁ (x 1) / f (x 1) ^ 2 + -f₁ (x 1) / f (x 1) ^ 2 - -f₁ (x 1) / f (x 1) ^ 2) /
      (2 * (1 / f (x 1))) = -(f₁ (x 1) / (2 * f (x 1))) := by field_simp; ring
  have h3 : (0 + 0 - 2 * x 1 / (1 - x 2 ^ 2)) / (2 * (1 / f (x 1))) =
      -(x 1 * f (x 1)) / (1 - x 2 ^ 2) := by field_simp; ring
  have h4 : (0 + 0 - 2 * x 1 * (1 - x 2 ^ 2)) / (2 * (1 / f (x 1))) =
      -(x 1 * f (x 1)) * (1 - x 2 ^ 2) := by field_simp; ring
  have h5 : (2 * x 1 / (1 - x 2 ^ 2) + 0 - 0) / (2 * (x 1 ^ 2 / (1 - x 2 ^ 2))) = 1 / x 1 := by
    field_simp; ring
  have h5' : (0 + 2 * x 1 / (1 - x 2 ^ 2) - 0) / (2 * (x 1 ^ 2 / (1 - x 2 ^ 2))) = 1 / x 1 := by
    field_simp; ring
  have h6 : (2 * x 1 * (1 - x 2 ^ 2) + 0 - 0) / (2 * (x 1 ^ 2 * (1 - x 2 ^ 2))) = 1 / x 1 := by
    field_simp; ring
  have h6' : (0 + 2 * x 1 * (1 - x 2 ^ 2) - 0) / (2 * (x 1 ^ 2 * (1 - x 2 ^ 2))) = 1 / x 1 := by
    field_simp; ring
  have h7 : (x 1 ^ 2 * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2) +
      x 1 ^ 2 * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2) -
      x 1 ^ 2 * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2)) / (2 * (x 1 ^ 2 / (1 - x 2 ^ 2))) =
      x 2 / (1 - x 2 ^ 2) := by field_simp; ring
  have h8 : (0 + 0 - x 1 ^ 2 * -(2 * x 2)) / (2 * (x 1 ^ 2 / (1 - x 2 ^ 2))) =
      x 2 * (1 - x 2 ^ 2) := by field_simp; ring
  have h9 : (x 1 ^ 2 * -(2 * x 2) + 0 - 0) / (2 * (x 1 ^ 2 * (1 - x 2 ^ 2))) =
      -(x 2 / (1 - x 2 ^ 2)) := by field_simp; ring
  have h9' : (0 + x 1 ^ 2 * -(2 * x 2) - 0) / (2 * (x 1 ^ 2 * (1 - x 2 ^ 2))) =
      -(x 2 / (1 - x 2 ^ 2)) := by field_simp; ring
  simp only [christoffel, hp]
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | exact hz _ | exact h0 | exact h0' | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    | exact h5' | exact h6 | exact h6' | exact h7 | exact h8 | exact h9 | exact h9'

private theorem regular_near {f f₁ : ℝ → ℝ} {x : Point} (hr : x 1 ≠ 0) (hu : 1 - x 2 ^ 2 ≠ 0)
    (hf : f (x 1) ≠ 0) (hs : ∀ᶠ s in 𝓝 (x 1), HasDerivAt f (f₁ s) s) :
    ∀ᶠ y in 𝓝 x, Regular f f₁ y := by
  have c1 : Continuous fun y : Point => y 1 := continuous_apply 1
  have c2 : Continuous fun y : Point => 1 - y 2 ^ 2 := by fun_prop
  have cf : ContinuousAt (fun y : Point => f (y 1)) x :=
    ContinuousAt.comp (f := fun y : Point => y 1) hs.self_of_nhds.continuousAt c1.continuousAt
  filter_upwards [c1.continuousAt.eventually_ne hr, c2.continuousAt.eventually_ne hu,
    cf.eventually_ne hf, c1.continuousAt.eventually hs] with y h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

private theorem form_radial (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point) (h : Regular f f₁ x)
    (h2 : HasDerivAt f₁ f₂ (x 1)) : ∀ k, pd 1 (fun y => form f f₁ y k) x = formR f f₁ f₂ x k := by
  obtain ⟨hr, -, hf, hs⟩ := h
  have hi : HasDerivAt (fun s : ℝ => s) 1 (x 1) := hasDerivAt_id _
  have hp := h2.fun_div (hs.const_mul 2) (mul_ne_zero two_ne_zero hf)
  have hq := hi.fun_mul hs
  have k6 : deriv (fun s : ℝ => 1 / s) (x 1) = -1 / x 1 ^ 2 := by
    simpa only [one_div] using (hi.fun_inv hr).deriv
  intro k
  match k with
  | 0 | 7 | 8 | 9 => exact pd_const _ _ _ fun _ => rfl
  | 1 => exact hp.deriv
  | 2 => exact ((hs.fun_mul h2).div_const 2).deriv
  | 3 => exact hp.fun_neg.deriv
  | 4 => exact (hq.fun_neg.div_const (1 - x 2 ^ 2)).deriv
  | 5 => exact (hq.fun_neg.mul_const (1 - x 2 ^ 2)).deriv
  | 6 => exact k6

private theorem form_polar (f f₁ : ℝ → ℝ) (x : Point) (hu : 1 - x 2 ^ 2 ≠ 0) :
    ∀ k, pd 2 (fun y => form f f₁ y k) x = formU f x k := by
  have hv := sphere_deriv (x 2)
  have hj : HasDerivAt (fun s : ℝ => s) 1 (x 2) := hasDerivAt_id _
  have hw := hj.fun_div hv hu
  have l4 : deriv (fun s => -(x 1 * f (x 1)) / (1 - s ^ 2)) (x 2) =
      -(x 1 * f (x 1)) * (-(-(2 * x 2)) / (1 - x 2 ^ 2) ^ 2) := by
    simpa only [div_eq_mul_inv] using ((hv.fun_inv hu).const_mul (-(x 1 * f (x 1)))).deriv
  intro k
  match k with
  | 0 | 1 | 2 | 3 | 6 => exact pd_const _ _ _ fun _ => rfl
  | 4 => exact l4
  | 5 => exact (hv.const_mul (-(x 1 * f (x 1)))).deriv
  | 7 => exact hw.deriv
  | 8 => exact (hj.fun_mul hv).deriv
  | 9 => exact hw.fun_neg.deriv

private theorem christoffel_pd (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point)
    (h : ∀ᶠ y in 𝓝 x, Regular f f₁ y) (h2 : HasDerivAt f₁ f₂ (x 1)) (i a b c : Fin 4) :
    pd i (christoffel (metric f) a b c) x = formD f f₁ f₂ x (kind a b c) i := by
  rw [pd_congr i (h.mono fun y hy => christoffel_eq f f₁ y hy a b c)]
  generalize kind a b c = k
  match i with
  | 0 | 3 => exact pd_const _ _ _ fun _ => by cases k using Fin.cases <;> rfl
  | 1 => exact form_radial f f₁ f₂ x h.self_of_nhds h2 k
  | 2 => exact form_polar f f₁ x h.self_of_nhds.pole k

private def ricciDiag (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point) : Fin 4 → ℝ
  | 0 => f (x 1) * (f₂ / 2 + f₁ (x 1) / x 1)
  | 1 => -(f₂ / 2 + f₁ (x 1) / x 1) / f (x 1)
  | 2 => (1 - f (x 1) - x 1 * f₁ (x 1)) / (1 - x 2 ^ 2)
  | 3 => (1 - f (x 1) - x 1 * f₁ (x 1)) * (1 - x 2 ^ 2)

set_option maxHeartbeats 1000000 in
private theorem ricci_eq (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point)
    (h : ∀ᶠ y in 𝓝 x, Regular f f₁ y) (h2 : HasDerivAt f₁ f₂ (x 1)) (b c : Fin 4) :
    ricci (metric f) b c x = if b = c then ricciDiag f f₁ f₂ x b else 0 := by
  have hd := christoffel_pd f f₁ f₂ x h h2
  have hc := christoffel_eq f f₁ x h.self_of_nhds
  obtain ⟨hr, hu, hf, -⟩ := h.self_of_nhds
  simp only [ricci, Fin.sum_univ_four, hd, hc]
  fin_cases b <;> fin_cases c <;>
    simp [kind, form, formR, formU, formD, ricciDiag] <;> field_simp <;> ring

/-- **The Einstein tensor of the metric**, computed from the definitions above. -/
theorem einstein_eq (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Point) (hr : x 1 ≠ 0) (hu : 1 - x 2 ^ 2 ≠ 0)
    (hf : f (x 1) ≠ 0) (h1 : ∀ᶠ s in 𝓝 (x 1), HasDerivAt f (f₁ s) s)
    (h2 : HasDerivAt f₁ f₂ (x 1)) (a b : Fin 4) :
    einstein (metric f) a b x = if a = b then
      (if a = 0 ∨ a = 1 then (x 1 * f₁ (x 1) + f (x 1) - 1) / x 1 ^ 2
        else f₂ / 2 + f₁ (x 1) / x 1) else 0 := by
  have hR := ricci_eq f f₁ f₂ x (regular_near hr hu hf h1) h2
  have g0 : metric f 0 x = -f (x 1) := rfl
  have g1 : metric f 1 x = 1 / f (x 1) := rfl
  have g2 : metric f 2 x = x 1 ^ 2 / (1 - x 2 ^ 2) := rfl
  have g3 : metric f 3 x = x 1 ^ 2 * (1 - x 2 ^ 2) := rfl
  have hs : (∑ c, ricci (metric f) c c x / metric f c x) =
      -(f₂ + 4 * f₁ (x 1) / x 1) + 2 * (1 - f (x 1)) / x 1 ^ 2 := by
    simp only [Fin.sum_univ_four, hR, g0, g1, g2, g3, ite_true, ricciDiag]
    field_simp
    ring
  rw [einstein, hs, hR]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    match a with
    | 0 => rw [g0]; simp [ricciDiag]; field_simp; ring
    | 1 => rw [g1]; simp [ricciDiag]; field_simp; ring
    | 2 => rw [g2]; simp [ricciDiag]; field_simp; ring
    | 3 => rw [g3]; simp [ricciDiag]; field_simp; ring
  · simp [hab]

/-! ## The capacity reading -/

/-- **Light speed and equal shares fix the metric.** `A` is the clock factor `-g_tt` and `B` the
radial factor `g_rr`. If radial light has speed `s` and the two factors are reciprocal, then `A = s`
and `B = 1/s`. -/
theorem metric_forced {A B s : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (light : A = s ^ 2 * B)
    (share : A * B = 1) : A = s ∧ B = 1 / s := by
  have h : (s * B) ^ 2 = 1 := by rw [light] at share; linarith [share]
  have h1 : s * B = 1 := by nlinarith [mul_pos hs hB]
  exact ⟨by rw [light]; nlinarith, by field_simp; linarith⟩

/-- Radial light moves at the free share of capacity, `(ν - K)/ν`. -/
theorem radial_light (ν K v : ℝ) (h : clockSpeed ν K ≠ 0) :
    -clockSpeed ν K + 1 / clockSpeed ν K * v ^ 2 = 0 ↔ v = clockSpeed ν K ∨ v = -clockSpeed ν K := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> intro e
  · field_simp at e; linarith
  · field_simp; linarith

/-- The clock factor is the paper's linear one, exactly: `g_00 = -(1 - K/ν)`. -/
theorem clock_factor (ν K : ℝ) (hν : ν ≠ 0) : g00Linear ν K = -clockSpeed ν K := by
  unfold g00Linear clockSpeed
  field_simp

/-- The metric of a load profile `K`. -/
def capacityMetric (ν : ℝ) (K : ℝ → ℝ) : Fin 4 → Point → ℝ := metric fun r => clockSpeed ν (K r)

/-- **The Einstein tensor is the deficit's own flux.** The time and radial parts read `(r K)'`, and
the angular parts read the Laplacian of `K`. -/
theorem einstein_of_load (ν : ℝ) (hν : ν ≠ 0) (K K₁ : ℝ → ℝ) (K₂ : ℝ) (x : Point) (hr : x 1 ≠ 0)
    (hu : 1 - x 2 ^ 2 ≠ 0) (hf : clockSpeed ν (K (x 1)) ≠ 0)
    (h1 : ∀ᶠ s in 𝓝 (x 1), HasDerivAt K (K₁ s) s) (h2 : HasDerivAt K₁ K₂ (x 1)) (a b : Fin 4) :
    einstein (capacityMetric ν K) a b x = if a = b then
      (if a = 0 ∨ a = 1 then -(K (x 1) + x 1 * K₁ (x 1)) / (ν * x 1 ^ 2)
        else -(K₂ + 2 * K₁ (x 1) / x 1) / (2 * ν)) else 0 := by
  have e := einstein_eq (fun r => clockSpeed ν (K r)) (fun r => -K₁ r / ν) (-K₂ / ν) x hr hu hf
    (h1.mono fun s hs => by
      simpa [clockSpeed] using (hs.const_sub ν).div_const ν) (h2.fun_neg.div_const ν) a b
  rw [capacityMetric, e]
  by_cases hab : a = b
  · by_cases ha : a = 0 ∨ a = 1
    · simp only [hab, ite_true] at ha ⊢
      simp only [ha, ite_true, clockSpeed]
      field_simp
      ring
    · simp only [hab, ite_true] at ha ⊢
      simp only [ha, ite_false]
      field_simp
      ring
  · simp [hab]

/-- **A point load with a uniform background solves Einstein's equations.** For `K/ν = ρ/r + Λr²/3`
the tensor is `G = -Λ` on the diagonal. This is the Schwarzschild–de Sitter metric. -/
theorem point_load (ν : ℝ) (hν : ν ≠ 0) (ρ Λ : ℝ) (x : Point) (hr : x 1 ≠ 0)
    (hu : 1 - x 2 ^ 2 ≠ 0) (hf : clockSpeed ν (ν * (ρ / x 1 + Λ * x 1 ^ 2 / 3)) ≠ 0) (a b : Fin 4) :
    einstein (capacityMetric ν fun r => ν * (ρ / r + Λ * r ^ 2 / 3)) a b x =
      if a = b then -Λ else 0 := by
  have hinv (s : ℝ) (hs : s ≠ 0) : HasDerivAt (fun r : ℝ => ρ / r) (ρ * (-1 / s ^ 2)) s := by
    have hi : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
    simpa only [div_eq_mul_inv] using (hi.fun_inv hs).const_mul ρ
  have hsq (s : ℝ) : HasDerivAt (fun r : ℝ => Λ * r ^ 2 / 3) (Λ * (2 * s) / 3) s :=
    ((square_deriv s).const_mul Λ).div_const 3
  have h1 : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun r => ν * (ρ / r + Λ * r ^ 2 / 3))
      (ν * (ρ * (-1 / s ^ 2) + Λ * (2 * s) / 3)) s := fun s hs =>
    ((hinv s hs).fun_add (hsq s)).const_mul ν
  have h2 : HasDerivAt (fun s => ν * (ρ * (-1 / s ^ 2) + Λ * (2 * s) / 3))
      (ν * (ρ * (2 / x 1 ^ 3) + Λ * 2 / 3)) (x 1) := by
    have p := ((square_deriv (x 1)).fun_inv (pow_ne_zero 2 hr)).const_mul (-ρ)
    have q := (((hasDerivAt_id (x 1)).const_mul (2 : ℝ)).const_mul Λ).div_const 3
    have t := (p.fun_add q).const_mul ν
    refine (t.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun s => by simp [div_eq_mul_inv]
    · field_simp
  rw [einstein_of_load ν hν _ _ _ x hr hu hf ((eventually_ne_nhds hr).mono h1) h2]
  by_cases hab : a = b
  · by_cases ha : a = 0 ∨ a = 1
    · simp only [hab, ite_true] at ha ⊢
      simp only [ha, ite_true]
      field_simp
      ring
    · simp only [hab, ite_true] at ha ⊢
      simp only [ha, ite_false]
      field_simp
      ring
  · simp [hab]

/-- **A point load alone solves the vacuum equations** (Schwarzschild). -/
theorem schwarzschild (ν : ℝ) (hν : ν ≠ 0) (ρ : ℝ) (x : Point) (hr : x 1 ≠ 0)
    (hu : 1 - x 2 ^ 2 ≠ 0) (hf : clockSpeed ν (ν * (ρ / x 1)) ≠ 0) (a b : Fin 4) :
    einstein (capacityMetric ν fun r => ν * (ρ / r)) a b x = 0 := by
  have h := point_load ν hν ρ 0 x hr hu (by simpa using hf) a b
  simpa using h

/-- **Conserved flux leaves only that profile.** If the same flux `4πνρ` crosses every sphere outside
`R` and the load dies away, then `K/ν = ρ/r`. -/
theorem conserved_flux_profile (ν ρ R : ℝ) (hR : 0 < R) (K K₁ : ℝ → ℝ)
    (h : ∀ r ∈ Set.Ioi R, HasDerivAt K (K₁ r) r) (flux : ∀ r ∈ Set.Ioi R, r ^ 2 * K₁ r = -(ν * ρ))
    (away : Tendsto K atTop (𝓝 0)) : ∀ r ∈ Set.Ioi R, K r = ν * (ρ / r) := by
  have hd : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => K s - ν * ρ * s⁻¹) 0 r := fun r hr => by
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    refine ((h r hr).fun_sub (((hasDerivAt_id r).fun_inv hr0).const_mul (ν * ρ))).congr_deriv ?_
    have := flux r hr
    simp only [id]
    field_simp
    linarith
  have hc : ∀ r ∈ Set.Ioi R, ∀ s ∈ Set.Ioi R, K r - ν * ρ * r⁻¹ = K s - ν * ρ * s⁻¹ := by
    intro r hr s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t _ => by simp) (convex_Ioi R) hs hr
    simpa [sub_eq_zero] using this
  intro r hr
  have hl : Tendsto (fun s => K s - ν * ρ * s⁻¹) atTop (𝓝 0) := by
    simpa using away.sub (tendsto_inv_atTop_zero.const_mul (ν * ρ))
  have hk : Tendsto (fun s => K s - ν * ρ * s⁻¹) atTop (𝓝 (K r - ν * ρ * r⁻¹)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop R).mono fun s hs => hc r hr s hs)
  have := tendsto_nhds_unique hk hl
  rw [div_eq_mul_inv, ← mul_assoc]
  linarith

/-- **The horizon is where capacity is full**: radial light stops exactly at `r = ρ`. -/
theorem light_stops_iff (ν ρ r : ℝ) (hν : ν ≠ 0) (hr : r ≠ 0) :
    clockSpeed ν (ν * (ρ / r)) = 0 ↔ r = ρ := by
  unfold clockSpeed
  rw [div_eq_zero_iff, or_iff_left hν, sub_eq_zero]
  constructor <;> intro h
  · field_simp at h; exact h
  · subst h; field_simp

/-- **A closed lattice must balance a load.** If the field answers a source less a uniform
background, the background is the source spread evenly over all sites. `lap` is minus the continuum
Laplacian, and in `point_load` the Laplacian of `K/ν` away from the centre is `2Λ`. So the background
is `2Λ`, positive for a positive load. -/
theorem closed_background {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (e : Fin 3 → Equiv.Perm X)
    (φ source : X → ℝ) (background : ℝ)
    (h : ∀ x, ResponseLaw.lap e φ x = source x - background) :
    background = (∑ x, source x) / Fintype.card X := by
  have hz := ResponseLaw.lap_sum_zero e φ
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff hc]
  linarith

end E8Action.CapacityMetric
