import E8Action.ClassicalYangMills
import E8Action.ConnectionRegularity
import E8Action.GaugeContinuum
import E8Action.ResponseLaw
import E8Action.TorusFlux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Maxwell's equations on the lattice and their continuum form

For `U(1)` link phases `θ_μ(x)` on a lattice, the plaquette phase
`F_{μν}(x) = θ_μ(x) + θ_ν(x+e_μ) − θ_μ(x+e_ν) − θ_ν(x)` satisfies, for every
configuration of link phases:

* `bianchi` — the exact finite-difference coboundary identity;
* `faraday` — the exact lattice Faraday law (time difference of magnetic flux plus
  discrete curl of electric flux vanishes);
* `no_magnetic_charge` — the exact lattice divergence of the plaquette magnetic flux
  vanishes.

The sourced pair is the Euler–Lagrange condition of the lattice gauge action. For the
Wilson action `½ Σ_{xμν}(1 − cos F_{μν})` and the quadratic small-field action
`¼ Σ_{xμν} F_{μν}²`, `hasDerivAt_wilson`, `hasDerivAt_quadratic`, and
`stationary_quadratic_gauss_ampere` prove that stationarity under arbitrary small link
changes with source coupling is exactly the lattice Gauss–Ampère equation
`Gauss/Ampère = source` (the Wilson action uses `sin F`; the quadratic action uses `F`).
`source_conserved_of_divF`, `source_conserved_of_divSin`, and
`sum_source_zero_of_divF` derive exact lattice current conservation and total source
neutrality from the antisymmetric flux; `static_gauss_neutral_via_ResponseLaw` records the
same static neutrality through `ResponseLaw.response_source_neutral`.

For smooth continuum fields, `continuum_field_eq_fieldStrength` identifies the continuum
field with `VaryingFields.fieldStrength` (the `ClassicalYangMills` curvature convention),
`continuum_bianchi'` and `continuum_no_magnetic_charge` give the usual continuum
Bianchi/Faraday/no-magnetic-charge equations, and `continuum_gauss_ampere_components`
gives the continuum Gauss and Ampère equations from the div–curl equation.
`continuum_wilson_density_limit` uses `GaugeContinuum.scaled_error` to propagate
convergence of scaled plaquette phases to the canonical Maxwell density.

**Sourced continuum equation.** Using uniform second-order Taylor bounds for the scalar
potential components (derived from `C³` smoothness via `ConnectionRegularity.c2_data`),
`divSin_smooth_limit` and `divSin_smooth_limit_c3` prove
`∀ μ, Tendsto (fun h => divSin unitSite (smoothPhase h a) μ 0 / h^3) (𝓝[≠] 0)
  (𝓝 (continuumDivergence da dda 0 μ))`.
Consequently `continuum_sourced_maxwell_smooth` gives the sourced continuum equation
without any separate scaled-divergence hypothesis, using
`continuum_sourced_of_lattice_limits`. The cubic substrate geometry and unit spacing
remain hypotheses; no measured constants are used.
-/

noncomputable section
open Real Complex Filter Topology
open scoped BigOperators

namespace E8Action.MaxwellLattice

section Lattice
variable {α : Type*} [AddCommGroup α]

/-- Link phase from `x` to `x + e μ`. -/
def linkPhase (θ : Fin 4 → α → ℝ) (μ : Fin 4) (x : α) : ℝ := θ μ x

/-- Oriented plaquette phase at `x` in the `(μ,ν)` plane. -/
def plaquette (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (μ ν : Fin 4) (x : α) : ℝ :=
  θ μ x + θ ν (x + e μ) - θ μ (x + e ν) - θ ν x

lemma plaquette_antisymm (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (μ ν : Fin 4) (x : α) :
    plaquette e θ ν μ x = - plaquette e θ μ ν x := by
  unfold plaquette
  ring

lemma plaquette_self (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (μ : Fin 4) (x : α) :
    plaquette e θ μ μ x = 0 := by
  unfold plaquette
  ring

/-- **Exact lattice Bianchi identity**: the finite-difference coboundary of the plaquette
phase vanishes identically for every link-phase configuration. -/
lemma bianchi (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (μ ν κ : Fin 4) (x : α) :
    (plaquette e θ μ ν (x + e κ) - plaquette e θ μ ν x) +
      (plaquette e θ ν κ (x + e μ) - plaquette e θ ν κ x) +
      (plaquette e θ κ μ (x + e ν) - plaquette e θ κ μ x) = 0 := by
  unfold plaquette
  abel_nf

/-- Spatial indices `1,2,3` inside `Fin 4`. -/
def sp : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3

def magnetic (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) : Fin 3 → α → ℝ
  | 0 => fun x => plaquette e θ 2 3 x
  | 1 => fun x => plaquette e θ 3 1 x
  | 2 => fun x => plaquette e θ 1 2 x

def electric (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (i : Fin 3) (x : α) : ℝ :=
  - plaquette e θ 0 (sp i) x

/-- **No magnetic charge**: the exact lattice divergence of the plaquette magnetic flux is zero. -/
theorem no_magnetic_charge (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (x : α) :
    (magnetic e θ 0 (x + e 1) - magnetic e θ 0 x) +
      (magnetic e θ 1 (x + e 2) - magnetic e θ 1 x) +
      (magnetic e θ 2 (x + e 3) - magnetic e θ 2 x) = 0 := by
  simpa [magnetic] using
    bianchi e θ 2 3 1 x

/-- Discrete curl of the electric components, with spatial coordinates `1,2,3`
matching `Fin 3` indices `0,1,2`. -/
def curlE (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) : Fin 3 → α → ℝ
  | 0 => fun x =>
      (electric e θ 2 (x + e 2) - electric e θ 2 x) -
        (electric e θ 1 (x + e 3) - electric e θ 1 x)
  | 1 => fun x =>
      (electric e θ 0 (x + e 3) - electric e θ 0 x) -
        (electric e θ 2 (x + e 1) - electric e θ 2 x)
  | 2 => fun x =>
      (electric e θ 1 (x + e 1) - electric e θ 1 x) -
        (electric e θ 0 (x + e 2) - electric e θ 0 x)

/-- **Exact lattice Faraday law**: time difference of magnetic flux plus discrete curl
of the electric flux vanishes for every `U(1)` link-phase configuration. -/
theorem faraday (e : Fin 4 → α) (θ : Fin 4 → α → ℝ) (k : Fin 3) (x : α) :
    (magnetic e θ k (x + e 0) - magnetic e θ k x) + curlE e θ k x = 0 := by
  fin_cases k
  · have h := bianchi e θ 2 3 0 x
    simp only [magnetic, curlE, electric, sp] at h ⊢
    rw [plaquette_antisymm e θ 0 3 (x + e 2), plaquette_antisymm e θ 0 3 x] at h
    linarith
  · have h := bianchi e θ 3 1 0 x
    simp only [magnetic, curlE, electric, sp] at h ⊢
    rw [plaquette_antisymm e θ 0 1 (x + e 3), plaquette_antisymm e θ 0 1 x] at h
    linarith
  · have h := bianchi e θ 1 2 0 x
    simp only [magnetic, curlE, electric, sp] at h ⊢
    rw [plaquette_antisymm e θ 0 2 (x + e 1), plaquette_antisymm e θ 0 2 x] at h
    linarith

end Lattice

section Action
variable {α : Type*} [AddCommGroup α] [Fintype α] (e : Fin 4 → α)

/-- The Wilson lattice gauge action for `U(1)` link phases on a finite torus:
`½ ∑_{x,μ,ν} (1 − cos F_{μν}(x))`.  The ordered sum counts each plane twice, so this is
one cosine term per unoriented plaquette. -/
def wilsonAction (θ : Fin 4 → α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
    (1 - Real.cos (plaquette e θ μ ν x))

/-- The quadratic (small-field) gauge action `¼ ∑_{x,μ,ν} F_{μν}(x)^2`. -/
def quadraticAction (θ : Fin 4 → α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
    ((plaquette e θ μ ν x) ^ 2 / 2)

/-- Coupling of the link phases to a fixed lattice source (4-current) `j`. -/
def sourceCoupling (j : Fin 4 → α → ℝ) (θ : Fin 4 → α → ℝ) : ℝ :=
  - ∑ x : α, ∑ μ : Fin 4, j μ x * θ μ x

def totalAction (j : Fin 4 → α → ℝ) (θ : Fin 4 → α → ℝ) : ℝ :=
  wilsonAction e θ + sourceCoupling j θ

def perturb (θ η : Fin 4 → α → ℝ) (t : ℝ) : Fin 4 → α → ℝ :=
  fun μ x => θ μ x + t * η μ x

lemma plaquette_perturb (θ η : Fin 4 → α → ℝ) (t : ℝ) (μ ν : Fin 4) (x : α) :
    plaquette e (perturb θ η t) μ ν x =
      plaquette e θ μ ν x +
        t * (η μ x + η ν (x + e μ) - η μ (x + e ν) - η ν x) := by
  unfold plaquette perturb
  ring

def dPlaquette (η : Fin 4 → α → ℝ) (μ ν : Fin 4) (x : α) : ℝ :=
  η μ x + η ν (x + e μ) - η μ (x + e ν) - η ν x

def dWilson (θ η : Fin 4 → α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
    Real.sin (plaquette e θ μ ν x) * dPlaquette e η μ ν x

def dQuadratic (θ η : Fin 4 → α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
    plaquette e θ μ ν x * dPlaquette e η μ ν x

def dSource (j η : Fin 4 → α → ℝ) : ℝ :=
  - ∑ x : α, ∑ μ : Fin 4, j μ x * η μ x

lemma hasDerivAt_one_sub_cos_affine (F d : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.cos (F + t * d)) (Real.sin F * d) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * d) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d
  have hlin : HasDerivAt (fun t : ℝ => F + t * d) d 0 :=
    h1.const_add F
  have hcos := hlin.cos
  have hneg := HasDerivAt.const_sub (1 : ℝ) hcos
  have hval : -(-Real.sin (F + (0 : ℝ) * d) * d) = Real.sin F * d := by
    simp
  rw [hval] at hneg
  exact hneg

lemma hasDerivAt_wilson (θ η : Fin 4 → α → ℝ) :
    HasDerivAt (fun t : ℝ => wilsonAction e (perturb θ η t)) (dWilson e θ η) 0 := by
  unfold wilsonAction dWilson
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (1 - Real.cos (plaquette e (perturb θ η t) μ ν x)))
      (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Real.sin (plaquette e θ μ ν x) * dPlaquette e η μ ν x) 0 := by
    apply HasDerivAt.fun_sum
    intro x hx
    apply HasDerivAt.fun_sum
    intro μ hμ
    apply HasDerivAt.fun_sum
    intro ν hν
    have hfun : (fun t : ℝ => 1 - Real.cos (plaquette e (perturb θ η t) μ ν x)) =
        fun t : ℝ => 1 - Real.cos (plaquette e θ μ ν x +
          t * dPlaquette e η μ ν x) := by
      funext t
      simp [plaquette_perturb, dPlaquette]
    rw [hfun]
    exact hasDerivAt_one_sub_cos_affine (plaquette e θ μ ν x) (dPlaquette e η μ ν x)
  have h := hsum.const_mul (1 / 2 : ℝ)
  convert h using 1

lemma hasDerivAt_quadratic (θ η : Fin 4 → α → ℝ) :
    HasDerivAt (fun t : ℝ => quadraticAction e (perturb θ η t)) (dQuadratic e θ η) 0 := by
  unfold quadraticAction dQuadratic
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (((plaquette e (perturb θ η t) μ ν x) ^ 2) / 2))
      (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
        plaquette e θ μ ν x * dPlaquette e η μ ν x) 0 := by
    apply HasDerivAt.fun_sum
    intro x hx
    apply HasDerivAt.fun_sum
    intro μ hμ
    apply HasDerivAt.fun_sum
    intro ν hν
    have hfun : (fun t : ℝ =>
        (((plaquette e (perturb θ η t) μ ν x) ^ 2) / 2)) =
        fun t : ℝ => ((plaquette e θ μ ν x +
          t * dPlaquette e η μ ν x) ^ 2) / 2 := by
      funext t
      simp [plaquette_perturb, dPlaquette]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => t * dPlaquette e η μ ν x)
        (dPlaquette e η μ ν x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dPlaquette e η μ ν x)
    have hlin : HasDerivAt
        (fun t : ℝ => plaquette e θ μ ν x + t * dPlaquette e η μ ν x)
        (dPlaquette e η μ ν x) 0 := h1.const_add (plaquette e θ μ ν x)
    have hpow : HasDerivAt
        (fun t : ℝ => (plaquette e θ μ ν x + t * dPlaquette e η μ ν x) ^ 2)
        (2 * plaquette e θ μ ν x * dPlaquette e η μ ν x) 0 := by
      have h0 := hlin.pow 2
      convert h0 using 1
      norm_num
    have hdiv := hpow.div_const 2
    have hval : (2 * plaquette e θ μ ν x * dPlaquette e η μ ν x) / 2 =
        plaquette e θ μ ν x * dPlaquette e η μ ν x := by ring
    rw [hval] at hdiv
    exact hdiv
  have h := hsum.const_mul (1 / 2 : ℝ)
  convert h using 1

lemma hasDerivAt_sourceCoupling (j θ η : Fin 4 → α → ℝ) :
    HasDerivAt (fun t : ℝ => sourceCoupling j (perturb θ η t))
      (dSource j η) 0 := by
  unfold sourceCoupling dSource perturb
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ x : α, ∑ μ : Fin 4, j μ x * (θ μ x + t * η μ x))
      (∑ x : α, ∑ μ : Fin 4, j μ x * η μ x) 0 := by
    apply HasDerivAt.fun_sum
    intro x hx
    apply HasDerivAt.fun_sum
    intro μ hμ
    have h1 : HasDerivAt (fun t : ℝ => t * η μ x) (η μ x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (η μ x)
    have hlin : HasDerivAt (fun t : ℝ => θ μ x + t * η μ x) (η μ x) 0 :=
      h1.const_add (θ μ x)
    exact hlin.const_mul (j μ x)
  have h := hsum.neg
  convert h using 1

lemma sum_shift (f : α → ℝ) (a : α) :
    (∑ x : α, f (x + a)) = ∑ x : α, f x := by
  simpa [Equiv.addRight] using (Equiv.sum_comp (Equiv.addRight a) f)

lemma sum_shift_left (f : α → ℝ) (a : α) :
    (∑ x : α, f (a + x)) = ∑ x : α, f x := by
  simpa [Equiv.addLeft] using (Equiv.sum_comp (Equiv.addLeft a) f)

def divOf (S : Fin 4 → Fin 4 → α → ℝ) (μ : Fin 4) (x : α) : ℝ :=
  ∑ ν : Fin 4, (S μ ν x - S μ ν (x - e ν))

lemma sum_fin4_swap (f : Fin 4 → Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, f ν μ := by
  rw [Finset.sum_comm]

lemma linear_divergence (S : Fin 4 → Fin 4 → α → ℝ)
    (hS : ∀ μ ν x, S ν μ x = - S μ ν x) (η : Fin 4 → α → ℝ) :
    (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
      S μ ν x * dPlaquette e η μ ν x =
    ∑ x : α, ∑ μ : Fin 4, η μ x * divOf e S μ x := by
  let A : ℝ := ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η μ x * S μ ν x
  let B : ℝ := ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η μ (x + e ν) * S μ ν x
  let C : ℝ := ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η ν (x + e μ) * S μ ν x
  let D : ℝ := ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η ν x * S μ ν x
  have hL0 : (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
      S μ ν x * dPlaquette e η μ ν x) = A + C - B - D := by
    dsimp [A, B, C, D]
    calc
      (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
          S μ ν x * dPlaquette e η μ ν x) =
          ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (η μ x * S μ ν x + η ν (x + e μ) * S μ ν x -
              η μ (x + e ν) * S μ ν x - η ν x * S μ ν x) := by
        apply Finset.sum_congr rfl; intro x hx
        apply Finset.sum_congr rfl; intro μ hμ
        apply Finset.sum_congr rfl; intro ν hν
        unfold dPlaquette
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hL : (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
      S μ ν x * dPlaquette e η μ ν x = (1 / 2 : ℝ) * (A + C - B - D) := by
    rw [hL0]
  have hR : (∑ x : α, ∑ μ : Fin 4, η μ x * divOf e S μ x) = A - B := by
    dsimp [A, B]
    unfold divOf
    have h1 : (∑ x : α, ∑ μ : Fin 4, η μ x *
        ∑ ν : Fin 4, (S μ ν x - S μ ν (x - e ν))) =
        (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η μ x * S μ ν x) -
        (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η μ x * S μ ν (x - e ν)) := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [h1]
    have hshift : (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
        η μ x * S μ ν (x - e ν)) =
        ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
          η μ (x + e ν) * S μ ν x := by
      calc
        (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
            η μ x * S μ ν (x - e ν)) =
            ∑ μ : Fin 4, ∑ x : α, ∑ ν : Fin 4,
              η μ x * S μ ν (x - e ν) := by rw [Finset.sum_comm]
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : α,
              η μ x * S μ ν (x - e ν) := by
          apply Finset.sum_congr rfl; intro μ hμ
          rw [Finset.sum_comm]
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : α,
              η μ (x + e ν) * S μ ν x := by
          apply Finset.sum_congr rfl; intro μ hμ
          apply Finset.sum_congr rfl; intro ν hν
          have h := sum_shift (fun y : α => η μ (y + e ν) * S μ ν y) (- e ν)
          simpa [sub_eq_add_neg] using h
        _ = ∑ μ : Fin 4, ∑ x : α, ∑ ν : Fin 4,
              η μ (x + e ν) * S μ ν x := by
          apply Finset.sum_congr rfl; intro μ hμ
          rw [Finset.sum_comm]
        _ = ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
              η μ (x + e ν) * S μ ν x := by rw [Finset.sum_comm]
    rw [hshift]
  have hC : C = -B := by
    dsimp [C, B]
    calc
      (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η ν (x + e μ) * S μ ν x) =
          ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η μ (x + e ν) * S ν μ x := by
        apply Finset.sum_congr rfl; intro x hx
        exact sum_fin4_swap (fun μ ν => η ν (x + e μ) * S μ ν x)
      _ = ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
          -(η μ (x + e ν) * S μ ν x) := by
        apply Finset.sum_congr rfl; intro x hx
        apply Finset.sum_congr rfl; intro μ hμ
        apply Finset.sum_congr rfl; intro ν hν
        rw [hS μ ν x]
        ring
      _ = - (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
          η μ (x + e ν) * S μ ν x) := by
        simp_rw [Finset.sum_neg_distrib]
  have hD : D = -A := by
    dsimp [D, A]
    calc
      (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η ν x * S μ ν x) =
          ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4, η μ x * S ν μ x := by
        apply Finset.sum_congr rfl; intro x hx
        exact sum_fin4_swap (fun μ ν => η ν x * S μ ν x)
      _ = ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
          -(η μ x * S μ ν x) := by
        apply Finset.sum_congr rfl; intro x hx
        apply Finset.sum_congr rfl; intro μ hμ
        apply Finset.sum_congr rfl; intro ν hν
        rw [hS μ ν x]
        ring
      _ = - (∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
          η μ x * S μ ν x) := by
        simp_rw [Finset.sum_neg_distrib]
  calc
    (1 / 2 : ℝ) * ∑ x : α, ∑ μ : Fin 4, ∑ ν : Fin 4,
        S μ ν x * dPlaquette e η μ ν x = (1 / 2 : ℝ) * (A + C - B - D) := hL
    _ = A - B := by rw [hC, hD]; ring
    _ = ∑ x : α, ∑ μ : Fin 4, η μ x * divOf e S μ x := hR.symm

lemma plaquette_antisymm_sin (θ : Fin 4 → α → ℝ) (μ ν : Fin 4) (x : α) :
    Real.sin (plaquette e θ ν μ x) = - Real.sin (plaquette e θ μ ν x) := by
  rw [plaquette_antisymm, Real.sin_neg]

def divSin (θ : Fin 4 → α → ℝ) (μ : Fin 4) (x : α) : ℝ :=
  divOf e (fun μ ν x => Real.sin (plaquette e θ μ ν x)) μ x

def divF (θ : Fin 4 → α → ℝ) (μ : Fin 4) (x : α) : ℝ :=
  divOf e (fun μ ν x => plaquette e θ μ ν x) μ x

lemma dWilson_eq_divSin (θ η : Fin 4 → α → ℝ) :
    dWilson e θ η = ∑ x : α, ∑ μ : Fin 4, η μ x * divSin e θ μ x := by
  unfold dWilson
  exact linear_divergence e (fun μ ν x => Real.sin (plaquette e θ μ ν x))
    (fun μ ν x => plaquette_antisymm_sin e θ μ ν x) η

lemma dQuadratic_eq_divF (θ η : Fin 4 → α → ℝ) :
    dQuadratic e θ η = ∑ x : α, ∑ μ : Fin 4, η μ x * divF e θ μ x := by
  unfold dQuadratic
  exact linear_divergence e (fun μ ν x => plaquette e θ μ ν x)
    (fun μ ν x => plaquette_antisymm e θ μ ν x) η

lemma sourceTerm_eq (j η : Fin 4 → α → ℝ) :
    dSource j η = - ∑ x : α, ∑ μ : Fin 4, η μ x * j μ x := by
  unfold dSource
  congr 1
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro μ hμ
  ring

lemma totalVariation_eq (θ j : Fin 4 → α → ℝ) (η : Fin 4 → α → ℝ) :
    dWilson e θ η + dSource j η =
      ∑ x : α, ∑ μ : Fin 4, η μ x * (divSin e θ μ x - j μ x) := by
  rw [dWilson_eq_divSin, sourceTerm_eq]
  have hsub : (∑ x : α, ∑ μ : Fin 4, η μ x * (divSin e θ μ x - j μ x)) =
      (∑ x : α, ∑ μ : Fin 4, η μ x * divSin e θ μ x) -
      (∑ x : α, ∑ μ : Fin 4, η μ x * j μ x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  ring

lemma totalVariation_quadratic_eq (θ j : Fin 4 → α → ℝ) (η : Fin 4 → α → ℝ) :
    dQuadratic e θ η + dSource j η =
      ∑ x : α, ∑ μ : Fin 4, η μ x * (divF e θ μ x - j μ x) := by
  rw [dQuadratic_eq_divF, sourceTerm_eq]
  have hsub : (∑ x : α, ∑ μ : Fin 4, η μ x * (divF e θ μ x - j μ x)) =
      (∑ x : α, ∑ μ : Fin 4, η μ x * divF e θ μ x) -
      (∑ x : α, ∑ μ : Fin 4, η μ x * j μ x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  ring

lemma hasDerivAt_totalAction (j θ η : Fin 4 → α → ℝ) :
    HasDerivAt (fun t : ℝ => totalAction e j (perturb θ η t))
      (dWilson e θ η + dSource j η) 0 := by
  unfold totalAction
  exact (hasDerivAt_wilson e θ η).add (hasDerivAt_sourceCoupling j θ η)

lemma total_variation_zero_iff_divSin (θ j : Fin 4 → α → ℝ) :
    (∀ η : Fin 4 → α → ℝ, dWilson e θ η + dSource j η = 0) ↔
      ∀ x : α, ∀ μ : Fin 4, divSin e θ μ x = j μ x := by
  constructor
  · intro h x μ
    classical
    let η : Fin 4 → α → ℝ := fun ν y => if ν = μ ∧ y = x then 1 else 0
    have hη := h η
    rw [totalVariation_eq] at hη
    have hsum : (∑ y : α, ∑ ν : Fin 4,
        η ν y * (divSin e θ ν y - j ν y)) =
        divSin e θ μ x - j μ x := by
      dsimp [η]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single μ]
        · simp
        · intro ν hν hνne
          simp [hνne]
        · intro hμnot
          exfalso; exact hμnot (Finset.mem_univ μ)
      · intro y hy hyne
        apply Finset.sum_eq_zero
        intro ν hν
        simp [hyne]
      · intro hxnot
        exfalso; exact hxnot (Finset.mem_univ x)
    rw [hsum] at hη
    exact sub_eq_zero.mp hη
  · intro hloc η
    rw [totalVariation_eq]
    apply Finset.sum_eq_zero; intro x hx
    apply Finset.sum_eq_zero; intro μ hμ
    rw [hloc x μ]
    ring

lemma total_variation_zero_iff_divF (θ j : Fin 4 → α → ℝ) :
    (∀ η : Fin 4 → α → ℝ, dQuadratic e θ η + dSource j η = 0) ↔
      ∀ x : α, ∀ μ : Fin 4, divF e θ μ x = j μ x := by
  constructor
  · intro h x μ
    classical
    let η : Fin 4 → α → ℝ := fun ν y => if ν = μ ∧ y = x then 1 else 0
    have hη := h η
    rw [totalVariation_quadratic_eq] at hη
    have hsum : (∑ y : α, ∑ ν : Fin 4,
        η ν y * (divF e θ ν y - j ν y)) =
        divF e θ μ x - j μ x := by
      dsimp [η]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single μ]
        · simp
        · intro ν hν hνne
          simp [hνne]
        · intro hμnot
          exfalso; exact hμnot (Finset.mem_univ μ)
      · intro y hy hyne
        apply Finset.sum_eq_zero
        intro ν hν
        simp [hyne]
      · intro hxnot
        exfalso; exact hxnot (Finset.mem_univ x)
    rw [hsum] at hη
    exact sub_eq_zero.mp hη
  · intro hloc η
    rw [totalVariation_quadratic_eq]
    apply Finset.sum_eq_zero; intro x hx
    apply Finset.sum_eq_zero; intro μ hμ
    rw [hloc x μ]
    ring

/-- Backward lattice difference. -/
def dback (f : α → ℝ) (v : α) (x : α) : ℝ := f x - f (x - v)

/-- Backward-difference lattice curl of the magnetic flux. -/
def curlBback (θ : Fin 4 → α → ℝ) : Fin 3 → α → ℝ
  | 0 => fun x =>
      dback (magnetic e θ 2) (e 2) x - dback (magnetic e θ 1) (e 3) x
  | 1 => fun x =>
      dback (magnetic e θ 0) (e 3) x - dback (magnetic e θ 2) (e 1) x
  | 2 => fun x =>
      dback (magnetic e θ 1) (e 1) x - dback (magnetic e θ 0) (e 2) x

/-- Lattice Gauss source from the electric flux (backward divergence). -/
def gaussSource (θ : Fin 4 → α → ℝ) (x : α) : ℝ :=
  - ∑ i : Fin 3, dback (electric e θ i) (e (sp i)) x

/-- Lattice Ampère displacement-plus-curl expression for the spatial current. -/
def ampereSource (θ : Fin 4 → α → ℝ) (i : Fin 3) (x : α) : ℝ :=
  dback (electric e θ i) (e 0) x + curlBback e θ i x

lemma divF_zero (θ : Fin 4 → α → ℝ) (x : α) :
    divF e θ 0 x = gaussSource e θ x := by
  unfold divF divOf gaussSource dback
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  have h0 : plaquette e θ 0 0 x - plaquette e θ 0 0 (x - e 0) = 0 := by
    rw [plaquette_self e θ 0 x, plaquette_self e θ 0 (x - e 0)]
    ring
  have h1 : plaquette e θ 0 1 x - plaquette e θ 0 1 (x - e 1) =
      - (electric e θ 0 x - electric e θ 0 (x - e (sp 0))) := by
    simp only [sp, electric, plaquette, sub_eq_add_neg]
    abel
  have h2 : plaquette e θ 0 2 x - plaquette e θ 0 2 (x - e 2) =
      - (electric e θ 1 x - electric e θ 1 (x - e (sp 1))) := by
    simp only [sp, electric, plaquette, sub_eq_add_neg]
    abel
  have h3 : plaquette e θ 0 3 x - plaquette e θ 0 3 (x - e 3) =
      - (electric e θ 2 x - electric e θ 2 (x - e (sp 2))) := by
    simp only [sp, electric, plaquette, sub_eq_add_neg]
    abel
  rw [h0, h1, h2, h3]
  ring

lemma divF_spatial_zero (θ : Fin 4 → α → ℝ) (x : α) :
    divF e θ 1 x = ampereSource e θ 0 x := by
  unfold divF divOf ampereSource curlBback dback magnetic
  rw [Fin.sum_univ_four]
  have h0 : plaquette e θ 1 0 x - plaquette e θ 1 0 (x - e 0) =
      electric e θ 0 x - electric e θ 0 (x - e 0) := by
    have h := plaquette_antisymm e θ 0 1 x
    have h' := plaquette_antisymm e θ 0 1 (x - e 0)
    unfold electric
    simp only [sp]
    linarith
  have h1 : plaquette e θ 1 1 x - plaquette e θ 1 1 (x - e 1) = 0 := by
    rw [plaquette_self e θ 1 x, plaquette_self e θ 1 (x - e 1)]
    ring
  have h2 : plaquette e θ 1 2 x - plaquette e θ 1 2 (x - e 2) =
      plaquette e θ 1 2 x - plaquette e θ 1 2 (x - e 2) := rfl
  have h3 : plaquette e θ 1 3 x - plaquette e θ 1 3 (x - e 3) =
      - (plaquette e θ 3 1 x - plaquette e θ 3 1 (x - e 3)) := by
    rw [plaquette_antisymm e θ 1 3 x, plaquette_antisymm e θ 1 3 (x - e 3)]
    ring
  rw [h0, h1, h2, h3]
  ring

lemma divF_spatial_one (θ : Fin 4 → α → ℝ) (x : α) :
    divF e θ 2 x = ampereSource e θ 1 x := by
  unfold divF divOf ampereSource curlBback dback magnetic
  rw [Fin.sum_univ_four]
  have h0 : plaquette e θ 2 0 x - plaquette e θ 2 0 (x - e 0) =
      electric e θ 1 x - electric e θ 1 (x - e 0) := by
    have h := plaquette_antisymm e θ 0 2 x
    have h' := plaquette_antisymm e θ 0 2 (x - e 0)
    unfold electric
    simp only [sp]
    linarith
  have h1 : plaquette e θ 2 1 x - plaquette e θ 2 1 (x - e 1) =
      - (plaquette e θ 1 2 x - plaquette e θ 1 2 (x - e 1)) := by
    rw [plaquette_antisymm e θ 2 1 x, plaquette_antisymm e θ 2 1 (x - e 1)]
    ring
  have h2 : plaquette e θ 2 2 x - plaquette e θ 2 2 (x - e 2) = 0 := by
    rw [plaquette_self e θ 2 x, plaquette_self e θ 2 (x - e 2)]
    ring
  have h3 : plaquette e θ 2 3 x - plaquette e θ 2 3 (x - e 3) =
      plaquette e θ 2 3 x - plaquette e θ 2 3 (x - e 3) := rfl
  rw [h0, h1, h2, h3]
  ring

lemma divF_spatial_two (θ : Fin 4 → α → ℝ) (x : α) :
    divF e θ 3 x = ampereSource e θ 2 x := by
  unfold divF divOf ampereSource curlBback dback magnetic
  rw [Fin.sum_univ_four]
  have h0 : plaquette e θ 3 0 x - plaquette e θ 3 0 (x - e 0) =
      electric e θ 2 x - electric e θ 2 (x - e 0) := by
    have h := plaquette_antisymm e θ 0 3 x
    have h' := plaquette_antisymm e θ 0 3 (x - e 0)
    unfold electric
    simp only [sp]
    linarith
  have h1 : plaquette e θ 3 1 x - plaquette e θ 3 1 (x - e 1) =
      plaquette e θ 3 1 x - plaquette e θ 3 1 (x - e 1) := rfl
  have h2 : plaquette e θ 3 2 x - plaquette e θ 3 2 (x - e 2) =
      - (plaquette e θ 2 3 x - plaquette e θ 2 3 (x - e 2)) := by
    rw [plaquette_antisymm e θ 3 2 x, plaquette_antisymm e θ 3 2 (x - e 2)]
    ring
  have h3 : plaquette e θ 3 3 x - plaquette e θ 3 3 (x - e 3) = 0 := by
    rw [plaquette_self e θ 3 x, plaquette_self e θ 3 (x - e 3)]
    ring
  rw [h0, h1, h2, h3]
  ring

theorem stationary_quadratic_gauss_ampere (θ j : Fin 4 → α → ℝ) :
    (∀ η : Fin 4 → α → ℝ, dQuadratic e θ η + dSource j η = 0) ↔
      (gaussSource e θ = j 0 ∧
        ampereSource e θ 0 = j 1 ∧
        ampereSource e θ 1 = j 2 ∧
        ampereSource e θ 2 = j 3) := by
  rw [total_variation_zero_iff_divF]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x
      rw [← divF_zero e θ x]
      exact h x 0
    · funext x
      rw [← divF_spatial_zero e θ x]
      exact h x 1
    · funext x
      rw [← divF_spatial_one e θ x]
      exact h x 2
    · funext x
      rw [← divF_spatial_two e θ x]
      exact h x 3
  · rintro ⟨hgauss, hamp0, hamp1, hamp2⟩ x μ
    fin_cases μ
    · change divF e θ 0 x = j 0 x
      rw [divF_zero]
      exact congrFun hgauss x
    · change divF e θ 1 x = j 1 x
      rw [divF_spatial_zero]
      exact congrFun hamp0 x
    · change divF e θ 2 x = j 2 x
      rw [divF_spatial_one]
      exact congrFun hamp1 x
    · change divF e θ 3 x = j 3 x
      rw [divF_spatial_two]
      exact congrFun hamp2 x

/-- Total lattice source over a closed finite torus vanishes for every component. -/
lemma sum_divOf_eq_zero (S : Fin 4 → Fin 4 → α → ℝ) (μ : Fin 4) :
    (∑ x : α, divOf e S μ x) = 0 := by
  unfold divOf
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro ν hν
  have hshift : (∑ x : α, S μ ν (x - e ν)) = ∑ x : α, S μ ν x := by
    have h := sum_shift (fun y : α => S μ ν (y - e ν)) (e ν)
    simpa [sub_eq_add_neg] using h.symm
  rw [Finset.sum_sub_distrib, hshift, sub_self]

lemma sum_source_zero_of_divF (θ j : Fin 4 → α → ℝ)
    (hloc : ∀ x μ, divF e θ μ x = j μ x) (μ : Fin 4) :
    (∑ x : α, j μ x) = 0 := by
  have h : (∑ x : α, j μ x) = ∑ x : α, divF e θ μ x := by
    apply Finset.sum_congr rfl; intro x hx; rw [hloc x μ]
  rw [h]
  exact sum_divOf_eq_zero e (fun μ ν x => plaquette e θ μ ν x) μ

lemma sum_source_zero_of_divSin (θ j : Fin 4 → α → ℝ)
    (hloc : ∀ x μ, divSin e θ μ x = j μ x) (μ : Fin 4) :
    (∑ x : α, j μ x) = 0 := by
  have h : (∑ x : α, j μ x) = ∑ x : α, divSin e θ μ x := by
    apply Finset.sum_congr rfl; intro x hx; rw [hloc x μ]
  rw [h]
  exact sum_divOf_eq_zero e (fun μ ν x => Real.sin (plaquette e θ μ ν x)) μ

lemma divOf_backward_antisymm (S : Fin 4 → Fin 4 → α → ℝ)
    (hS : ∀ μ ν x, S ν μ x = - S μ ν x) (x : α) :
    (∑ μ : Fin 4, (divOf e S μ x - divOf e S μ (x - e μ))) = 0 := by
  let T : Fin 4 → Fin 4 → ℝ := fun μ ν =>
    S μ ν x - S μ ν (x - e ν) - S μ ν (x - e μ) + S μ ν (x - e μ - e ν)
  have hT : ∀ μ ν, T ν μ = - T μ ν := by
    intro μ ν
    dsimp [T]
    have h1 := hS μ ν x
    have h2 := hS μ ν (x - e ν)
    have h3 := hS μ ν (x - e μ)
    have h4 := hS μ ν (x - e μ - e ν)
    have hcomm : x - e ν - e μ = x - e μ - e ν := by abel
    rw [hcomm]
    linarith
  have hExp : (∑ μ : Fin 4, (divOf e S μ x - divOf e S μ (x - e μ))) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν := by
    apply Finset.sum_congr rfl; intro μ hμ
    unfold divOf
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ν hν
    dsimp [T]
    ring
  rw [hExp]
  have hzero : (∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν) =
      - (∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν) := by
    calc
      (∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, T ν μ := by
        rw [Finset.sum_comm]
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, - T μ ν := by
        apply Finset.sum_congr rfl; intro μ hμ
        apply Finset.sum_congr rfl; intro ν hν
        exact hT μ ν
      _ = - (∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν) := by
        simp_rw [Finset.sum_neg_distrib]
  linarith

lemma source_conserved_of_divF (θ j : Fin 4 → α → ℝ)
    (hloc : ∀ x μ, divF e θ μ x = j μ x) (x : α) :
    (∑ μ : Fin 4, (j μ x - j μ (x - e μ))) = 0 := by
  have h : (∑ μ : Fin 4, (j μ x - j μ (x - e μ))) =
      ∑ μ : Fin 4, (divF e θ μ x - divF e θ μ (x - e μ)) := by
    apply Finset.sum_congr rfl; intro μ hμ
    rw [hloc x μ, hloc (x - e μ) μ]
  rw [h]
  exact divOf_backward_antisymm e (fun μ ν x => plaquette e θ μ ν x)
    (fun μ ν x => plaquette_antisymm e θ μ ν x) x

lemma source_conserved_of_divSin (θ j : Fin 4 → α → ℝ)
    (hloc : ∀ x μ, divSin e θ μ x = j μ x) (x : α) :
    (∑ μ : Fin 4, (j μ x - j μ (x - e μ))) = 0 := by
  have h : (∑ μ : Fin 4, (j μ x - j μ (x - e μ))) =
      ∑ μ : Fin 4, (divSin e θ μ x - divSin e θ μ (x - e μ)) := by
    apply Finset.sum_congr rfl; intro μ hμ
    rw [hloc x μ, hloc (x - e μ) μ]
  rw [h]
  exact divOf_backward_antisymm e (fun μ ν x => Real.sin (plaquette e θ μ ν x))
    (fun μ ν x => plaquette_antisymm_sin e θ μ ν x) x

end Action


section Continuum

abbrev V4 := Fin 4 → ℝ

def basisV (μ : Fin 4) : V4 := Pi.single μ 1

abbrev Site := Fin 4 → ℤ

def unitSite (μ : Fin 4) : Site := Pi.single μ 1

def siteCoord (n : Site) : V4 := fun i => (n i : ℝ)

lemma siteCoord_zero : siteCoord (0 : Site) = 0 := by
  funext i; simp [siteCoord]

lemma siteCoord_unit (μ : Fin 4) : siteCoord (unitSite μ) = basisV μ := by
  ext i
  simp [siteCoord, unitSite, basisV, Pi.single_apply]

lemma hasDerivAt_along_line (f : V4 → ℝ) (df : V4 → V4 →L[ℝ] ℝ)
    {x w : V4} (hf : HasFDerivAt f (df x) x) :
    HasDerivAt (fun t : ℝ => f (x + t • w)) ((df x) w) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa using h1.const_add x
  have hf' : HasFDerivAt f (df x) (x + (0 : ℝ) • w) := by simpa using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) hl

lemma tendsto_along_line (f : V4 → ℝ) (df : V4 → V4 →L[ℝ] ℝ)
    {x w : V4} (hf : HasFDerivAt f (df x) x) :
    Tendsto (fun h : ℝ => (f (x + h • w) - f x) / h)
      (𝓝[≠] 0) (𝓝 ((df x) w)) := by
  have hd := hasDerivAt_along_line f df hf (w := w)
  have h := (hasDerivAt_iff_tendsto_slope.mp hd)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp [slope, div_eq_inv_mul]

noncomputable def smoothPhase (h : ℝ) (a : Fin 4 → V4 → ℝ) : Fin 4 → Site → ℝ :=
  fun μ n => h * a μ (h • siteCoord n)

def siteStep (e : Fin 4 → Site) (μ : Fin 4) (n : Site) : Site := n + e μ

lemma siteCoord_add_unit (n : Site) (μ : Fin 4) :
    siteCoord (n + unitSite μ) = siteCoord n + basisV μ := by
  ext i
  simp [siteCoord, unitSite, basisV, Pi.single_apply, add_comm]

theorem smooth_plaquette_limit (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (hda : ∀ μ x, HasFDerivAt (a μ) (da μ x) x) (μ ν : Fin 4) :
    Tendsto (fun h : ℝ =>
      plaquette unitSite (smoothPhase h a) μ ν 0 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (da ν 0 (basisV μ) - da μ 0 (basisV ν))) := by
  let t1 : ℝ → ℝ := fun h => (a ν (h • basisV μ) - a ν 0) / h
  let t2 : ℝ → ℝ := fun h => (a μ (h • basisV ν) - a μ 0) / h
  have ht1 : Tendsto t1 (𝓝[≠] 0) (𝓝 (da ν 0 (basisV μ))) :=
    tendsto_along_line (a ν) (da ν) (hda ν 0) (x := 0) (w := basisV μ) |>.congr' (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp [t1, zero_add])
  have ht2 : Tendsto t2 (𝓝[≠] 0) (𝓝 (da μ 0 (basisV ν))) :=
    tendsto_along_line (a μ) (da μ) (hda μ 0) (x := 0) (w := basisV ν) |>.congr' (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp [t2, zero_add])
  have hlim := ht1.sub ht2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hhne : h ≠ 0 := hh
  simp only [t1, t2]
  unfold plaquette smoothPhase
  simp [siteCoord_zero, siteCoord_unit]
  field_simp [hhne]
  ring

lemma hasDerivAt_along_line_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V4 → F) (df : V4 → V4 →L[ℝ] F) {x w : V4}
    (hf : HasFDerivAt f (df x) x) :
    HasDerivAt (fun t : ℝ => f (x + t • w)) ((df x) w) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa using h1.const_add x
  have hf' : HasFDerivAt f (df x) (x + (0 : ℝ) • w) := by simpa using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) hl

lemma hasDerivAt_da_eval_along {a : V4 → ℝ}
    {da : V4 → V4 →L[ℝ] ℝ} {dda : V4 →L[ℝ] (V4 →L[ℝ] ℝ)}
    {x : V4} (ha : HasFDerivAt a (da x) x) (hda : HasFDerivAt da dda x)
    (w v : V4) :
    HasDerivAt (fun t : ℝ => da (x + t • w) v) (((dda w) v)) 0 := by
  have hgen := hasDerivAt_along_line_gen da (fun _ => dda) hda (x := x) (w := w)
  have hconst : HasDerivAt (fun _ : ℝ => v) (0 : V4) 0 := hasDerivAt_const 0 v
  have hval := hgen.clm_apply hconst
  simpa using hval

def continuumPotential (a : Fin 4 → V4 → ℝ) (x : V4) : V4 →L[ℝ] ℝ :=
  ∑ ρ : Fin 4, (ContinuousLinearMap.proj ρ).smulRight (a ρ x)

def continuumDerivative (da : Fin 4 → V4 → V4 →L[ℝ] ℝ) (x : V4) :
    V4 →L[ℝ] (V4 →L[ℝ] ℝ) :=
  ∑ ρ : Fin 4, (da ρ x).smulRight (ContinuousLinearMap.proj ρ)

def continuumField (da : Fin 4 → V4 → V4 →L[ℝ] ℝ) (x : V4) (μ ν : Fin 4) : ℝ :=
  da ν x (basisV μ) - da μ x (basisV ν)

lemma continuum_field_eq_fieldStrength (da : Fin 4 → V4 → V4 →L[ℝ] ℝ) (x : V4)
    (μ ν : Fin 4) :
    continuumField da x μ ν =
      VaryingFields.fieldStrength (continuumPotential (fun _ _ => 0)) (fun _ => continuumDerivative da x) x μ ν := by
  unfold continuumField VaryingFields.fieldStrength VaryingFields.curvature
    continuumPotential continuumDerivative basisV VaryingFields.basis
  have hs1 : (∑ i : Fin 4, (da i x) (Pi.single μ (1 : ℝ) : V4) *
        (Pi.single ν (1 : ℝ) : V4) i) =
      (da ν x) (Pi.single μ (1 : ℝ) : V4) := by
    rw [Finset.sum_eq_single ν]
    · simp
    · intro i hi hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ ν) h
  have hs2 : (∑ i : Fin 4, (da i x) (Pi.single ν (1 : ℝ) : V4) *
        (Pi.single μ (1 : ℝ) : V4) i) =
      (da μ x) (Pi.single ν (1 : ℝ) : V4) := by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro i hi hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ μ) h
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  simp [hs1, hs2]

lemma continuum_bianchi (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ μ y, HasFDerivAt (a μ) (da μ y) y)
    (hda : ∀ μ y, HasFDerivAt (da μ) (dda μ y) y)
    (x : V4) (μ ν κ : Fin 4) :
    (((dda ν x) (basisV κ)) (basisV μ) -
        ((dda μ x) (basisV κ)) (basisV ν)) +
      (((dda κ x) (basisV μ)) (basisV ν) -
        ((dda ν x) (basisV μ)) (basisV κ)) +
      (((dda μ x) (basisV ν)) (basisV κ) -
        ((dda κ x) (basisV ν)) (basisV μ)) = 0 := by
  have symm := fun ρ =>
    second_derivative_symmetric (f := a ρ) (f' := da ρ) (f'' := dda ρ x)
      (fun y => ha ρ y) (hda ρ x)
  have hν := symm ν (basisV κ) (basisV μ)
  have hμ := symm μ (basisV κ) (basisV ν)
  have hκ := symm κ (basisV μ) (basisV ν)
  linarith

/-- Directional derivative of the continuum field `F_{μν}` along a coordinate direction. -/
def contFieldDeriv (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (x : V4) (μ ν dir : Fin 4) : ℝ :=
  ((dda ν x) (basisV dir)) (basisV μ) - ((dda μ x) (basisV dir)) (basisV ν)

/-- Continuum divergence `∑_ν ∂_ν F_{μν}`. -/
def continuumDivergence (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (x : V4) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, contFieldDeriv da dda x μ ν ν

lemma continuum_bianchi' (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ μ y, HasFDerivAt (a μ) (da μ y) y)
    (hda : ∀ μ y, HasFDerivAt (da μ) (dda μ y) y)
    (x : V4) (μ ν κ : Fin 4) :
    contFieldDeriv da dda x μ ν κ +
      contFieldDeriv da dda x ν κ μ +
      contFieldDeriv da dda x κ μ ν = 0 := by
  unfold contFieldDeriv
  have symm := fun ρ =>
    second_derivative_symmetric (f := a ρ) (f' := da ρ) (f'' := dda ρ x)
      (fun y => ha ρ y) (hda ρ x)
  have hν := symm ν (basisV κ) (basisV μ)
  have hμ := symm μ (basisV κ) (basisV ν)
  have hκ := symm κ (basisV μ) (basisV ν)
  linarith

/-- Continuum magnetic field components `B = (F₂₃, F₃₁, F₁₂)`. -/
def contMagnetic (da : Fin 4 → V4 → V4 →L[ℝ] ℝ) (x : V4) : Fin 3 → ℝ
  | 0 => continuumField da x 2 3
  | 1 => continuumField da x 3 1
  | 2 => continuumField da x 1 2

/-- Continuum electric field `E_i = −F_{0i}`. -/
def contElectric (da : Fin 4 → V4 → V4 →L[ℝ] ℝ) (x : V4) (i : Fin 3) : ℝ :=
  - continuumField da x 0 (sp i)

/-- Continuum curl of `B`, in the same component convention as `curlBback`. -/
def contCurlB (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))) (x : V4) : Fin 3 → ℝ
  | 0 => contFieldDeriv da dda x 1 2 2 - contFieldDeriv da dda x 3 1 3
  | 1 => contFieldDeriv da dda x 2 3 3 - contFieldDeriv da dda x 1 2 1
  | 2 => contFieldDeriv da dda x 3 1 1 - contFieldDeriv da dda x 2 3 2

lemma continuum_divergence_zero_eq_gauss
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))) (x : V4) :
    continuumDivergence da dda x 0 =
      contFieldDeriv da dda x 0 1 1 +
        contFieldDeriv da dda x 0 2 2 +
        contFieldDeriv da dda x 0 3 3 := by
  unfold continuumDivergence
  rw [Fin.sum_univ_four]
  have h0 : contFieldDeriv da dda x 0 0 0 = 0 := by
    unfold contFieldDeriv; ring
  rw [h0]
  ring

lemma continuum_divergence_sp0_eq_ampere
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))) (x : V4) :
    continuumDivergence da dda x 1 =
      contFieldDeriv da dda x 1 0 0 + contCurlB da dda x 0 := by
  unfold continuumDivergence contCurlB contFieldDeriv
  rw [Fin.sum_univ_four]
  ring

lemma continuum_divergence_sp1_eq_ampere
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))) (x : V4) :
    continuumDivergence da dda x 2 =
      contFieldDeriv da dda x 2 0 0 + contCurlB da dda x 1 := by
  unfold continuumDivergence contCurlB contFieldDeriv
  rw [Fin.sum_univ_four]
  ring

lemma continuum_divergence_sp2_eq_ampere
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))) (x : V4) :
    continuumDivergence da dda x 3 =
      contFieldDeriv da dda x 3 0 0 + contCurlB da dda x 2 := by
  unfold continuumDivergence contCurlB contFieldDeriv
  rw [Fin.sum_univ_four]
  ring

/-- The 3+1 component form of the continuum sourced Maxwell equations:
Gauss's law and Ampère's law, with `E_i = −F_{0i}` and `B = (F₂₃,F₃₁,F₁₂)`. -/
theorem continuum_gauss_ampere_components
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (x : V4) (J : Fin 4 → ℝ)
    (hdiv : ∀ μ, J μ = continuumDivergence da dda x μ) :
    J 0 = contFieldDeriv da dda x 0 1 1 +
        contFieldDeriv da dda x 0 2 2 +
        contFieldDeriv da dda x 0 3 3 ∧
      J 1 = contFieldDeriv da dda x 1 0 0 + contCurlB da dda x 0 ∧
      J 2 = contFieldDeriv da dda x 2 0 0 + contCurlB da dda x 1 ∧
      J 3 = contFieldDeriv da dda x 3 0 0 + contCurlB da dda x 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiv 0, continuum_divergence_zero_eq_gauss]
  · rw [hdiv 1, continuum_divergence_sp0_eq_ampere]
  · rw [hdiv 2, continuum_divergence_sp1_eq_ampere]
  · rw [hdiv 3, continuum_divergence_sp2_eq_ampere]

/-- **Conditional continuum sourced Maxwell equation.** Exact lattice stationarity gives
`div sin F_lat = j`; if the scaled lattice divergence and source converge with `h³`
normalization, their limits are the continuum div–curl equation. The scaled divergence
limit for `C³` smooth potentials is supplied by `divSin_smooth_limit_c3`; see
`continuum_sourced_maxwell_smooth` for the resulting unconditional statement. -/
theorem continuum_sourced_of_lattice_limits
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (h : ℕ → ℝ) (θs : ℕ → Fin 4 → Site → ℝ) (js : ℕ → Fin 4 → Site → ℝ)
    (J : V4 → Fin 4 → ℝ) (hloc : ∀ n μ, divSin unitSite (θs n) μ 0 = js n μ 0)
    (hdivlim : ∀ μ, Tendsto (fun n => divSin unitSite (θs n) μ 0 / (h n) ^ 3)
      atTop (𝓝 (continuumDivergence da dda 0 μ)))
    (hsrc : ∀ μ, Tendsto (fun n => js n μ 0 / (h n) ^ 3)
      atTop (𝓝 (J 0 μ))) :
    ∀ μ, J 0 μ = continuumDivergence da dda 0 μ := by
  intro μ
  have h1 := hdivlim μ
  have h2 := hsrc μ
  have heq : (fun n => divSin unitSite (θs n) μ 0 / (h n) ^ 3) =
      fun n => js n μ 0 / (h n) ^ 3 := by
    funext n; rw [hloc n μ]
  rw [heq] at h1
  exact (tendsto_nhds_unique h1 h2).symm

/-- Scaled Wilson term convergence along any sequence of phases divided by `h²`. -/
lemma scaled_wilson_seq_tendsto (h a : ℕ → ℝ) (F : ℝ)
    (hh : Tendsto h atTop (𝓝 0)) (hhne : ∀ n, h n ≠ 0)
    (ha : Tendsto a atTop (𝓝 F)) :
    Tendsto (fun n : ℕ => (1 - Real.cos ((h n) ^ 2 * a n)) / (h n) ^ 4)
      atTop (𝓝 (F ^ 2 / 2)) := by
  have hprod : Tendsto (fun n : ℕ => (h n) ^ 2 * a n) atTop (𝓝 0) := by
    simpa using (hh.pow 2).mul ha
  have hsmall : ∀ᶠ n : ℕ in atTop, |(h n) ^ 2 * a n| ≤ 1 := by
    have hnorm : Tendsto (fun n : ℕ => (h n) ^ 2 * |a n|) atTop (𝓝 0) := by
      simpa using (hh.pow 2).mul ha.abs
    filter_upwards [hnorm.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    simpa [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (h n))] using hn
  have herr : Tendsto (fun n : ℕ => |h n| ^ 4 * |a n| ^ 4 * (5 / 96))
      atTop (𝓝 0) := by
    have := ((hh.abs.pow 4).mul (ha.abs.pow 4)).mul_const (5 / 96 : ℝ)
    simpa using this
  have hmain : Tendsto (fun n : ℕ => (a n) ^ 2 / 2) atTop (𝓝 (F ^ 2 / 2)) := by
    simpa using (ha.pow 2).div_const 2
  have hdiff : Tendsto (fun n : ℕ =>
      (1 - Real.cos ((h n) ^ 2 * a n)) / (h n) ^ 4 - (a n) ^ 2 / 2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => |h n| ^ 4 * |a n| ^ 4 * (5 / 96)) ?_ herr
    filter_upwards [hsmall] with n hn
    have hb := GaugeContinuum.scaled_error (h := h n) (a := a n) (hhne n) hn
    have hb' : |(1 - Real.cos ((h n) ^ 2 * a n)) / (h n) ^ 4 - (a n) ^ 2 / 2| ≤
        |h n| ^ 4 * |a n| ^ 4 * (5 / 96) := by
      have hdef : GaugeContinuum.scaledWilson (h n) (a n) =
          (1 - Real.cos ((h n) ^ 2 * a n)) / (h n) ^ 4 := by
        unfold GaugeContinuum.scaledWilson
        ring_nf
      rw [← hdef]
      simpa using hb
    rw [Real.norm_eq_abs]
    exact hb'
  have hsum : Tendsto (fun n : ℕ =>
      (a n) ^ 2 / 2 + ((1 - Real.cos ((h n) ^ 2 * a n)) / (h n) ^ 4 - (a n) ^ 2 / 2))
      atTop (𝓝 (F ^ 2 / 2)) := by
    simpa using hmain.add hdiff
  refine hsum.congr' ?_
  filter_upwards with n
  ring

/-- Local Wilson density at a lattice point from scaled plaquette phases. -/
def localWilsonDensity (h : ℝ) (θ : Fin 4 → Site → ℝ) : ℝ :=
  (1 / h ^ 4) * ((1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    (1 - Real.cos (plaquette unitSite θ μ ν 0)))

/-- If the scaled lattice plaquette phases tend to a continuum field `F`, the local
Wilson density tends to the canonical Maxwell density `½ ∑_{μν} F_{μν}²`. This uses
`GaugeContinuum.scaled_error`; it is the normalized finite-spacing bridge. -/
theorem continuum_wilson_density_limit (h : ℕ → ℝ) (θs : ℕ → Fin 4 → Site → ℝ)
    (F : Fin 4 → Fin 4 → ℝ)
    (hh : Tendsto h atTop (𝓝 0)) (hhne : ∀ n, h n ≠ 0)
    (hlim : ∀ μ ν : Fin 4, Tendsto (fun n : ℕ =>
      plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2) atTop (𝓝 (F μ ν))) :
    Tendsto (fun n : ℕ => localWilsonDensity (h n) (θs n)) atTop
      (𝓝 ((1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2)) := by
  unfold localWilsonDensity
  have hterm : ∀ μ ν : Fin 4, Tendsto (fun n : ℕ =>
      (1 - Real.cos ((h n) ^ 2 *
        (plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2))) / (h n) ^ 4)
      atTop (𝓝 ((F μ ν) ^ 2 / 2)) := by
    intro μ ν
    exact scaled_wilson_seq_tendsto h
      (fun n => plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2)
      (F μ ν) hh hhne (hlim μ ν)
  have hsum : Tendsto (fun n : ℕ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (1 - Real.cos ((h n) ^ 2 *
          (plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2))) / (h n) ^ 4)
      atTop (𝓝 (∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 / 2)) := by
    apply tendsto_finset_sum
    intro μ hμ
    apply tendsto_finset_sum
    intro ν hν
    exact hterm μ ν
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  have hfun : (fun n : ℕ => (1 / (h n) ^ 4) * ((1 / 2 : ℝ) *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (1 - Real.cos (plaquette unitSite (θs n) μ ν 0)))) =
      fun n : ℕ => (1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (1 - Real.cos ((h n) ^ 2 *
            (plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2))) / (h n) ^ 4) := by
    funext n
    have hne : (h n) ≠ 0 := hhne n
    have hcos : ∀ μ ν : Fin 4,
        1 - Real.cos (plaquette unitSite (θs n) μ ν 0) =
          1 - Real.cos ((h n) ^ 2 *
            (plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2)) := by
      intro μ ν; congr 2; field_simp [hne]
    simp_rw [hcos]
    have hdiv : (∑ μ : Fin 4, ∑ ν : Fin 4,
        (1 - Real.cos ((h n) ^ 2 *
          (plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2))) / (h n) ^ 4) =
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (1 - Real.cos ((h n) ^ 2 *
            (plaquette unitSite (θs n) μ ν 0 / (h n) ^ 2)))) / (h n) ^ 4 := by
      simp_rw [← Finset.sum_div]
    rw [hdiv]
    ring
  rw [hfun]
  convert hhalf using 1
  have hlim_eq : (∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 / 2) =
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro μ hμ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ν hν
    ring
  rw [hlim_eq]
  ring

/-- Static Gauss neutrality on the substrate adjacency via
`ResponseLaw.response_source_neutral`. -/
theorem static_gauss_neutral_via_ResponseLaw {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin 3 → Equiv.Perm X) (K s : X → ℝ)
    (h : ∀ x, ResponseLaw.lap e K x = s x) : (∑ x : X, s x) = 0 :=
  ResponseLaw.response_source_neutral e K s h

/-- Continuum specialization of the spatial Bianchi identity:
`∂₁F₂₃ + ∂₂F₃₁ + ∂₃F₁₂ = 0` (no magnetic charge). -/
theorem continuum_no_magnetic_charge (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ μ y, HasFDerivAt (a μ) (da μ y) y)
    (hda : ∀ μ y, HasFDerivAt (da μ) (dda μ y) y) (x : V4) :
    contFieldDeriv da dda x 2 3 1 +
      contFieldDeriv da dda x 3 1 2 +
      contFieldDeriv da dda x 1 2 3 = 0 :=
  continuum_bianchi' a da dda ha hda x 2 3 1


end Continuum


lemma taylor_line_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V4 → F) (df : V4 → V4 →L[ℝ] F) {x w : V4} {L t : ℝ}
    (hf : ∀ y, HasFDerivAt f (df y) y) (hL0 : 0 ≤ L)
    (hL : ∀ y, ‖y - x‖ ≤ t * ‖w‖ → ‖df y - df x‖ ≤ L * ‖y - x‖) (ht : 0 ≤ t) :
    ‖f (x + t • w) - f x - t • df x w‖ ≤ L * ‖w‖ ^ 2 * t ^ 2 := by
  set g : ℝ → F := fun s => f (x + s • w) - s • df x w with hgdef
  have hg : ∀ s, HasDerivAt g (df (x + s • w) w - df x w) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => x + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (hf (x + s • w)).comp_hasDerivAt s hl
    have h2 : HasDerivAt (fun s : ℝ => s • df x w) (df x w) s := by
      simpa using (hasDerivAt_id s).smul_const (df x w)
    exact h1.sub h2
  have hb : ∀ s ∈ Set.Ico 0 t, ‖df (x + s • w) w - df x w‖ ≤ L * ‖w‖ ^ 2 * t := by
    intro s hs
    have heq : df (x + s • w) w - df x w = (df (x + s • w) - df x) w := by simp
    rw [heq]
    have hs' : ‖s • w‖ ≤ t * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _)
    calc _ ≤ ‖df (x + s • w) - df x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * (t * ‖w‖)) * ‖w‖ := by
          gcongr
          have hy : ‖x + s • w - x‖ ≤ t * ‖w‖ := by rw [add_sub_cancel_left]; exact hs'
          exact (hL _ hy).trans (by simpa using mul_le_mul_of_nonneg_left hs' hL0)
      _ = L * ‖w‖ ^ 2 * t := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := t)
    (fun s _ => (hg s).hasDerivWithinAt) hb t ⟨ht, le_rfl⟩
  have e : g t - g 0 = f (x + t • w) - f x - t • df x w := by
    show f (x + t • w) - t • df x w - (f (x + (0:ℝ) • w) - (0:ℝ) • df x w) = _
    rw [zero_smul, zero_smul, add_zero, sub_zero]; abel
  rw [e] at this
  calc _ ≤ L * ‖w‖ ^ 2 * t * (t - 0) := this
    _ = _ := by ring

lemma taylor_line_gen_abs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V4 → F) (df : V4 → V4 →L[ℝ] F) {x w : V4} {L t : ℝ}
    (hf : ∀ y, HasFDerivAt f (df y) y) (hL0 : 0 ≤ L)
    (hL : ∀ y, ‖y - x‖ ≤ |t| * ‖w‖ → ‖df y - df x‖ ≤ L * ‖y - x‖)
    (ht : |t| ≤ 1) :
    ‖f (x + t • w) - f x - t • df x w‖ ≤ L * ‖w‖ ^ 2 * |t| ^ 2 := by
  let w' : V4 := if 0 ≤ t then w else -w
  have hL' : ∀ y, ‖y - x‖ ≤ |t| * ‖w'‖ → ‖df y - df x‖ ≤ L * ‖y - x‖ := by
    intro y hy
    apply hL y
    by_cases hsign : 0 ≤ t
    · have hw : w' = w := by simp only [w', hsign, if_true]
      simpa [hw] using hy
    · have hw : w' = -w := by simp only [w', hsign, if_false]
      simpa [hw, norm_neg] using hy
  have hbound := taylor_line_gen f df hf hL0
    (x := x) (w := w') hL' (t := |t|) (by linarith [abs_nonneg t])
  by_cases hsign : 0 ≤ t
  · have ht_eq : |t| = t := abs_of_nonneg hsign
    have hw : w' = w := by simp only [w', hsign, if_true]
    have hR : L * ‖w‖ ^ 2 * |t| ^ 2 = L * ‖w‖ ^ 2 * t ^ 2 := by rw [ht_eq]
    rw [hw, ht_eq] at hbound
    rw [hR]
    exact hbound
  · have hneg : t < 0 := lt_of_not_ge hsign
    have hw : w' = -w := by simp only [w', hsign, if_false]
    have ht_eq : |t| = -t := abs_of_neg hneg
    rw [hw] at hbound
    have h_eq : f (x + t • w) - f x - t • df x w =
        f (x + |t| • (-w)) - f x - |t| • df x (-w) := by
      rw [ht_eq]
      simp only [neg_smul, map_neg, smul_neg]
      abel
    rw [h_eq]
    have hb : ‖f (x + |t| • (-w)) - f x - |t| • df x (-w)‖ ≤
        L * ‖-w‖ ^ 2 * |t| ^ 2 := hbound
    simpa [norm_neg] using hb

lemma second_taylor_line_nonneg {f : V4 → ℝ} {df : V4 → V4 →L[ℝ] ℝ}
    {ddf : V4 → V4 →L[ℝ] (V4 →L[ℝ] ℝ)}
    {x w : V4} {L t : ℝ}
    (hf : ∀ y, HasFDerivAt f (df y) y)
    (hdf : ∀ y, HasFDerivAt df (ddf y) y)
    (hL0 : 0 ≤ L)
    (hL : ∀ y, ‖y - x‖ ≤ t * ‖w‖ → ‖ddf y - ddf x‖ ≤ L * ‖y - x‖)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |f (x + t • w) - f x - t * df x w - (t ^ 2 / 2) * ((ddf x w) w)| ≤
      L * ‖w‖ ^ 3 * t ^ 3 := by
  let C : ℝ := (ddf x w) w
  let g : ℝ → ℝ := fun s => f (x + s • w) - f x - s * df x w - (s ^ 2 / 2) * C
  have hg : ∀ s, HasDerivAt g (df (x + s • w) w - df x w - s * C) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => x + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (hf (x + s • w)).comp_hasDerivAt s hl
    have h2 : HasDerivAt (fun s : ℝ => s * df x w) (df x w) s := by
      simpa using (hasDerivAt_id s).mul_const (df x w)
    have h3 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * C) (s * C) s := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
        have h0 := (hasDerivAt_id s).pow 2
        convert h0 using 1
        · ext t; simp
        · norm_num
      have hdiv := hsq.div_const 2
      have hmul := hdiv.mul_const C
      convert hmul using 1
      ring
    have hconst : HasDerivAt (fun _ : ℝ => - f x) (0 : ℝ) s :=
      hasDerivAt_const s (- f x)
    have hsub := ((h1.add hconst).sub h2).sub h3
    convert hsub using 1
    · ext t; dsimp [g]; ring
    · ring
  have hb : ∀ s ∈ Set.Ico 0 t, ‖df (x + s • w) w - df x w - s * C‖ ≤
      L * ‖w‖ ^ 3 * t ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hst : s ≤ t := hs.2.le
    have hL_s : ∀ y, ‖y - x‖ ≤ s * ‖w‖ → ‖ddf y - ddf x‖ ≤ L * ‖y - x‖ := by
      intro y hy
      apply hL y
      have hsm : s * ‖w‖ ≤ t * ‖w‖ := mul_le_mul_of_nonneg_right hst (norm_nonneg _)
      exact hy.trans hsm
    have hdf_t := taylor_line_gen df ddf hdf hL0 (x := x) (w := w)
      (L := L) (t := s) hL_s hs0
    have heval : df (x + s • w) w - df x w - s * C =
        (df (x + s • w) - df x - s • ddf x w) w := by
      simp [C]
    rw [heval]
    have h1 : ‖(df (x + s • w) - df x - s • ddf x w) w‖ ≤
        ‖df (x + s • w) - df x - s • ddf x w‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hs2 : s ^ 2 ≤ t ^ 2 := by nlinarith
    have hw2 : 0 ≤ ‖w‖ ^ 2 := by positivity
    have hw3 : 0 ≤ ‖w‖ := norm_nonneg w
    calc ‖(df (x + s • w) - df x - s • ddf x w) w‖
        ≤ (L * ‖w‖ ^ 2 * s ^ 2) * ‖w‖ := by
          exact h1.trans (mul_le_mul_of_nonneg_right hdf_t hw3)
      _ = L * ‖w‖ ^ 3 * s ^ 2 := by ring
      _ ≤ L * ‖w‖ ^ 3 * t ^ 2 := by
          gcongr
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := t)
    (fun s _ => (hg s).hasDerivWithinAt) hb t ⟨ht0, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t = f (x + t • w) - f x - t * df x w - (t ^ 2 / 2) * C := rfl
  rw [hgt, hg0, sub_zero, Real.norm_eq_abs] at hseg
  calc |f (x + t • w) - f x - t * df x w - (t ^ 2 / 2) * ((ddf x w) w)| = |g t| := by
        simp [g, C]
    _ ≤ L * ‖w‖ ^ 3 * t ^ 2 * (t - 0) := hseg
    _ = L * ‖w‖ ^ 3 * t ^ 3 := by ring

lemma second_taylor_line {f : V4 → ℝ} {df : V4 → V4 →L[ℝ] ℝ}
    {ddf : V4 → V4 →L[ℝ] (V4 →L[ℝ] ℝ)}
    {x w : V4} {L t : ℝ}
    (hf : ∀ y, HasFDerivAt f (df y) y)
    (hdf : ∀ y, HasFDerivAt df (ddf y) y)
    (hL0 : 0 ≤ L)
    (hL : ∀ y, ‖y - x‖ ≤ |t| * ‖w‖ → ‖ddf y - ddf x‖ ≤ L * ‖y - x‖)
    (ht : |t| ≤ 1) :
    |f (x + t • w) - f x - t * df x w - (t ^ 2 / 2) * ((ddf x w) w)| ≤
      L * ‖w‖ ^ 3 * |t| ^ 3 := by
  let w' : V4 := if 0 ≤ t then w else -w
  have hL' : ∀ y, ‖y - x‖ ≤ |t| * ‖w'‖ → ‖ddf y - ddf x‖ ≤ L * ‖y - x‖ := by
    intro y hy
    apply hL y
    by_cases hsign : 0 ≤ t
    · have hw : w' = w := by simp only [w', hsign, if_true]
      simpa [hw] using hy
    · have hw : w' = -w := by simp only [w', hsign, if_false]
      simpa [hw, norm_neg] using hy
  have hb := second_taylor_line_nonneg hf hdf hL0 hL' (abs_nonneg t) ht (x := x) (w := w')
  by_cases hsign : 0 ≤ t
  · have ht_eq : |t| = t := abs_of_nonneg hsign
    have hw : w' = w := by simp only [w', hsign, if_true]
    have hR : L * ‖w‖ ^ 3 * |t| ^ 3 = L * ‖w‖ ^ 3 * t ^ 3 := by rw [ht_eq]
    rw [hw, ht_eq] at hb
    rw [hR]
    exact hb
  · have hneg : t < 0 := lt_of_not_ge hsign
    have hw : w' = -w := by simp only [w', hsign, if_false]
    have ht_eq : |t| = -t := abs_of_neg hneg
    rw [hw] at hb
    have h_eq : f (x + t • w) - f x - t * df x w - (t ^ 2 / 2) * ((ddf x w) w) =
        f (x + |t| • (-w)) - f x - |t| * df x (-w) -
          (|t| ^ 2 / 2) * ((ddf x (-w)) (-w)) := by
      rw [ht_eq]
      have hwvec : (-t) • (-w) = t • w := by
        rw [smul_neg, neg_smul, neg_neg]
      have hlin : df x (-w) = - df x w := map_neg (df x) w
      have hbil : ((ddf x (-w)) (-w)) = (ddf x w) w := by
        simp [map_neg]
      rw [hwvec, hlin, hbil]
      ring
    rw [h_eq]
    have hb' : |f (x + |t| • (-w)) - f x - |t| * df x (-w) -
        (|t| ^ 2 / 2) * ((ddf x (-w)) (-w))| ≤
        L * ‖-w‖ ^ 3 * |t| ^ 3 := hb
    simpa [norm_neg] using hb'

lemma siteCoord_sub_unit (n : Site) (μ : Fin 4) :
    siteCoord (n - unitSite μ) = siteCoord n - basisV μ := by
  ext i
  simp [siteCoord, unitSite, basisV, Pi.single_apply, sub_eq_add_neg]

lemma siteCoord_neg_unit (μ : Fin 4) :
    siteCoord ((0 : Site) - unitSite μ) = - basisV μ := by
  have h := siteCoord_sub_unit (0 : Site) μ
  simpa [siteCoord_zero] using h

def taylorRem (a : Fin 4 → V4 → ℝ) (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ρ : Fin 4) (w : V4) (h : ℝ) : ℝ :=
  a ρ (h • w) - a ρ 0 - h * (da ρ 0 w) - (h ^ 2 / 2) * (((dda ρ 0) w) w)

lemma abs_taylorRem_le {a : Fin 4 → V4 → ℝ} {da : Fin 4 → V4 → V4 →L[ℝ] ℝ}
    {dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))}
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ ρ y, ‖y‖ ≤ 2 → ‖dda ρ y - dda ρ 0‖ ≤ L * ‖y‖)
    (ρ : Fin 4) {w : V4} (hw : ‖w‖ ≤ 2) {h : ℝ} (hh : |h| ≤ 1) :
    |taylorRem a da dda ρ w h| ≤ L * ‖w‖ ^ 3 * |h| ^ 3 := by
  have hL : ∀ y, ‖y - (0 : V4)‖ ≤ |h| * ‖w‖ →
      ‖dda ρ y - dda ρ 0‖ ≤ L * ‖y - (0 : V4)‖ := by
    intro y hy
    have hy2 : ‖y‖ ≤ 2 := by
      calc ‖y‖ = ‖y - (0 : V4)‖ := by simp
        _ ≤ |h| * ‖w‖ := hy
        _ ≤ 1 * 2 := by
          exact mul_le_mul hh hw (norm_nonneg _) (by norm_num)
        _ = 2 := by ring
    simpa using hLip ρ y hy2
  have hres := second_taylor_line (f := a ρ) (df := da ρ) (ddf := dda ρ)
    (x := 0) (w := w) (L := L) (t := h)
    (fun y => ha ρ y) (fun y => hda ρ y) hL0 hL hh
  simpa [taylorRem, zero_add] using hres

lemma plaquette_zero_difference (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    (h : ℝ) (μ ν : Fin 4) :
    plaquette unitSite (smoothPhase h a) μ ν 0 -
      plaquette unitSite (smoothPhase h a) μ ν ((0 : Site) - unitSite ν) =
      h ^ 3 * contFieldDeriv da dda 0 μ ν ν +
        h * (taylorRem a da dda ν (basisV μ) h -
          taylorRem a da dda μ (basisV ν) h -
          taylorRem a da dda μ (-basisV ν) h -
          taylorRem a da dda ν (basisV μ - basisV ν) h +
          taylorRem a da dda ν (-basisV ν) h) := by
  have hsym := second_derivative_symmetric (f := a ν) (f' := da ν) (f'' := dda ν 0)
    (fun y => ha ν y) (hda ν 0) (basisV μ) (basisV ν)
  unfold plaquette smoothPhase
  simp only [siteCoord_zero, siteCoord_unit, siteCoord_add_unit, siteCoord_neg_unit]
  simp only [smul_zero, smul_add, smul_sub, smul_neg, zero_add]
  simp only [taylorRem, contFieldDeriv]
  simp only [smul_neg, smul_sub, smul_add, map_neg, map_sub,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
  ring_nf
  rw [hsym]
  ring

-- test placeholder done

lemma sin_error_scaled_tendsto_zero {P : ℝ → ℝ} {F0 : ℝ}
    (hP : Tendsto (fun h => P h / h ^ 2) (𝓝[≠] 0) (𝓝 F0)) :
    Tendsto (fun h => (Real.sin (P h) - P h) / h ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
  let l := 𝓝[≠] (0 : ℝ)
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcube : Tendsto (fun h : ℝ => |h| ^ 3 * ((|F0| + 1) ^ 3 / 6)) l (𝓝 0) := by
    have := (hh.abs.pow 3).mul_const ((|F0| + 1) ^ 3 / 6)
    simpa using this
  have hbound : ∀ᶠ h in l, |P h / h ^ 2| ≤ |F0| + 1 := by
    have := hP.norm.eventually (eventually_le_nhds (show ‖F0‖ < |F0| + 1 by
      rw [Real.norm_eq_abs]; linarith))
    filter_upwards [this] with h hh'
    rw [Real.norm_eq_abs] at hh'
    exact hh'
  refine squeeze_zero_norm' (a := fun h : ℝ => |h| ^ 3 * ((|F0| + 1) ^ 3 / 6)) ?_ hcube
  filter_upwards [hbound, self_mem_nhdsWithin] with h hb hne
  have hne' : h ≠ 0 := hne
  have hsin := Real.abs_sub_sin_le (P h)
  have hP_abs : |P h| = |h| ^ 2 * |P h / h ^ 2| := by
    have he : P h = h ^ 2 * (P h / h ^ 2) := by field_simp [hne']
    have h1 : |P h| = |h ^ 2 * (P h / h ^ 2)| := congrArg abs he
    rw [h1, abs_mul, abs_pow]
  calc ‖(Real.sin (P h) - P h) / h ^ 3‖
      = |(Real.sin (P h) - P h) / h ^ 3| := Real.norm_eq_abs _
    _ = |Real.sin (P h) - P h| / |h| ^ 3 := by rw [abs_div, abs_pow]
    _ ≤ (|P h| ^ 3 / 6) / |h| ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [abs_sub_comm]
        exact hsin
    _ = |h| ^ 3 * |P h / h ^ 2| ^ 3 / 6 := by
        rw [hP_abs]
        field_simp [show |h| ≠ 0 by positivity]
    _ ≤ |h| ^ 3 * ((|F0| + 1) ^ 3 / 6) := by
        have hpow : |P h / h ^ 2| ^ 3 ≤ (|F0| + 1) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 3
        calc |h| ^ 3 * |P h / h ^ 2| ^ 3 / 6 ≤
              |h| ^ 3 * (|F0| + 1) ^ 3 / 6 := by
              gcongr
          _ = |h| ^ 3 * ((|F0| + 1) ^ 3 / 6) := by ring

lemma sin_scaled_diff_tendsto {P0 Pn : ℝ → ℝ} {D F0 : ℝ}
    (hbase : Tendsto (fun h => (P0 h - Pn h) / h ^ 3)
      (𝓝[≠] 0) (𝓝 D))
    (hP0 : Tendsto (fun h => P0 h / h ^ 2) (𝓝[≠] 0) (𝓝 F0))
    (hPn : Tendsto (fun h => Pn h / h ^ 2) (𝓝[≠] 0) (𝓝 F0)) :
    Tendsto (fun h => (Real.sin (P0 h) - Real.sin (Pn h)) / h ^ 3)
      (𝓝[≠] 0) (𝓝 D) := by
  have e0 := sin_error_scaled_tendsto_zero hP0
  have en := sin_error_scaled_tendsto_zero hPn
  have hsum : Tendsto (fun h : ℝ => (P0 h - Pn h) / h ^ 3 +
      (Real.sin (P0 h) - P0 h) / h ^ 3 -
      (Real.sin (Pn h) - Pn h) / h ^ 3)
      (𝓝[≠] 0) (𝓝 (D + 0 - 0)) := (hbase.add e0).sub en
  have hfun : (fun h : ℝ => (P0 h - Pn h) / h ^ 3 +
      (Real.sin (P0 h) - P0 h) / h ^ 3 -
      (Real.sin (Pn h) - Pn h) / h ^ 3) =
      fun h : ℝ => (Real.sin (P0 h) - Real.sin (Pn h)) / h ^ 3 := by
    funext h; ring
  rw [hfun] at hsum
  simpa using hsum

lemma norm_basisV_le_two (μ : Fin 4) : ‖basisV μ‖ ≤ 2 := by
  have h : ‖basisV μ‖ = 1 := by
    rw [basisV, Pi.norm_single]
    norm_num
  rw [h]; norm_num

lemma abs_taylorRem_direction_le {a : Fin 4 → V4 → ℝ}
    {da : Fin 4 → V4 → V4 →L[ℝ] ℝ}
    {dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))}
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ ρ y, ‖y‖ ≤ 2 → ‖dda ρ y - dda ρ 0‖ ≤ L * ‖y‖)
    (ρ : Fin 4) {w : V4} (hw : ‖w‖ ≤ 2) {h : ℝ} (hh : |h| ≤ 1) :
    |taylorRem a da dda ρ w h| ≤ 8 * L * |h| ^ 3 := by
  have h1 := abs_taylorRem_le ha hda hL0 hLip ρ hw hh
  have hw3 : ‖w‖ ^ 3 ≤ 8 := by
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    have h2 : ‖w‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg (‖w‖ - 2)]
    have h3 : ‖w‖ ^ 3 ≤ 8 := by
      have : ‖w‖ * ‖w‖ ^ 2 ≤ 2 * 4 := by
        exact mul_le_mul hw h2 (sq_nonneg _) (by norm_num)
      nlinarith
    exact h3
  have hLw : L * ‖w‖ ^ 3 ≤ L * 8 := mul_le_mul_of_nonneg_left hw3 hL0
  calc |taylorRem a da dda ρ w h| ≤ L * ‖w‖ ^ 3 * |h| ^ 3 := h1
    _ ≤ (L * 8) * |h| ^ 3 := by
        have := mul_le_mul_of_nonneg_right hLw (pow_nonneg (abs_nonneg h) 3)
        linarith
    _ = 8 * L * |h| ^ 3 := by ring

lemma scaled_plaquette_difference_limit
    (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ ρ y, ‖y‖ ≤ 2 → ‖dda ρ y - dda ρ 0‖ ≤ L * ‖y‖)
    (μ ν : Fin 4) :
    Tendsto (fun h : ℝ =>
      (plaquette unitSite (smoothPhase h a) μ ν 0 -
        plaquette unitSite (smoothPhase h a) μ ν ((0 : Site) - unitSite ν)) / h ^ 3)
      (𝓝[≠] 0) (𝓝 (contFieldDeriv da dda 0 μ ν ν)) := by
  let l := 𝓝[≠] (0 : ℝ)
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ h in l, |h| ≤ 1 := by
    have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ≤ 1 := by
      have := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)
      filter_upwards [this] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      exact le_of_lt hh
    exact hmem.filter_mono nhdsWithin_le_nhds
  have hm := norm_basisV_le_two μ
  have hn := norm_basisV_le_two ν
  have hmn : ‖basisV μ - basisV ν‖ ≤ 2 := by
    have hμ1 : ‖basisV μ‖ ≤ 1 := by
      have : ‖basisV μ‖ = 1 := by rw [basisV, Pi.norm_single]; norm_num
      linarith
    have hν1 : ‖basisV ν‖ ≤ 1 := by
      have : ‖basisV ν‖ = 1 := by rw [basisV, Pi.norm_single]; norm_num
      linarith
    exact (norm_sub_le _ _).trans (by linarith)
  have hneg : ‖-basisV ν‖ ≤ 2 := by simpa using hn
  have hbound : ∀ᶠ h in l,
      |(plaquette unitSite (smoothPhase h a) μ ν 0 -
          plaquette unitSite (smoothPhase h a) μ ν ((0 : Site) - unitSite ν)) / h ^ 3 -
        contFieldDeriv da dda 0 μ ν ν| ≤ (40 * L) * |h| := by
    filter_upwards [hball, self_mem_nhdsWithin] with h hh1 hne
    have hne' : h ≠ 0 := hne
    have hid := plaquette_zero_difference a da dda ha hda h μ ν
    let R1 := taylorRem a da dda ν (basisV μ) h
    let R2 := taylorRem a da dda μ (basisV ν) h
    let R3 := taylorRem a da dda μ (-basisV ν) h
    let R4 := taylorRem a da dda ν (basisV μ - basisV ν) h
    let R5 := taylorRem a da dda ν (-basisV ν) h
    let Rsum := R1 - R2 - R3 - R4 + R5
    have hb1 : |R1| ≤ 8 * L * |h| ^ 3 :=
      abs_taylorRem_direction_le ha hda hL0 hLip ν hm hh1
    have hb2 : |R2| ≤ 8 * L * |h| ^ 3 :=
      abs_taylorRem_direction_le ha hda hL0 hLip μ hn hh1
    have hb3 : |R3| ≤ 8 * L * |h| ^ 3 :=
      abs_taylorRem_direction_le ha hda hL0 hLip μ hneg hh1
    have hb4 : |R4| ≤ 8 * L * |h| ^ 3 :=
      abs_taylorRem_direction_le ha hda hL0 hLip ν hmn hh1
    have hb5 : |R5| ≤ 8 * L * |h| ^ 3 :=
      abs_taylorRem_direction_le ha hda hL0 hLip ν hneg hh1
    have hRsum : |Rsum| ≤ 40 * L * |h| ^ 3 := by
      have h12 : |R1 - R2| ≤ |R1| + |R2| := abs_sub _ _
      have h123 : |Rsum| ≤ |R1 - R2 - R3 - R4| + |R5| := by
        dsimp [Rsum]; exact abs_add_le _ _
      have h1234 : |R1 - R2 - R3 - R4| ≤ (|R1 - R2| + |R3|) + |R4| := by
        have h1 : |R1 - R2 - R3 - R4| ≤ |R1 - R2 - R3| + |R4| := abs_sub _ _
        have h2 : |R1 - R2 - R3| ≤ |R1 - R2| + |R3| := abs_sub _ _
        linarith
      have hp : 0 ≤ |h| ^ 3 := pow_nonneg (abs_nonneg h) 3
      nlinarith
    have hdiv : (plaquette unitSite (smoothPhase h a) μ ν 0 -
          plaquette unitSite (smoothPhase h a) μ ν ((0 : Site) - unitSite ν)) / h ^ 3 -
        contFieldDeriv da dda 0 μ ν ν = Rsum / h ^ 2 := by
      rw [hid]
      dsimp [Rsum, R1, R2, R3, R4, R5]
      field_simp [hne']
      ring
    rw [hdiv]
    have hh2 : |h| ^ 2 = h ^ 2 := sq_abs h
    have habs : |Rsum / h ^ 2| = |Rsum| / |h| ^ 2 := by
      rw [abs_div, hh2, abs_of_pos (sq_pos_of_ne_zero hne')]
    rw [habs]
    have hpos2 : 0 < |h| ^ 2 := by positivity
    calc |Rsum| / |h| ^ 2 ≤ (40 * L * |h| ^ 3) / |h| ^ 2 :=
          div_le_div_of_nonneg_right hRsum hpos2.le
      _ = 40 * L * |h| := by
          field_simp [show |h| ≠ 0 by positivity]
  have hdiff : Tendsto (fun h : ℝ =>
      (plaquette unitSite (smoothPhase h a) μ ν 0 -
        plaquette unitSite (smoothPhase h a) μ ν ((0 : Site) - unitSite ν)) / h ^ 3 -
      contFieldDeriv da dda 0 μ ν ν) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun h : ℝ => (40 * L) * |h|) ?_ ?_
    · filter_upwards [hbound] with h hb
      simpa [Real.norm_eq_abs] using hb
    · have := hh.abs.const_mul (40 * L)
      simpa using this
  have := hdiff.add_const (contFieldDeriv da dda 0 μ ν ν)
  simpa [add_sub_cancel] using this

theorem divSin_smooth_limit
    (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ ρ y, ‖y‖ ≤ 2 → ‖dda ρ y - dda ρ 0‖ ≤ L * ‖y‖)
    (μ : Fin 4) :
    Tendsto (fun h : ℝ =>
      divSin unitSite (smoothPhase h a) μ 0 / h ^ 3)
      (𝓝[≠] 0) (𝓝 (continuumDivergence da dda 0 μ)) := by
  let l := 𝓝[≠] (0 : ℝ)
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let P0 : Fin 4 → ℝ → ℝ := fun ν h =>
    plaquette unitSite (smoothPhase h a) μ ν 0
  let Pn : Fin 4 → ℝ → ℝ := fun ν h =>
    plaquette unitSite (smoothPhase h a) μ ν ((0 : Site) - unitSite ν)
  have hbase : ∀ ν : Fin 4, Tendsto (fun h : ℝ => (P0 ν h - Pn ν h) / h ^ 3)
      l (𝓝 (contFieldDeriv da dda 0 μ ν ν)) := by
    intro ν
    exact scaled_plaquette_difference_limit a da dda ha hda hL0 hLip μ ν
  have hP0 : ∀ ν : Fin 4, Tendsto (fun h : ℝ => P0 ν h / h ^ 2)
      l (𝓝 (continuumField da 0 μ ν)) := by
    intro ν
    simpa [P0, continuumField] using smooth_plaquette_limit a da ha μ ν
  have hPd : ∀ ν : Fin 4, Tendsto (fun h : ℝ => (P0 ν h - Pn ν h) / h ^ 2)
      l (𝓝 0) := by
    intro ν
    have hprod := hh.mul (hbase ν)
    have hprod0 : Tendsto (fun h : ℝ => h * ((P0 ν h - Pn ν h) / h ^ 3))
        l (𝓝 0) := by simpa using hprod
    refine hprod0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne
    have hne' : h ≠ 0 := hne
    field_simp [hne']
  have hPn : ∀ ν : Fin 4, Tendsto (fun h : ℝ => Pn ν h / h ^ 2)
      l (𝓝 (continuumField da 0 μ ν)) := by
    intro ν
    have hdiff := (hP0 ν).sub (hPd ν)
    have hlim : Tendsto (fun h : ℝ => P0 ν h / h ^ 2 - (P0 ν h - Pn ν h) / h ^ 2)
        l (𝓝 (continuumField da 0 μ ν)) := by simpa using hdiff
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne
    have hne' : h ≠ 0 := hne
    field_simp [hne']
    ring
  have hterm : ∀ ν : Fin 4, Tendsto (fun h : ℝ =>
      (Real.sin (P0 ν h) - Real.sin (Pn ν h)) / h ^ 3)
      l (𝓝 (contFieldDeriv da dda 0 μ ν ν)) := by
    intro ν
    exact sin_scaled_diff_tendsto (hbase ν) (hP0 ν) (hPn ν)
  have hsum : Tendsto (fun h : ℝ => ∑ ν : Fin 4,
      (Real.sin (P0 ν h) - Real.sin (Pn ν h)) / h ^ 3)
      l (𝓝 (∑ ν : Fin 4, contFieldDeriv da dda 0 μ ν ν)) := by
    exact tendsto_finsetSum Finset.univ (fun ν _ => hterm ν)
  have hfun : (fun h : ℝ => divSin unitSite (smoothPhase h a) μ 0 / h ^ 3) =
      fun h : ℝ => ∑ ν : Fin 4,
        (Real.sin (P0 ν h) - Real.sin (Pn ν h)) / h ^ 3 := by
    funext h
    unfold divSin divOf
    rw [Finset.sum_div]
  rw [hfun]
  simpa [continuumDivergence] using hsum


lemma lipschitz_dda_of_contDiff3 {a : Fin 4 → V4 → ℝ}
    {da : Fin 4 → V4 → V4 →L[ℝ] ℝ}
    {dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ))}
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    (hcd : ∀ ρ, ContDiff ℝ 3 (a ρ)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ρ y, ‖y‖ ≤ 2 → ‖dda ρ y - dda ρ 0‖ ≤ L * ‖y‖ := by
  have hdd : ∀ ρ y, fderiv ℝ (fderiv ℝ (a ρ)) y = dda ρ y := by
    intro ρ y
    have hfd : fderiv ℝ (a ρ) = da ρ := by
      funext z
      exact (ha ρ z).fderiv
    rw [hfd]
    exact (hda ρ y).fderiv
  have hρ : ∀ ρ : Fin 4, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y, ‖y‖ ≤ 2 → ‖fderiv ℝ (fderiv ℝ (a ρ)) y -
        fderiv ℝ (fderiv ℝ (a ρ)) 0‖ ≤ L * ‖y‖ := by
    intro ρ
    have hd : ContDiff ℝ 2 (fderiv ℝ (a ρ)) := (hcd ρ).fderiv_right (by norm_num)
    obtain ⟨_, _, hLip⟩ := ConnectionRegularity.c2_data hd
    obtain ⟨L, hL0, hL⟩ := hLip (Metric.closedBall (0 : V4) 2)
      (isCompact_closedBall (0 : V4) 2)
    refine ⟨L, hL0, fun y hy => ?_⟩
    have hyball : y ∈ Metric.closedBall (0 : V4) 2 := by
      simpa [Metric.mem_closedBall] using hy
    have h0ball : (0 : V4) ∈ Metric.closedBall (0 : V4) 2 := by
      simp [Metric.mem_closedBall]
    have h := hL y hyball 0 h0ball
    simpa [dist_eq_norm] using h
  choose L hL0 hL using hρ
  refine ⟨∑ ρ : Fin 4, L ρ, Finset.sum_nonneg (fun ρ _ => hL0 ρ), fun ρ y hy => ?_⟩
  have hle : L ρ ≤ ∑ σ : Fin 4, L σ := by
    apply Finset.single_le_sum (fun σ _ => hL0 σ) (Finset.mem_univ ρ)
  have h1 := hL ρ y hy
  have h2 : L ρ * ‖y‖ ≤ (∑ σ : Fin 4, L σ) * ‖y‖ :=
    mul_le_mul_of_nonneg_right hle (norm_nonneg y)
  have h3 := h1.trans h2
  simpa [hdd] using h3

theorem divSin_smooth_limit_c3
    (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    (hcd : ∀ ρ, ContDiff ℝ 3 (a ρ)) (μ : Fin 4) :
    Tendsto (fun h : ℝ =>
      divSin unitSite (smoothPhase h a) μ 0 / h ^ 3)
      (𝓝[≠] 0) (𝓝 (continuumDivergence da dda 0 μ)) := by
  obtain ⟨L, hL0, hLip⟩ := lipschitz_dda_of_contDiff3 ha hda hcd
  exact divSin_smooth_limit a da dda ha hda hL0 hLip μ

theorem continuum_sourced_maxwell_smooth
    (a : Fin 4 → V4 → ℝ)
    (da : Fin 4 → V4 → V4 →L[ℝ] ℝ)
    (dda : Fin 4 → V4 → (V4 →L[ℝ] (V4 →L[ℝ] ℝ)))
    (ha : ∀ ρ y, HasFDerivAt (a ρ) (da ρ y) y)
    (hda : ∀ ρ y, HasFDerivAt (da ρ) (dda ρ y) y)
    (hcd : ∀ ρ, ContDiff ℝ 3 (a ρ))
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝[≠] (0 : ℝ)))
    (js : ℕ → Fin 4 → Site → ℝ)
    (hloc : ∀ n μ, divSin unitSite (smoothPhase (h n) a) μ 0 = js n μ 0)
    (J : V4 → Fin 4 → ℝ)
    (hsrc : ∀ μ, Tendsto (fun n : ℕ => js n μ 0 / (h n) ^ 3)
      atTop (𝓝 (J 0 μ))) :
    ∀ μ, J 0 μ = continuumDivergence da dda 0 μ := by
  apply continuum_sourced_of_lattice_limits da dda h
    (fun n => smoothPhase (h n) a) js J hloc
  · intro μ
    exact (divSin_smooth_limit_c3 a da dda ha hda hcd μ).comp hh
  · exact hsrc

end E8Action.MaxwellLattice
