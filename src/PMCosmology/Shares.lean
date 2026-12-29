import E8Transitions.Continuity
import PersistenceMechanics.Selection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Which part of the budget wins

As the substrate grows, each part of the load thins at its own rate. Time here is `n = ln a`.

* `matter_thins`, `light_thins`: a kept count thins as `e^{-3n}`, light as `e^{-4n}`. A constant part does
  not thin.
* `share_logistic`: a part's share obeys the logistic law at the difference of the two rates: `3` for the
  constant part against matter, `4` against light, `1` for matter against light.
* `doubling`: one doubling of size takes a share `x` to `8x/(1 + 7x)`. This map has no chaos.
* `slowest_wins`: the eras are PM's selection principle, with thinning as the cost.
* `life`: matter and a constant part together give `x = tanh²(3ht/2)`, where `h` is the final rate.
-/

noncomputable section
namespace PMCosmology.Shares
open E8Transitions
open Finset Filter Topology

/-- A kept count thins as `e^{-3n}`. -/
theorem matter_thins (N n : ℝ) :
    Continuity.homogeneousDensity N (Real.exp n) = N * Real.exp (-3 * n) := by
  rw [Continuity.homogeneousDensity, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
  norm_num

/-- Light also loses energy as lengths stretch, so it thins as `e^{-4n}`. -/
theorem light_thins (N n : ℝ) :
    Continuity.radiationDensity N (Real.exp n) = N * Real.exp (-4 * n) := by
  rw [Continuity.radiationDensity, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
  norm_num

/-- Share of a load that thins as `e^{-mN}` beside one that thins as `e^{-nN}`; `N = ln a`. -/
def share (u v m n N : ℝ) : ℝ :=
  u * Real.exp (-m * N) / (u * Real.exp (-m * N) + v * Real.exp (-n * N))

/-- **Shares are logistic** in the logarithm of size, at the difference of the two thinning rates. -/
theorem share_logistic {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m n N : ℝ) :
    HasDerivAt (share u v m n) ((n - m) * share u v m n N * (1 - share u v m n N)) N := by
  have e (k : ℝ) : HasDerivAt (fun N => Real.exp (-k * N)) (Real.exp (-k * N) * -k) N := by
    simpa using ((hasDerivAt_id' N).const_mul (-k)).exp
  have hp : u * Real.exp (-m * N) + v * Real.exp (-n * N) ≠ 0 := by positivity
  have q := ((e m).const_mul u).fun_div (((e m).const_mul u).fun_add ((e n).const_mul v)) hp
  refine q.congr_deriv ?_
  unfold share
  field_simp
  ring

/-- **One doubling of size.** Matter thins by `2³ = 8`, so the constant part's odds grow eightfold. -/
theorem doubling {u v N : ℝ} (hu : 0 < u) (hv : 0 < v) :
    share u v 0 3 (N + Real.log 2) = 8 * share u v 0 3 N / (1 + 7 * share u v 0 3 N) := by
  have h8 : Real.exp (-3 * Real.log 2) = 1 / 8 := by
    rw [show -3 * Real.log 2 = -(Real.log 2 * (3 : ℕ)) by push_cast; ring, Real.exp_neg,
      Real.exp_mul, Real.exp_log two_pos]
    norm_num
  have h : Real.exp (-3 * (N + Real.log 2)) = Real.exp (-3 * N) / 8 := by
    rw [mul_add, Real.exp_add, h8]; ring
  unfold share
  rw [h]
  have := Real.exp_pos (-3 * N)
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  field_simp
  ring

/-- **The universe's epochs are PM's selection principle.** Read thinning as cost and `ln a` as time: the
slowest-thinning part ends with the whole budget. -/
theorem slowest_wins {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) (n : ι → ℝ) :
    Tendsto (fun N => ∑ i ∈ univ.filter (fun i => n i = univ.inf' univ_nonempty n),
      PersistenceMechanics.Selection.survivor p 1 (fun k => n k * N) i) atTop (𝓝 1) :=
  PersistenceMechanics.Selection.selection_principle hp one_pos (fun k N => n k * N) n fun i => by simp

/-- The life of a universe with matter and a constant part: `x = tanh²(3H∞t/2)` solves the logistic law
`x' = 3H x(1-x)` at the rate `H = H∞/√x` that the expansion law gives. -/
theorem life {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    let x := fun t => Real.tanh (3 * h * t / 2) ^ 2
    HasDerivAt x (3 * (h / √(x t)) * x t * (1 - x t)) t := by
  intro x
  have hθ : 0 < 3 * h * t / 2 := by positivity
  have hs : 0 < Real.sinh (3 * h * t / 2) := Real.sinh_pos_iff.2 hθ
  have hc := Real.cosh_pos (3 * h * t / 2)
  have hT : 0 < Real.tanh (3 * h * t / 2) := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hsq : √(x t) = Real.tanh (3 * h * t / 2) := Real.sqrt_sq hT.le
  have l : HasDerivAt (fun t => 3 * h * t / 2) (3 * h / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul (3 * h)).div_const 2
  have d : HasDerivAt (fun t => Real.tanh (3 * h * t / 2))
      ((1 - Real.tanh (3 * h * t / 2) ^ 2) * (3 * h / 2)) t := by
    have q := (l.sinh).fun_div l.cosh hc.ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    convert q using 1
    field_simp
  rw [hsq]
  convert d.fun_pow 2 using 1
  simp only [x]
  field_simp
  ring

end PMCosmology.Shares
