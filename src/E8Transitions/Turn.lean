import E8Transitions.Smallest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The turn at the smallest state

A loaded site runs its clock at `√(1 - K/ν)` of the free one (`CapacityMetric`, equal shares). Let every site of
a region carry the same load, and let `v = 1` be the size at which all sites are full. A kept load then fills
the share `1/v`. The smooth law `3H² = ρ + Λ` is read on the site's own clock. Read in lattice ticks it is
`3H² = (ρ + Λ)(1 - 1/v)`.

* `tick_rate`: the factor. The rate goes to zero at the full state, and the smooth law comes back when the load
  is thin (`thin`).
* `turn_dust`: with `Λ = 0` the size is `v = 1 + (3/4) ρ_c t²`. `turn`: with `Λ` it is a `cosh`. Both hold at
  every tick and are the same in both directions of time, so there is a smallest state and no infinite density.
* `knit`, `knit_run`: without `Λ` this is an exact rule for whole numbers of sites: each tick adds `k` more than
  the last tick did. It is reversible.
* `whole_rate`: a rule of this kind that is linear with whole coefficients has growth factor `1` per tick, or
  more than `5/2`. A small `Λ` cannot come from it.

**Reading:** the clock factor of a static round load is used for a uniformly loaded region. `ρ_c` and `Λ` are not
fixed here.
-/

noncomputable section
namespace E8Transitions.Turn
open Real

/-- The law read in lattice ticks: a local rate `h` seen through the clock factor. -/
theorem tick_rate {h ρ Λ K ν : ℝ} (hK : K ≤ ν) (hν : 0 < ν) (law : 3 * h ^ 2 = ρ + Λ) :
    3 * (√(E8Action.WeakField.clockSpeed ν K) * h) ^ 2 = (ρ + Λ) * (1 - K / ν) := by
  have e : E8Action.WeakField.clockSpeed ν K = 1 - K / ν := by
    unfold E8Action.WeakField.clockSpeed; field_simp
  have p : 0 ≤ 1 - K / ν := by rw [sub_nonneg, div_le_one hν]; exact hK
  rw [e, mul_pow, Real.sq_sqrt p, ← law]; ring

/-- When the load is thin the smooth law comes back. -/
theorem thin (Λ ρ : ℝ) : Filter.Tendsto (fun v : ℝ => (ρ + Λ) * (1 - 1 / v)) Filter.atTop (nhds (ρ + Λ)) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds.div_atTop Filter.tendsto_id : Filter.Tendsto (fun v : ℝ => 1 / v) _ (nhds 0))).const_mul
      (ρ + Λ)

/-- **The turn without `Λ`.** `v = 1 + (3/4) ρ_c t²` obeys the law at every tick. Here `H = v'/(3v)`. -/
theorem turn_dust {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    let v := fun s : ℝ => 1 + 3 / 4 * c * s ^ 2
    HasDerivAt v (3 / 2 * c * t) t ∧
      3 * (3 / 2 * c * t / (3 * v t)) ^ 2 = c / v t * (1 - 1 / v t) := by
  intro v
  refine ⟨((((hasDerivAt_id' t).fun_pow 2).const_mul (3 / 4 * c)).const_add 1).congr_deriv
    (by push_cast; ring), ?_⟩
  have hv : 0 < v t := by positivity
  have e : v t - 1 = 3 / 4 * c * t ^ 2 := by simp only [v]; ring
  field_simp
  linear_combination (-12 * c) * e

/-- **The turn with `Λ`.** -/
theorem turn {c Λ : ℝ} (hc : 0 ≤ c) (hΛ : 0 < Λ) (t : ℝ) :
    let w := √(3 * Λ)
    let v := fun s : ℝ => ((c + Λ) * cosh (w * s) - (c - Λ)) / (2 * Λ)
    let v₁ := (c + Λ) * (w * sinh (w * t)) / (2 * Λ)
    HasDerivAt v v₁ t ∧ 1 ≤ v t ∧ v 0 = 1 ∧ v (-t) = v t ∧
      3 * (v₁ / (3 * v t)) ^ 2 = (c / v t + Λ) * (1 - 1 / v t) := by
  intro w v v₁
  have hw : w ^ 2 = 3 * Λ := Real.sq_sqrt (by positivity)
  have hv1 : 1 ≤ v t := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [one_le_cosh (w * t)]
  refine ⟨?_, hv1, ?_, ?_, ?_⟩
  · refine (((((hasDerivAt_id' t).const_mul w).cosh).const_mul (c + Λ)).sub_const _ |>.div_const _).congr_deriv ?_
    simp only [v₁]; ring
  · simp only [v, mul_zero, cosh_zero]; field_simp; ring
  · simp only [v, mul_neg, cosh_neg]
  · have hv : 0 < v t := by linarith
    have hq : v₁ ^ 2 = 3 * (c + Λ * v t) * (v t - 1) := by
      have hs : sinh (w * t) ^ 2 = cosh (w * t) ^ 2 - 1 := by rw [cosh_sq]; ring
      have : v₁ ^ 2 = (c + Λ) ^ 2 * (3 * Λ * (cosh (w * t) ^ 2 - 1)) / (4 * Λ ^ 2) := by
        rw [← hs, ← hw]; simp only [v₁]; ring
      rw [this]; simp only [v]; field_simp; ring
    rw [div_pow, hq]; field_simp

/-- One tick of the knitting rule: sites last tick and this tick. Each tick adds `k` more than the last. -/
def knit (k : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (x.2, 2 * x.2 - x.1 + k)

/-- **Reversible.** Any rule `n_next = g(n_now) - n_last` is; here is this one. -/
theorem knit_bijective (k : ℤ) : Function.Bijective (knit k) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => (2 * y.1 - y.2 + k, y.1), fun x => ?_, fun y => ?_⟩ <;>
    ext <;> simp [knit] <;> ring

/-- From a turn at `n` sites, `t` ticks add `k t(t+1)/2`. This is the whole-number form of `turn_dust`. -/
theorem knit_run (k n : ℤ) (t : ℕ) :
    2 * ((knit k)^[t] (n, n)).2 = 2 * n + k * (t * (t + 1)) ∧
      2 * ((knit k)^[t] (n, n)).1 = 2 * n + k * (t * (t - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [knit]
    push_cast
    constructor
    · linear_combination 2 * ih.1 - ih.2
    · linear_combination ih.1

/-- **Whole rules grow fast or not at all.** The reversible linear rule `n_next = m n_now - n_last` with whole `m`
has growth factor `s` with `s + 1/s = m`. Then `s = 1` or `s > 5/2`. -/
theorem whole_rate {s : ℝ} (hs : 1 ≤ s) (m : ℤ) (h : s + 1 / s = m) : s = 1 ∨ 5 / 2 < s := by
  have hp : 0 < s := by linarith
  have e : s ^ 2 + 1 = m * s := by rw [← h]; field_simp
  rcases le_or_gt m 2 with hm | hm
  · left
    have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    nlinarith [sq_nonneg (s - 1)]
  · right
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hc)]

end E8Transitions.Turn
