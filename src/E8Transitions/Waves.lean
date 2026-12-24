import E8Transitions.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# How a wave thins

* `label_kept`: a wave keeps its step label `k` while the substrate grows, because the update is the same at
  every site.
* `rate`: at length factor `a` the step is worth `k/a`, so the phase turns at the rate `√(m² + (k/a)²)`
  (`onShell_iff`: this is the light cone rule with rest rate `m`).
* `light_density`: a kept count of waves with no rest rate has density `Nk/a⁴`. The extra `1/a` is the
  slowing of the phase. `rest_density`: a carrier at rest has `Nm/a³`.
* `carrier_pressure`, `pressure_bounds`: in between, the pressure is between `0` and `ρ/3`.

**Premise:** energy is the phase per unit time (`ModeRecord`).
-/

noncomputable section
namespace E8Transitions.Waves
open Real

/-- **The step label is kept.** If the update commutes with a step, a state on which the step is the number
`c` stays one. -/
theorem label_kept {V : Type*} [AddCommGroup V] [Module ℂ V] (U T : V →ₗ[ℂ] V)
    (h : U ∘ₗ T = T ∘ₗ U) {ψ : V} {c : ℂ} (hψ : T ψ = c • ψ) : T (U ψ) = c • U ψ := by
  rw [← LinearMap.comp_apply, ← h, LinearMap.comp_apply, hψ, map_smul]

/-- Phase per unit time of a wave with step label `k` and rest rate `m`. -/
def rate (m k a : ℝ) : ℝ := √(m ^ 2 + (k / a) ^ 2)

/-- The rate is what the grown metric `(-1, a², a², a²)` asks of a phase `kx - ωt`. -/
theorem onShell_iff {m k a ω : ℝ} (hω : 0 ≤ ω) :
    -ω ^ 2 + k ^ 2 / a ^ 2 = -m ^ 2 ↔ ω = rate m k a := by
  rw [rate, eq_comm (a := ω), Real.sqrt_eq_iff_eq_sq (by positivity) hω, div_pow]
  constructor <;> intro h <;> linarith

/-- Density of `N` kept waves. -/
def density (N m k a : ℝ) : ℝ := N * rate m k a / a ^ 3

/-- **Light thins as `1/a⁴`.** -/
theorem light_density {N k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    density N 0 k a = Continuity.radiationDensity (N * k) a := by
  have : rate 0 k a = k / a := by
    rw [rate, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
  rw [density, this, Continuity.radiationDensity]
  field_simp

/-- **A carrier at rest thins as `1/a³`.** -/
theorem rest_density {N m a : ℝ} (hm : 0 ≤ m) :
    density N m 0 a = Continuity.homogeneousDensity (N * m) a := by
  have : rate m 0 a = m := by
    rw [rate, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hm]
  rw [density, this, Continuity.homogeneousDensity]

/-- Pressure of `N` kept waves. -/
def pressure (N m k a : ℝ) : ℝ := density N m k a * (k / a) ^ 2 / (3 * rate m k a ^ 2)

/-- **Conservation gives the pressure**: `ρ' = -3 (ρ + p)/a`. -/
theorem carrier_pressure {N m k a : ℝ} (ha : 0 < a) (hr : 0 < m ^ 2 + (k / a) ^ 2) :
    HasDerivAt (density N m k) (-3 * (density N m k a + pressure N m k a) / a) a := by
  have hr' : 0 < rate m k a := Real.sqrt_pos.2 hr
  have h1 : HasDerivAt (fun x : ℝ => k / x) (-k / a ^ 2) a := by
    simpa using (hasDerivAt_const a k).fun_div (hasDerivAt_id' a) ha.ne'
  have h2 := ((h1.fun_pow 2).const_add (m ^ 2)).sqrt hr.ne'
  have h3 := (h2.const_mul N).fun_div ((hasDerivAt_id' a).fun_pow 3) (pow_ne_zero 3 ha.ne')
  refine h3.congr_deriv ?_
  change _ = -3 * (N * rate m k a / a ^ 3 +
    N * rate m k a / a ^ 3 * (k / a) ^ 2 / (3 * rate m k a ^ 2)) / a
  change (N * (_ / (2 * rate m k a)) * a ^ 3 - N * rate m k a * _) / (a ^ 3) ^ 2 = _
  push_cast
  field_simp
  ring

/-- The pressure is between that of rest and that of light. -/
theorem pressure_bounds {N m k a : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hr : 0 < m ^ 2 + (k / a) ^ 2) :
    0 ≤ pressure N m k a ∧ pressure N m k a ≤ density N m k a / 3 := by
  have hr' : 0 < rate m k a := Real.sqrt_pos.2 hr
  have hd : 0 ≤ density N m k a := by unfold density; positivity
  have sq : rate m k a ^ 2 = m ^ 2 + (k / a) ^ 2 := Real.sq_sqrt hr.le
  refine ⟨by unfold pressure; positivity, ?_⟩
  rw [pressure, div_le_div_iff₀ (by positivity) (by norm_num), sq]
  nlinarith [mul_nonneg hd (sq_nonneg m)]

end E8Transitions.Waves
