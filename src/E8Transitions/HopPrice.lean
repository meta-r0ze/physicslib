import E8Transitions.OneNumber
import E8Transitions.RootHop
import E8Action.GaugeContinuum

/-!
# The price of a hop comes from the triangles

`E8Action.MirrorTick`: the bill of a tick comes from weights of triangles, and matter hops on the twelve silent roots. The triangles take the four directions alike and the hops do not. So the price `c` of a hop was free. Here it is found.

* `wave_reads`: what the triangles of a place read of a long wave of light goes as `q₀² + k²`, for a wave across its own way. `light_rate`: a wave that falls off as `exp(−E t)` has `q₀² = −E²`, and the bill does not push it exactly if `E = |k|`. **So light goes one place for each tick.** No strength is in this.
* `goes`: a long wave of matter with no mass goes `4√2 c` places for a tick. `no_lift`: the even part gives nothing to it.
* **Charges and light last side by side only at one speed** (`LightSpeed.long_sheds`, `long_breaks`). `hop_price`: **so `c = √2/8` for a tick.** `both_prices`: the price of a unit on a link times the price of a flux is then `2`.

**So `c` is no free price once the tick is the unit.** What is left is the strength, and the mass.

**Next to the rates of `ParticleSubstrate.FixedWalk`** (`share`): there a silent hop has `√2/12`. By this it brings `2/3` of the speed, and the forward and backward hops bring the rest.

**Limits.** Long waves and a weak flux. If the links are rough, both speeds change with the roughness, and the price is again the one that makes them one. The number for rough links is not found here.
-/

noncomputable section
namespace E8Transitions.HopPrice
open Finset E8Action.D4Gauge RootHop

/-- The field of a wave with the slopes `q` and the amplitudes `A`. -/
def field (q A : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := q μ * A ν - q ν * A μ

/-- **What the triangles read of a wave.** -/
theorem wave_reads (q A : Fin 4 → ℝ) (across : ∑ μ, q μ * A μ = 0) :
    ∑ p ∈ tri, (∑ μ, ∑ ν, field q A μ ν * area p μ ν) ^ 2 = 384 * (q 0 ^ 2 + ∑ j : Fin 3, q j.succ ^ 2) * ∑ μ, A μ ^ 2 := by
  rw [flux_sum _ fun μ ν => by unfold field; ring]
  simp only [field, Fin.sum_univ_four, Fin.sum_univ_three] at across ⊢
  simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  linear_combination (-384 * (q 0 * A 0 + q 1 * A 1 + q 2 * A 2 + q 3 * A 3)) * across

/-- **Light goes one place for each tick.** With `exp(−E t)` the square `q₀²` is `−E²`. -/
theorem light_rate {E K a : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K) (ha : a ≠ 0) : 384 * (-(E ^ 2) + K ^ 2) * a ^ 2 = 0 ↔ E = K := by
  constructor
  · intro h
    have : E ^ 2 = K ^ 2 := by
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h) ha
    exact (sq_eq_sq₀ hE hK).1 this
  · rintro rfl; ring

/-- **How fast a long wave of matter goes**, along `n`. -/
theorem goes (c : ℝ) (n : Fin 3 → ℝ) (j : Fin 3) : HasDerivAt (fun s : ℝ => motion c (fun i => s * n i) j) (4 * √2 * c * n j) 0 := by
  have one (a : Fin 6) : HasDerivAt (fun s : ℝ => 2 * Real.sin (∑ i, s * n i * SilentLight.six a i) * (SilentLight.six a j / √2)) (2 * (∑ i, n i * SilentLight.six a i) * (SilentLight.six a j / √2)) 0 := by
    have inner : HasDerivAt (fun s : ℝ => ∑ i, s * n i * SilentLight.six a i) (∑ i, n i * SilentLight.six a i) 0 := by
      simpa [mul_assoc, ← mul_sum] using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i, n i * (SilentLight.six a i : ℝ))
    simpa using (inner.sin.const_mul 2).mul_const ((SilentLight.six a j : ℝ) / √2)
  have h := (HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset (Fin 6))) => one a).const_mul c
  unfold motion
  refine h.congr_deriv ?_
  have r : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have half (x : ℝ) : x / √2 = x * √2 / 2 := by
    have r0 : √2 ≠ 0 := by positivity
    rw [div_eq_iff r0]; linear_combination (-(x / 2)) * r
  simp only [half]
  fin_cases j <;> simp [Fin.sum_univ_succ, SilentLight.six] <;> ring

/-- The even part starts with the square of the slope, so it gives no speed. -/
theorem no_lift (c : ℝ) (n : Fin 3 → ℝ) : HasDerivAt (fun s : ℝ => lift c 0 (fun i => s * n i)) 0 0 := by
  have one (a : Fin 6) : HasDerivAt (fun s : ℝ => 2 * (1 - Real.cos (∑ i, s * n i * SilentLight.six a i))) 0 0 := by
    have inner : HasDerivAt (fun s : ℝ => ∑ i, s * n i * SilentLight.six a i) (∑ i, n i * SilentLight.six a i) 0 := by
      simpa [mul_assoc, ← mul_sum] using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i, n i * (SilentLight.six a i : ℝ))
    simpa using (inner.cos.const_sub 1).const_mul 2
  have h := ((HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset (Fin 6))) => one a).const_add 0).const_mul c
  unfold lift
  simpa using h

/-- **The price of a hop.** -/
theorem hop_price (c : ℝ) : 4 * √2 * c = 1 ↔ c = √2 / 8 := by
  have r : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · intro h; linear_combination (√2 / 8) * h - c / 2 * r
  · rintro rfl; linear_combination r / 2

/-- The two prices of a link, with light as fast as matter. -/
theorem both_prices {e b c : ℝ} (hc : c = √2 / 8) (fast : e * b = 64 * c ^ 2) : e * b = 2 := by
  have r : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [fast, hc]; linear_combination r

/-- At the rate `√2/12` the silent hops bring two thirds of the speed. -/
theorem share : 4 * √2 * (√2 / 12) = 2 / 3 := by
  have r : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination r / 3

end E8Transitions.HopPrice
