import E8Transitions.RootHop
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# How far does a pulse go?

With forward hops nothing gets past one hop for each tick (`Space.one_hop`). In a pulse of silent hops this limit is not strict. This module gives what takes its place.

Let one hop of the total change a place by one at most, along some direction (`Near`), and let `B` be the most that the hops at one address add up to.
* `far_power`: `k` hops do not get past `k` places.
* `far_pulse`: **after `t` ticks the amplitude at `n` places or more is at most `(B t)ⁿ/n! · e^{B t}`.**
* `edge`: so past the edge `n ≥ e² · 2 B t` it is at most `e^{−n}`, and less with each place. **The spread has a top speed again**, up to an amplitude that falls off faster than any number for each place.
* `silent_near`: a silent hop on E8 changes each of the three numbers of a place by one hop at most, and the common tick by none.

**So the top on the spread of the distances stays** (`PMCosmology.Ceiling.births_no_faster`, `PMCosmology.WaysToGrow.reach`): in proportion to time. With silent hops the speed is set by the price of a hop and not by the count of ticks, and the edge is not sharp.

The addresses are finitely many here, and the bound does not depend on how many.
-/

noncomputable section
namespace E8Transitions.Reach
open Matrix Finset E8Action OnePulse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One hop changes the place by one at most. -/
def Near (p : ι → ℤ) (H : Matrix ι ι ℂ) : Prop := ∀ x y, H x y ≠ 0 → |p x - p y| ≤ 1

/-- **`k` hops do not get past `k` places.** -/
theorem far_power {p : ι → ℤ} {H : Matrix ι ι ℂ} (near : Near p H) (k : ℕ) : ∀ x y, (H ^ k) x y ≠ 0 → |p x - p y| ≤ k := by
  induction k with
  | zero =>
    intro x y h
    have : x = y := by by_contra n; exact h (by simp [Matrix.one_apply_ne n])
    simp [this]
  | succ k ih =>
    intro x y h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have a := near x z (left_ne_zero_of_mul hz)
    have b := ih z y (right_ne_zero_of_mul hz)
    have t := abs_sub_le (p x) (p z) (p y)
    push_cast; linarith

/-- The size of a word of `k` hops. -/
theorem size_power {H : Matrix ι ι ℂ} {B : ℝ} (hB : 0 ≤ B) (sum : ∀ x, ∑ y, ‖H x y‖ ≤ B) (k : ℕ) : ∀ x y, ‖(H ^ k) x y‖ ≤ B ^ k := by
  induction k with
  | zero => intro x y; by_cases h : x = y <;> simp [h]
  | succ k ih =>
    intro x y
    rw [pow_succ', Matrix.mul_apply]
    calc ‖∑ z, H x z * (H ^ k) z y‖ ≤ ∑ z, ‖H x z‖ * B ^ k := (norm_sum_le _ _).trans (sum_le_sum fun z _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih z y) (norm_nonneg _))
      _ = (∑ z, ‖H x z‖) * B ^ k := by rw [sum_mul]
      _ ≤ B * B ^ k := mul_le_mul_of_nonneg_right (sum x) (pow_nonneg hB k)
      _ = B ^ (k + 1) := by ring

/-- The pulse after `t` ticks, as a sum over the number of hops. -/
theorem pulse_sum (H : Matrix ι ι ℂ) (t : ℕ) (x y : ι) : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * ((-Complex.I * t) ^ k * (H ^ k) x y)) ((pulse H ^ t) x y) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have e : pulse H ^ t = NormedSpace.exp ((-Complex.I * t) • H) := by
    rw [pulse, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-Complex.I * t) • H)
  have s : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((-Complex.I * t) • H) ^ k) (pulse H ^ t) := by rw [e]; exact s
  have m := (s.map (Matrix.entryAddHom ℂ x y : Matrix ι ι ℂ →+ ℂ) (continuous_id.matrix_elem x y))
  have each : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ • ((-Complex.I * t) • H) ^ k) x y = (k.factorial : ℂ)⁻¹ * ((-Complex.I * t) ^ k * (H ^ k) x y) := fun k => by
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have m' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • ((-Complex.I * t) • H) ^ k) x y) ((pulse H ^ t) x y) := m
  simpa only [each] using m'

/-- The rest of the exponential. -/
theorem rest_small {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : Summable (fun j : ℕ => s ^ (j + n) / (j + n).factorial) ∧ ∑' j : ℕ, s ^ (j + n) / (j + n).factorial ≤ s ^ n / n.factorial * Real.exp s := by
  have e : HasSum (fun j : ℕ => s ^ j / j.factorial) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
  have a : Summable fun j : ℕ => s ^ (j + n) / (j + n).factorial := (summable_nat_add_iff n).2 e.summable
  refine ⟨a, ?_⟩
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine a.tsum_le_tsum (fun j => ?_) (e.summable.mul_left _)
  have f : (n.factorial * j.factorial : ℝ) ≤ (j + n).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (by rw [mul_comm]; exact Nat.factorial_mul_factorial_dvd_factorial_add j n)
  rw [div_mul_div_comm, ← pow_add, add_comm n j]
  exact div_le_div_of_nonneg_left (pow_nonneg hs _) (by positivity) f

/-- **After `t` ticks the amplitude at `n` places or more is at most `(B t)ⁿ/n! · e^{B t}`.** -/
theorem far_pulse {p : ι → ℤ} {H : Matrix ι ι ℂ} (near : Near p H) {B : ℝ} (hB : 0 ≤ B) (sum : ∀ x, ∑ y, ‖H x y‖ ≤ B) (t n : ℕ) {x y : ι} (far : (n : ℤ) ≤ |p x - p y|) :
    ‖(pulse H ^ t) x y‖ ≤ (B * t) ^ n / n.factorial * Real.exp (B * t) := by
  have s := pulse_sum H t x y
  have z : ∀ k < n, ((k.factorial : ℂ)⁻¹) * ((-Complex.I * t) ^ k * (H ^ k) x y) = 0 := fun k hk => by
    have : (H ^ k) x y = 0 := by
      by_contra h
      have := far_power near k x y h
      omega
    simp [this]
  have hs : 0 ≤ B * t := by positivity
  obtain ⟨sm, le⟩ := rest_small hs n
  have shift := (hasSum_nat_add_iff' n).2 s
  rw [Finset.sum_eq_zero (fun k hk => z k (Finset.mem_range.1 hk)), sub_zero] at shift
  refine le_trans ?_ le
  rw [← shift.tsum_eq]
  refine tsum_of_norm_bounded sm.hasSum fun j => ?_
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast, mul_pow, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (size_power hB sum _ x y) (by positivity)

/-- **Past the edge the amplitude falls off**: `e^{−n}` at `n` places, for `n` at least `2 e² B t`. -/
theorem edge {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (past : 2 * Real.exp 2 * s ≤ n) : s ^ n / n.factorial * Real.exp s ≤ Real.exp (-n) := by
  have fac : (n : ℝ) ^ n / n.factorial ≤ Real.exp n := by
    have := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    exact this
  have e2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have h1 : s ≤ n / (2 * Real.exp 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : s ^ n ≤ (n : ℝ) ^ n * (1 / (2 * Real.exp 2)) ^ n := by
    rw [← mul_pow, mul_one_div]; exact pow_le_pow_left₀ hs h1 n
  have small : s ≤ n * Real.log 2 := by
    have l : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have b : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg n0 (sub_nonneg.2 b), mul_nonneg (mul_nonneg n0 (sub_nonneg.2 b)) (sub_nonneg.2 l)]
  have two : Real.exp s ≤ 2 ^ n := by
    calc Real.exp s ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.2 small
      _ = 2 ^ n := by rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc s ^ n / n.factorial * Real.exp s ≤ ((n : ℝ) ^ n * (1 / (2 * Real.exp 2)) ^ n) / n.factorial * 2 ^ n := by gcongr
    _ = (n : ℝ) ^ n / n.factorial * (Real.exp 2)⁻¹ ^ n := by
        rw [one_div, mul_inv, mul_pow, inv_pow 2 n]; field_simp
    _ ≤ Real.exp n * (Real.exp 2)⁻¹ ^ n := by gcongr
    _ = Real.exp (-n) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- **A silent hop changes each number of a place by one hop at most**, and the common tick by none. A place counts half hops. -/
theorem silent_near : (∀ r ∈ E8Action.ClockAlignment.sliceRoots, ∀ i, |Space.place r i| ≤ 2) ∧ ∀ i, Space.place RestTicks.stillTick i = 0 := by decide +kernel

end E8Transitions.Reach
