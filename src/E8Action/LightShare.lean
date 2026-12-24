import E8Action.WeakField
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Light moves at the free share

A mode spread over `n` channels takes one tick: the channels mix by `C`, then channel `j` moves the mode by `d j`.
Closure names no channel, so the mixing keeps the equal state.

* `equal_mode_speed`: the long wave that starts from the equal state moves at the average of the `d j`.
* `free_share_speed`: if a channel moves the mode one step when it is free and holds it when it is used, and `p j` is
  how much of it is used, the speed is `1 - K/ν` with `K = Σ p j`. The `p j` need not be whole.

Without mixing nothing averages: a signal in one free channel moves at full speed
(`E8Transitions.Fill.tagged_crossing`).

**Premises:** light is the equal mode of a sector's channels; a used channel holds it for that tick; the mode varies
smoothly with its wave number (true when the equal state is the only one the mixing keeps).
-/

noncomputable section
namespace E8Action.LightShare
open Finset Matrix

/-- **The equal mode moves at the average step.** `lam k` is the phase factor per tick of the wave `k`. -/
theorem equal_mode_speed {n : ℕ} (hn : 0 < n) (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (into : ∀ j, ∑ i, C i j = 1) (outof : ∀ i, ∑ j, C i j = 1)
    {psi : ℝ → Fin n → ℂ} {psi₁ : Fin n → ℂ} {lam : ℝ → ℂ} {lam₁ : ℂ}
    (tick : ∀ k i, Complex.exp (-(Complex.I * (d i * k : ℝ))) * ∑ j, C i j * psi k j = lam k * psi k i)
    (h0 : ∀ i, psi 0 i = 1) (l0 : lam 0 = 1)
    (hpsi : ∀ i, HasDerivAt (fun k => psi k i) (psi₁ i) 0) (hlam : HasDerivAt lam lam₁ 0) :
    lam₁ = -(Complex.I * ((∑ i, d i) / n : ℝ)) := by
  have phase (i : Fin n) : HasDerivAt (fun k : ℝ => Complex.exp (-(Complex.I * (d i * k : ℝ))))
      (-(Complex.I * (d i : ℝ))) 0 := by
    have h : HasDerivAt (fun k : ℝ => ((d i * k : ℝ) : ℂ)) ((d i : ℝ) : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (d i)).ofReal_comp
    simpa using ((h.const_mul Complex.I).fun_neg).cexp
  have mix (i : Fin n) : HasDerivAt (fun k => ∑ j, C i j * psi k j) (∑ j, C i j * psi₁ j) 0 :=
    HasDerivAt.fun_sum fun j _ => (hpsi j).const_mul (C i j)
  have left := HasDerivAt.fun_sum (u := univ) fun i _ => (phase i).fun_mul (mix i)
  have right := HasDerivAt.fun_sum (u := univ) fun i _ => hlam.fun_mul (hpsi i)
  have same : (fun k => ∑ i, Complex.exp (-(Complex.I * (d i * k : ℝ))) * ∑ j, C i j * psi k j) =
      fun k => ∑ i, lam k * psi k i := funext fun k => sum_congr rfl fun i _ => tick k i
  rw [same] at left
  have e := left.unique right
  simp only [h0, l0, mul_one, outof, one_mul, mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  rw [sum_comm] at e
  simp only [← sum_mul, into, one_mul] at e
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e := add_right_cancel e
  push_cast
  rw [sum_neg_distrib, ← mul_sum] at e
  field_simp
  linear_combination -e

/-- **The free share.** -/
theorem free_share_speed {n : ℕ} (p : Fin n → ℝ) :
    (∑ i, (1 - p i)) / n = WeakField.clockSpeed n (∑ i, p i) := by
  simp [WeakField.clockSpeed, sum_sub_distrib]

end E8Action.LightShare
