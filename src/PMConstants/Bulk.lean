import PMConstants.Depth
import PMSubstrate.E8Values
import Mathlib.Tactic

/-!
# Bulk propagation

Composition fixes the attenuation law after a per-step survival probability
has been specified. It does not identify that probability with α or 1-α.
Half of the odd clock period is not a count of discrete full hops.
-/

noncomputable section
namespace PMConstants.Bulk

theorem discrete_attenuation (f : ℕ → ℝ) (p : ℝ) (h0 : f 0 = 1)
    (h1 : f 1 = p) (hcomp : ∀ m n, f (m+n) = f m * f n) :
    ∀ n, f n = p^n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [hcomp, ih, h1, pow_succ]

/-- No integer full-hop count is half a 43-state clock. -/
theorem no_integer_half_period : ¬ ∃ n : ℕ, 2*n = 43 := by omega

/-- The shortest graph distance between clock vertices is at most 21.
The continuous circumference/diameter model is a separate construction. -/
theorem cyclic_distance_bound (x : Fin PMSubstrate.E8Values.Delta) : min x.val (43-x.val) ≤ 21 := by
  have := x.isLt
  omega

/-- A positive half-step is uniquely fixed once its square is the full-step
survival. Requiring such a subdivision is an extra propagation model. -/
theorem half_step_unique {p q : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q) (hsq : q^2 = p) :
    q = Real.sqrt p := by
  have h := Real.sqrt_sq hq
  rw [hsq] at h
  exact h.symm

def halfDepth (p : ℝ) : ℝ := (Real.sqrt p)^PMSubstrate.E8Values.Delta

theorem half_depth_squared {p : ℝ} (hp : 0 ≤ p) : (halfDepth p)^2 = p^PMSubstrate.E8Values.Delta := by
  unfold halfDepth
  rw [← pow_mul, Nat.mul_comm PMSubstrate.E8Values.Delta 2, pow_mul, Real.sq_sqrt hp]

end PMConstants.Bulk
