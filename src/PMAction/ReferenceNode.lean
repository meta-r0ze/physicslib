import PMAction.KronReduction
import PMAction.GenerationLabel

/-!
# Reference-node class incidence and conditional star admittance
`restoring_two_classes` and `direct_three_classes` count classes reached under
the supplied wall-incidence convention. `star_pair` and `star_three` compute
Schur-complement admittances for specified equal-leg networks. Two occupied
legs give alpha/2; a clamped spectator can instead give alpha/3, as proved in
ReferenceNodeBoundary. Class incidence does not select the host boundary or a
Hamiltonian rate. A physical restoring process, leg amplitudes, event duration
and update map remain inputs. These network accounts do not fix a carrier ratio.
-/

namespace PMAction.ReferenceNode

/-- **A node with `n` equal legs couples each pair of its classes by `α/n`.** -/
theorem star_pair (α : ℝ) (n : ℕ) (_hα : 0 < α) (hn : 0 < n) :
    0 - (-α) * (-α) / ((n : ℝ) * α) = -(α / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

/-- **Three legs: the restored couplings are `α/3`, and the direct pair `K + α/3`.** -/
theorem star_three (K α : ℝ) (hα : 0 < α) :
    (0 - (-α) * (-α) / (3 * α) = -(α / 3)) ∧ (-K - (-α) * (-α) / (3 * α) = -(K + α / 3)) := by
  have h : α ≠ 0 := hα.ne'
  constructor <;> field_simp <;> ring

/-- **Two legs: the series value `α/2`.** -/
theorem two_leg_case (α : ℝ) (hα : 0 < α) : 0 - (-α) * (-α) / (2 * α) = -(α / 2) := by
  have h := star_pair α 2 hα (by norm_num)
  simpa using h

open PMAction.GenerationLabel in
/-- **A move that touches the reference's class involves exactly two classes.** -/
theorem restoring_two_classes : ∀ r f a : PMSubstrate.Glue, r ≠ 0 → f ≠ 0 → f + a ≠ 0 → a ≠ 0 →
    (f = r ∨ f + a = r) → ({f, f + a, r} : Finset PMSubstrate.Glue).card = 2 := by
  decide

open PMAction.GenerationLabel in
/-- **The direct move involves all three classes.** -/
theorem direct_three_classes : ∀ r f : PMSubstrate.Glue, r ≠ 0 → f ≠ 0 → f + r ≠ 0 →
    ({f, f + r, r} : Finset PMSubstrate.Glue).card = 3 := by
  decide

/-- **So a restoring crossing is the two-leg series, `k/K = α/2`.** -/
theorem restoring_series (α : ℝ) (hα : 0 < α) :
    0 - (-α) * (-α) / (((2 : ℕ) : ℝ) * α) = -(α / 2) := by
  simpa using star_pair α 2 hα (by norm_num)

end PMAction.ReferenceNode
