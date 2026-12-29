import E8Transitions.FallInStep
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Can events that keep the phase bring light in step?

`FallInStep` is for events with no memory of the phase. Here is the other case, for light that is weak, so that a place for a pair is seldom full. Then all waves, those of light and those of pairs, exchange as amplitudes do: one matrix `U` with nothing lost, for a tick or for any number of ticks.

**What a wave holds.** `M i j` is the mean of what the waves `i` and `j` have together, with their phase. A wave can also be a mix of many, with the weights `x`. It holds `x* M x`. **In step** means that one such mix holds much. So the test is the most that any mix holds.
* `never_brighter`: **if no mix holds more than `B` before, none does after.** This is for each exchange that keeps the phase, with any number of places and waves, and for all ticks together.
* `part_too`: also for the waves of light alone, with the pairs left out.
* `same_most`: and the bound is not lost: an exchange can be run back.

**So with weak light the phase does not help.** What one place does is in step with the light that was there, and only this. Light in many waves with no common phase stays so. Together with `FallInStep`: a wave gets brighter than all that was there only if places are often full, and then full places work against it.

**Limits.** This is for exchanges that are linear in the amplitudes. Full places make them not linear. For one place with chances this is `FallInStep`. For many places that are often full and keep the phase it is `RareBright`.
-/

noncomputable section
namespace E8Transitions.Brightest
open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- What the mix `x` holds. -/
def holds (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re
def size (x : ι → ℂ) : ℝ := (star x ⬝ᵥ x).re

theorem moves (M : Matrix ι ι ℂ) (U : Matrix κ ι ℂ) (x : κ → ℂ) : holds (U * M * Uᴴ) x = holds M (Uᴴ *ᵥ x) := by
  unfold holds
  congr 1
  rw [star_mulVec, conjTranspose_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

/-- **No mix gets brighter than the brightest one was.** -/
theorem never_brighter [DecidableEq ι] {M U : Matrix ι ι ℂ} (lost : U * Uᴴ = 1) {B : ℝ} (most : ∀ x, holds M x ≤ B * size x) (x : ι → ℂ) : holds (U * M * Uᴴ) x ≤ B * size x := by
  rw [moves]
  refine (most _).trans_eq ?_
  congr 1
  unfold size
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, lost, one_mulVec]

/-- **Nor does any mix of a part of the waves**, such as the light alone. -/
theorem part_too {M : Matrix ι ι ℂ} {B : ℝ} [DecidableEq ι] (light : κ → ι) (inj : Function.Injective light) (most : ∀ x, holds M x ≤ B * size x) (x : κ → ℂ) : holds (M.submatrix light light) x ≤ B * size x := by
  let y : ι → ℂ := Function.extend light x 0
  have hy : ∀ k, y (light k) = x k := fun k => inj.extend_apply x 0 k
  have out : ∀ i, i ∉ Set.range light → y i = 0 := fun i hi => by
    simp only [y]; rw [Function.extend_apply' _ _ _ (by simpa using hi)]; rfl
  have red : ∀ F : ι → ℂ, (∀ i, i ∉ Set.range light → F i = 0) → ∑ i, F i = ∑ k, F (light k) := fun F hF =>
    (Fintype.sum_of_injective light inj (fun k => F (light k)) F hF fun k => rfl).symm
  have a : holds M y = holds (M.submatrix light light) x := by
    unfold holds; congr 1
    simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply]
    rw [red _ fun i hi => by simp [out i hi]]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hy, red _ fun i hi => by simp [out i hi]]
    simp only [hy]
  have b : size y = size x := by
    unfold size; congr 1
    simp only [dotProduct, Pi.star_apply]
    rw [red _ fun i hi => by simp [out i hi]]
    simp only [hy]
  rw [← a, ← b]; exact most y

/-- **It can be run back**, so the most that a mix holds is the same before and after. -/
theorem same_most [DecidableEq ι] {M U : Matrix ι ι ℂ} (lost : U * Uᴴ = 1) (B : ℝ) : (∀ x, holds (U * M * Uᴴ) x ≤ B * size x) ↔ ∀ x, holds M x ≤ B * size x := by
  refine ⟨fun h => ?_, fun h => never_brighter lost h⟩
  have back : Uᴴ * U = 1 := mul_eq_one_comm.1 lost
  have e : Uᴴ * (U * M * Uᴴ) * Uᴴᴴ = M := by
    rw [conjTranspose_conjTranspose]
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [back, Matrix.one_mul, Matrix.mul_one]
  intro x
  have := never_brighter (U := Uᴴ) (by rw [conjTranspose_conjTranspose]; exact back) h x
  rwa [e] at this

end E8Transitions.Brightest
