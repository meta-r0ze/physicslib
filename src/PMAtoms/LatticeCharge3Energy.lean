import PMAtoms.LatticeCharge3
import Mathlib.Tactic

/-!
# Charge-energy consequences on the `3×3×3` cube

Lightweight consequences of the exact `3×3×3` Green function, kept in a separate
module so the large finite-check table does not rebuild during iteration.
-/

namespace PMAtoms
open E8Action.LatticeGreen

/-- A single unit charge has energy `G(i,i)`. -/
theorem latticeChargeEnergy3_single (i : Fin 27) :
    latticeChargeEnergy3 (fun k => if k = i then 1 else 0) = greenCube3 i i := by
  unfold latticeChargeEnergy3
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      simp at hi
  · intro j _ hj
    simp [hj]
  · intro hi
    simp at hi

theorem greenCube3_nonneg : ∀ i j : Fin 27, 0 ≤ greenCube3 i j := by
  decide +kernel

theorem latticeChargeEnergy3_nonneg (q : Fin 27 → Rat) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ latticeChargeEnergy3 q := by
  unfold latticeChargeEnergy3
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (hq i) (hq j)) (greenCube3_nonneg i j)


set_option maxHeartbeats 4000000 in
theorem latticeChargeEnergy3_one :
    latticeChargeEnergy3 (fun _ => 1) = 743 / 51 := by
  unfold latticeChargeEnergy3
  simp only [one_mul]
  simp [Fin.sum_univ_succ]
  norm_num [greenCube3, green3Rows]


/-- Uniform fractional charge on the `3×3×3` cube. -/
def uniformCharge3 (q : Rat) : Fin 27 → Rat := fun _ => q

theorem latticeChargeEnergy3_uniform (q : Rat) :
    latticeChargeEnergy3 (uniformCharge3 q) = q * q * (743 / 51) := by
  unfold latticeChargeEnergy3 uniformCharge3
  calc
    (∑ i, ∑ j, q * q * greenCube3 i j)
        = ∑ i, q * q * (∑ j, greenCube3 i j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = q * q * (∑ i, ∑ j, greenCube3 i j) := by
          rw [Finset.mul_sum]
    _ = q * q * (743 / 51) := by
          have h := latticeChargeEnergy3_one
          unfold latticeChargeEnergy3 at h
          simp only [one_mul] at h
          rw [h]

end PMAtoms
