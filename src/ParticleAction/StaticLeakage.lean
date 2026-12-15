import ParticleAction.GappedGluedCrossing
import E8Action.DetunedWire

/-! Exact occupied Schur columns with the reference detuning set to zero.
The flip placement, rates and right diagonal dressing are inputs. -/
noncomputable section
namespace ParticleAction.StaticLeakage
open E8Action Matrix DetunedWire CyclicSeesaw ReferenceWallRotation
open GappedGluedCrossing

variable (δ : ℂ) (d k q : Fin 3 → ℂ)

/-- The occupied block on a single signed label under the two specified flips. -/
theorem occupied_wire (y r : Fin 3 → ℂ) (hy : ∀ i, y i ≠ 0)
    (A B : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 8) (ha : a ≠ 0)
    (hb : B a = cyc r) (hs : (A a)ᴴ = X δ k * diagonal q) (i h : Fin 3) :
    (blockDiagonal B * (gapLink y)⁻¹ * (blockDiagonal (staticFlip A))ᴴ) (i,a) (h,a) =
    (detunedWireOperator δ ![r 2 * (y 2)⁻¹, r 0 * (y 0)⁻¹, r 1 * (y 1)⁻¹] k *
      diagonal q) i h := by
  rw [occupied_light_mass y hy]
  simp only [blockDiagonal, Matrix.of_apply, ↓reduceIte, ha]
  rw [hb, hs, CompositeSchur.cyc_mul_cycInv, detunedWireOperator, Matrix.mul_assoc]
  rfl

/-- Includes every zero, with no division by a path amplitude. -/
theorem column (i h : Fin 3) :
    (detunedWireOperator δ d k * diagonal q) i h =
      if i = h then d h * δ * q h
      else if i = h + 1 then d (h+1) * k h * q h else 0 := by
  rw [mul_diagonal, detunedWireOperator, diagonal_mul]
  fin_cases i <;> fin_cases h <;>
    simp [X, shift, cyc, one_apply, show (2 : Fin 3) + 1 = 0 by decide,
      show (1 : Fin 3) + 1 = 2 by decide]

/-- Each active pair shares only the static column h. -/
theorem gram_edge (h : Fin 3) :
    let M := detunedWireOperator δ d k * diagonal q
    (M * Mᴴ) (h+1) h = d (h+1) * k h * q h * star (d h * δ * q h) := by
  intro M
  rw [Matrix.mul_apply]
  simp only [M, conjTranspose_apply, column]
  fin_cases h <;> norm_num [Fin.sum_univ_three, Fin.reduceFinMk]

/-- At stationary resonance the two products cancel in the determinant.
This identity survives arbitrary row and column weights. -/
theorem cycle_balance (res : δ^3 = -(k 0 * k 1 * k 2)) :
    let M := detunedWireOperator δ d k * diagonal q
    M 1 0 * M 2 1 * M 0 2 = -(M 0 0 * M 1 1 * M 2 2) := by
  intro M
  have hz : M.det = 0 := by
    rw [show M = _ from rfl, Matrix.det_mul, det_detunedWireOperator, res]
    ring
  rw [Matrix.det_fin_three] at hz
  have zero : M 0 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 := by
    simp only [M, column]
    norm_num
  rw [zero.1, zero.2.1, zero.2.2] at hz
  linear_combination hz

/-- Uniformly small column leakage is impossible on this branch. -/
theorem not_all_small (res : δ^3 = -(k 0 * k 1 * k 2)) :
    let M := detunedWireOperator δ d k * diagonal q
    ¬ (‖M 1 0‖ < ‖M 0 0‖ ∧ ‖M 2 1‖ < ‖M 1 1‖ ∧ ‖M 0 2‖ < ‖M 2 2‖) := by
  intro M h
  obtain ⟨a,b,c⟩ := h
  have eq := congrArg norm (cycle_balance δ d k q res)
  simp only [norm_neg, norm_mul] at eq
  apply ne_of_lt _ eq
  change ‖M 1 0‖ * ‖M 2 1‖ * ‖M 0 2‖ < ‖M 0 0‖ * ‖M 1 1‖ * ‖M 2 2‖
  have hb := lt_of_le_of_lt (norm_nonneg _) b
  have hc := lt_of_le_of_lt (norm_nonneg _) c
  gcongr

end ParticleAction.StaticLeakage
