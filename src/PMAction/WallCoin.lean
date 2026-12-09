import PMAction.LocalUnitary
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The on-site wall algebra

The two-wall site space `Sites` carries the wall matrix `wall = hamiltonian 0 0`, the
doubled mass matrix `beta8` and the per-axis hop symbol `directionSymbol j q = cos q β − sin q αⱼ`
on each wall. These are the on-site pieces every walk on `Sites` uses; no ordering of factors and no
tick is chosen here.

* `beta8_square`, `direction_square`: `beta8` and every hop symbol square to one; `direction_zero`:
  at zero phase the hop symbol is `beta8`.
* `rotation τ = cos τ + i sin τ beta8` is unitary.
* `wallCoin τ = exp(−iτ wall)` is unitary (`exp_unitary` for any Hermitian matrix) and fixes every
  wall zero mode exactly (`wallCoin_fixes_kernel`).
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PMAction.WallCoin
open Matrix ConcreteFermion NormedSpace

def beta8 : Matrix Sites Sites ℂ := fromBlocks beta 0 0 beta
def wall : Matrix Sites Sites ℂ := hamiltonian 0 0
def vacuumProjector : Matrix Sites Sites ℂ :=
  fromBlocks (DomainWallSpectrum.plus gamma) 0 0 (DomainWallSpectrum.minus gamma)

lemma beta8_hermitian : beta8.IsHermitian := by
  simp [IsHermitian, beta8, fromBlocks_conjTranspose, beta_hermitian.eq]
lemma beta8_square : beta8*beta8=1 := by
  simp [beta8, fromBlocks_multiply, beta_square, fromBlocks_one]

def rotation (τ : ℝ) := LocalUnitary.rotation beta8 τ
lemma rotation_unitary (τ : ℝ) : rotation τ ∈ unitary (Matrix Sites Sites ℂ) :=
  LocalUnitary.rotation_unitary _ _ beta8_hermitian beta8_square

def wallCoin (τ : ℝ) : Matrix Sites Sites ℂ := exp ((-Complex.I*(τ : ℂ)) • wall)

/-- The proof applies to any Hermitian finite internal matrix. -/
lemma exp_unitary (A : Matrix Sites Sites ℂ) (ha : A.IsHermitian) (τ : ℝ) :
    exp ((-Complex.I*(τ : ℂ)) • A) ∈ unitary (Matrix Sites Sites ℂ) := by
  have hs : ((-Complex.I*(τ : ℂ)) • A)ᴴ = -((-Complex.I*(τ : ℂ)) • A) := by
    simp only [conjTranspose_neg, conjTranspose_smul, ha.eq, RCLike.star_def, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_smul, neg_mul]
  have he : (exp ((-Complex.I*(τ : ℂ)) • A))ᴴ =
      exp (-((-Complex.I*(τ : ℂ)) • A)) := by rw [← Matrix.exp_conjTranspose, hs]
  constructor
  · change (exp _)ᴴ*exp _=1
    rw [he, ← Matrix.exp_add_of_commute _ _
      (Commute.refl ((-Complex.I*(τ : ℂ)) • A)).neg_left]
    simp
  · change exp _*(exp _)ᴴ=1
    rw [he, ← Matrix.exp_add_of_commute _ _
      (Commute.refl ((-Complex.I*(τ : ℂ)) • A)).neg_right]
    simp

lemma wallCoin_unitary (τ : ℝ) : wallCoin τ ∈ unitary (Matrix Sites Sites ℂ) :=
  exp_unitary wall (hamiltonian_hermitian 0 0) τ

/-- The hop symbol along axis `j` at phase `q`, on both walls. -/
def directionSymbol (j : Fin 3) (q : ℝ) : Matrix Sites Sites ℂ :=
  fromBlocks ((Real.cos q : ℝ) • beta - (Real.sin q : ℝ) • alpha j) 0 0
    ((Real.cos q : ℝ) • beta - (Real.sin q : ℝ) • alpha j)

lemma direction_zero (j : Fin 3) : directionSymbol j 0=beta8 := by
  simp [directionSymbol, beta8]

theorem direction_hermitian (j : Fin 3) (q : ℝ) : (directionSymbol j q).IsHermitian := by
  have hb := (beta_hermitian.smul (IsSelfAdjoint.all (Real.cos q))).sub
    ((alpha_hermitian j).smul (IsSelfAdjoint.all (Real.sin q)))
  change (fromBlocks _ 0 0 _)ᴴ = fromBlocks _ 0 0 _
  simp only [fromBlocks_conjTranspose, hb.eq, conjTranspose_zero]

theorem direction_square (j : Fin 3) (q : ℝ) :
    directionSymbol j q * directionSymbol j q = 1 := by
  let B : Spin := (Real.cos q) • beta - (Real.sin q) • alpha j
  have ha : beta * alpha j + alpha j * beta = 0 := by
    simpa only [add_comm] using clifford.2.2.2 j
  have hb : B*B = 1 := by
    calc
      B*B = (Real.cos q * Real.cos q) • (beta*beta) +
          (Real.sin q * Real.sin q) • (alpha j*alpha j) -
          (Real.cos q * Real.sin q) • (beta*alpha j+alpha j*beta) := by
        simp only [B, sub_mul, mul_sub, smul_mul_smul_comm, smul_add,
          mul_comm (Real.sin q) (Real.cos q)]
        module
      _ = 1 := by
        rw [beta_square, clifford.1 j, ha]
        simp only [smul_zero, sub_zero, ← add_smul]
        have ht : Real.cos q * Real.cos q + Real.sin q * Real.sin q = 1 := by
          nlinarith [Real.sin_sq_add_cos_sq q]
        rw [ht, one_smul]
  change fromBlocks B 0 0 B * fromBlocks B 0 0 B = 1
  simp only [fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, hb, fromBlocks_one]

set_option maxHeartbeats 1000000 in
lemma wall_projector : wall*vacuumProjector=0 := by
  ext x y
  cases x with
  | inl i => cases y with
    | inl j => simp [wall, hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
        vacuumProjector, fromBlocks_multiply]
    | inr j => fin_cases i <;> fin_cases j <;>
        norm_num [wall, hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
          vacuumProjector, DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
          DomainWallSpectrum.minus, beta, gamma, mul_apply, vecMul, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three]
  | inr i => cases y with
    | inl j => fin_cases i <;> fin_cases j <;>
        norm_num [wall, hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
          vacuumProjector, DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
          DomainWallSpectrum.minus, beta, gamma, mul_apply, vecMul, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three]
    | inr j => simp [wall, hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
        vacuumProjector, fromBlocks_multiply]

lemma projector_fixes_kernel (v : Sites → ℂ) (hv : wall*ᵥv=0) : vacuumProjector*ᵥv=v := by
  have h := (kernel_coordinates v).mp hv
  ext x; cases x with
  | inl i => fin_cases i <;> norm_num [vacuumProjector, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, gamma, mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_four, h.1, h.2.1]
  | inr i => fin_cases i <;> norm_num [vacuumProjector, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, gamma, mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_four, h.2.2.1, h.2.2.2]

lemma wallCoin_projector (τ : ℝ) : wallCoin τ*vacuumProjector=vacuumProjector := by
  have ha : ((-Complex.I*(τ : ℂ)) • wall)*vacuumProjector=0 := by
    rw [smul_mul_assoc, wall_projector, smul_zero]
  have hs : SemiconjBy vacuumProjector (0 : Matrix Sites Sites ℂ)
      ((-Complex.I*(τ : ℂ)) • wall) := by
    change vacuumProjector*0 = ((-Complex.I*(τ : ℂ)) • wall)*vacuumProjector
    rw [mul_zero, ha]
  have he : vacuumProjector*exp (0 : Matrix Sites Sites ℂ) =
      exp ((-Complex.I*(τ : ℂ)) • wall)*vacuumProjector := by
    open scoped Matrix.Norms.Operator in
      exact hs.exp_right
  simpa only [SemiconjBy, exp_zero, mul_one, wallCoin] using he.symm

/-- Every wall zero mode is fixed exactly by the wall coin, for every tick. -/
theorem wallCoin_fixes_kernel (τ : ℝ) (v : Sites → ℂ) (hv : wall*ᵥv=0) : wallCoin τ*ᵥv=v := by
  rw [← projector_fixes_kernel v hv, mulVec_mulVec, wallCoin_projector]

end PMAction.WallCoin
