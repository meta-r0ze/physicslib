import PMAction.ExponentialLocality
import PMAction.SplitUpdate

/-! Generic second-neighbour block identity on a five-site cycle. The former internal-axis completion/locality example is retired; the general exponential-locality theorem remains in ExponentialLocality. -/
noncomputable section
namespace PMAction.NativeLocalityBoundary
open Matrix
open scoped Kronecker
lemma second_block {L : Type*} [Fintype L] [DecidableEq L] (B : Matrix L L ℂ) (i j : L) :
    let S := (finRotate 5).permMatrix ℂ
    ((S ⊗ₖ B + Sᴴ ⊗ₖ Bᴴ) * (S ⊗ₖ B + Sᴴ ⊗ₖ Bᴴ)) (0,i) (2,j) = (B*B) i j := by
  dsimp only
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.add_apply, kroneckerMap_apply]
  have h0 : (((finRotate 5).permMatrix ℂ * (finRotate 5).permMatrix ℂ) (0 : Fin 5) 2) = 1 := by
    norm_num [mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Pi.single_apply,
      Fin.sum_univ_succ, finRotate_apply]
  have h1 : (((finRotate 5).permMatrix ℂ * ((finRotate 5).permMatrix ℂ)ᴴ) (0 : Fin 5) 2) = 0 := by
    simp [conjTranspose_permMatrix, ← permMatrix_mul]
  have h2 : ((((finRotate 5).permMatrix ℂ)ᴴ * (finRotate 5).permMatrix ℂ) (0 : Fin 5) 2) = 0 := by
    simp [conjTranspose_permMatrix, ← permMatrix_mul]
  have h3 : ((((finRotate 5).permMatrix ℂ)ᴴ * ((finRotate 5).permMatrix ℂ)ᴴ) (0 : Fin 5) 2) = 0 := by
    norm_num [conjTranspose_apply, mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Pi.single_apply, Fin.sum_univ_succ, finRotate_apply]
    decide +kernel
  rw [h0,h1,h2,h3]
  simp

lemma two_not_near : ¬ SplitUpdate.Near (finRotate 5) (0 : Fin 5) 2 := by
  change ¬ ((2 : Fin 5)=0 ∨ 2=finRotate 5 0 ∨ 2=(finRotate 5).symm 0)
  norm_num [finRotate_apply, finRotate_symm_apply]
  decide +kernel

end PMAction.NativeLocalityBoundary
