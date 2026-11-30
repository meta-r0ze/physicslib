import PMAction.AlignedWalk
import PMAction.WallChiralCurrent

/-!
# Clifford implementers of spatial reflections

The matrices are the existing Hamiltonian matrices. A spatial normal n
uses the graded Pin action. In ordinary conjugation this is implemented
by beta*gamma*alpha(n), or minus gamma-five times the spatial Dirac slash.
The internal carrier permutation is a separate action. This construction
does not identify a new physical state space or select an update rule.

Products implement products of reflections. Implementers of the same
four Clifford generators differ by a scalar phase. Orthogonal spatial
reflections commute as vector maps but their displayed lifts anticommute.
Thus a projective phase cannot be removed by choosing the signs of lifts.
The rotation sign is not a return-time theorem for a dynamical tick.
-/
noncomputable section
namespace PMAction.PinAction
open Matrix ConcreteFermion

def spatial (v : Fin 3 → ℝ) : Spin := ∑ j, (v j : ℂ) • alpha j

def reflection (v : Fin 3 → ℝ) : Spin := beta*gamma*spatial v

def reflected (v : Fin 3 → ℝ) (j : Fin 3) : Spin :=
  alpha j - (2*(v j : ℂ)) • spatial v

set_option maxHeartbeats 2000000 in
theorem spatial_square (v : Fin 3 → ℝ) :
    spatial v*spatial v=((∑ j, v j^2 : ℝ) : ℂ) • (1 : Spin) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spatial,alpha,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem spatial_hermitian (v : Fin 3 → ℝ) : (spatial v).IsHermitian := by
  change (spatial v)ᴴ=spatial v
  simp [spatial,conjTranspose_sum,conjTranspose_smul,(alpha_hermitian _).eq,
    RCLike.star_def]

set_option maxHeartbeats 2000000 in
theorem reflection_hermitian (v : Fin 3 → ℝ) : (reflection v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_three,
      Fin.sum_univ_four,conjTranspose_apply,map_add,map_mul] <;> ring_nf <;>
    simp [Complex.I_sq,map_ofNat]

set_option maxHeartbeats 2000000 in
theorem reflection_square (v : Fin 3 → ℝ) :
    reflection v*reflection v=((∑ j, v j^2 : ℝ) : ℂ) • (1 : Spin) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem reflection_unitary (v : Fin 3 → ℝ) (hv : ∑ j, v j^2=1) :
    reflection v ∈ unitary Spin := by
  have hs : reflection v*reflection v=1 := by rw [reflection_square,hv]; simp
  constructor
  · change (reflection v)ᴴ*reflection v=1
    rw [(reflection_hermitian v).eq]; exact hs
  · change reflection v*(reflection v)ᴴ=1
    rw [(reflection_hermitian v).eq]; exact hs

set_option maxHeartbeats 2000000 in
theorem fixes_beta (v : Fin 3 → ℝ) : reflection v*beta=beta*reflection v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_three,
      Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 2000000 in
theorem reflection_commutator (v : Fin 3 → ℝ) (k : Fin 3) :
    reflection v*alpha k-alpha k*reflection v=(2*(v k : ℂ)) • (beta*gamma) := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,
      Fin.sum_univ_three,Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

set_option maxHeartbeats 2000000 in
theorem spatial_reflection (v : Fin 3 → ℝ) :
    spatial v*reflection v= -(((∑ j, v j^2 : ℝ) : ℂ) • (beta*gamma)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,
      Fin.sum_univ_three,Fin.sum_univ_four] <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem reflects_alpha (v : Fin 3 → ℝ) (hv : ∑ j, v j^2=1) (k : Fin 3) :
    reflection v*alpha k=reflected v k*reflection v := by
  have hs : spatial v*reflection v= -(beta*gamma) := by rw [spatial_reflection,hv]; simp
  rw [reflected,sub_mul,smul_mul_assoc,hs,smul_neg,sub_neg_eq_add]
  have he := sub_eq_iff_eq_add.mp (reflection_commutator v k)
  simpa only [add_comm] using he

set_option maxHeartbeats 2000000 in
/-- The existing four Clifford generators have only scalar commutants. -/
theorem clifford_commutant (A : Spin) (hb : A*beta=beta*A)
    (ha : ∀ j, A*alpha j=alpha j*A) : ∃ z : ℂ, A=z • 1 := by
  have b_0_0 := congrArg (fun M : Spin => M 0 0) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_0_0
  have b_0_1 := congrArg (fun M : Spin => M 0 1) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_0_1
  have b_0_2 := congrArg (fun M : Spin => M 0 2) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_0_2
  have b_0_3 := congrArg (fun M : Spin => M 0 3) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_0_3
  have b_1_0 := congrArg (fun M : Spin => M 1 0) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_1_0
  have b_1_1 := congrArg (fun M : Spin => M 1 1) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_1_1
  have b_1_2 := congrArg (fun M : Spin => M 1 2) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_1_2
  have b_1_3 := congrArg (fun M : Spin => M 1 3) hb
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at b_1_3
  have a0_0_0 := congrArg (fun M : Spin => M 0 0) (ha 0)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a0_0_0
  have a0_0_1 := congrArg (fun M : Spin => M 0 1) (ha 0)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a0_0_1
  have a0_0_2 := congrArg (fun M : Spin => M 0 2) (ha 0)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a0_0_2
  have a0_0_3 := congrArg (fun M : Spin => M 0 3) (ha 0)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a0_0_3
  have a1_0_0 := congrArg (fun M : Spin => M 0 0) (ha 1)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a1_0_0
  have a1_0_2 := congrArg (fun M : Spin => M 0 2) (ha 1)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a1_0_2
  have a2_0_2 := congrArg (fun M : Spin => M 0 2) (ha 2)
  norm_num [beta,alpha,Matrix.mul_apply,Fin.sum_univ_four] at a2_0_2
  refine ⟨A 0 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) ((1/2))*a0_0_0 + (((-1/2)*Complex.I))*a1_0_0
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) ((-1/2))*a2_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) ((-1/2))*a0_0_2 + (((-1/2)*Complex.I))*a1_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) ((-1/2))*a0_0_0 + (((-1/2)*Complex.I))*a1_0_0
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*a0_0_1
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) ((-1/2))*a0_0_2 + (((1/2)*Complex.I))*a1_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*a0_0_3 + ((1/2))*a2_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_0_0 + ((-1/2))*a2_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_0_1 + ((-1/2))*a0_0_2 + (((-1/2)*Complex.I))*a1_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_0_3 + ((1/2))*a0_0_0 + (((-1/2)*Complex.I))*a1_0_0
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_1_0 + ((-1/2))*a0_0_2 + (((1/2)*Complex.I))*a1_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_1_1 + (-1)*a0_0_3 + ((1/2))*a2_0_2
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_1_2 + ((-1/2))*a0_0_0 + (((-1/2)*Complex.I))*a1_0_0
  · simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    norm_num <;>
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (-1)*b_1_3 + (-1)*a0_0_1

def reversal : Spin := Complex.I • (beta*gamma)

set_option maxHeartbeats 1000000 in
theorem reversal_relations :
    reversal.IsHermitian ∧ reversal*reversal=1 ∧
    reversal*beta= -(beta*reversal) ∧
    ∀ j, reversal*alpha j= -(alpha j*reversal) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [reversal,beta,gamma,Matrix.mul_apply,Fin.sum_univ_four,conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [reversal,beta,gamma,Matrix.mul_apply,Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [reversal,beta,gamma,Matrix.mul_apply,Fin.sum_univ_four]
  · intro k
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [reversal,beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_four]

theorem reversal_unitary : reversal ∈ unitary Spin := by
  constructor
  · change reversalᴴ*reversal=1
    rw [reversal_relations.1.eq]; exact reversal_relations.2.1
  · change reversal*reversalᴴ=1
    rw [reversal_relations.1.eq]; exact reversal_relations.2.1

set_option maxHeartbeats 1000000 in
/-- Changing both lift signs cannot remove the minus sign of orthogonal reflections. -/
theorem orthogonal_lifts :
    let A := reflection ![1,0,0]
    let B := reflection ![0,1,0]
    A*B= -(B*A) ∧ (A*B)*(A*B)= -1 ∧
      ((A*B)*(A*B))*((A*B)*(A*B))=1 := by
  dsimp only
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,
        Fin.sum_univ_three,Fin.sum_univ_four]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [reflection,spatial,beta,gamma,alpha,Matrix.mul_apply,
      Fin.sum_univ_three,Fin.sum_univ_four]


end PMAction.PinAction
