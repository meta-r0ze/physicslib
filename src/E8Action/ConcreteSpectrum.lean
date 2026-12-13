import E8Action.ConcreteFermion
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Characteristic polynomial of the squared two-wall line Hamiltonian
`lineHamiltonian v δ` (any kinetic vector `v`; on the aligned-root line `v` is the root kinetic vector,
ParticleSubstrate `RootFermion.root_is_line`). Four coordinate-pair blocks establish occurrence, not only
allowed roots. -/
noncomputable section
namespace E8Action.ConcreteSpectrum
open Matrix Polynomial
open ConcreteFermion

/-- `|v|²`. -/
def lineNorm (v : Fin 3 → ℝ) : ℝ := ∑ j, v j ^ 2

lemma lineNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ lineNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The kinetic vector squares to `|v|²`, anticommutes with `β` and commutes with `Γ`. -/
theorem line_relations (v : Fin 3 → ℝ) :
    kineticVector v * kineticVector v = lineNorm v • 1 ∧
      kineticVector v * beta = -(beta * kineticVector v) ∧
      kineticVector v * gamma = gamma * kineticVector v := by
  have hab : ∀ j, alpha j * beta = -(beta * alpha j) :=
    fun j => eq_neg_of_add_eq_zero_left (clifford.2.2.2 j)
  refine ⟨?_, ?_, ?_⟩
  · have h := (Dirac.dispersion_iff_clifford alpha beta).mpr clifford v 0
    simpa [kineticVector, Dirac.H, lineNorm, Fin.sum_univ_three, Complex.coe_smul] using h
  · simp only [kineticVector, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      hab, smul_neg, Finset.sum_neg_distrib]
  · simp only [kineticVector, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      alpha_gamma]

def pairIndex : Sites ≃ Fin 2 × Fin 4 where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun p := if p.1=0 then .inl p.2 else .inr p.2
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨i,j⟩; fin_cases i <;> rfl

def block (s δ : ℝ) (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i.val<2 then
    !![(s+δ^2 : ℝ), -δ; -δ, (s+δ^2+1 : ℝ)]
  else !![(s+δ^2+1 : ℝ), -δ; -δ, (s+δ^2 : ℝ)]

/-- Reorder left/right sector coordinates into four two-coordinate pairs. -/
theorem square_blocks (v : Fin 3 → ℝ) (δ : ℝ) :
    reindex pairIndex pairIndex (lineHamiltonian v δ*lineHamiltonian v δ) =
      blockDiagonal (block (lineNorm v) δ) := by
  have hk := line_relations v
  rw [lineHamiltonian, DomainWallSpectrum.hamiltonian_square _ _ _ _ _ beta_square gamma_square
    beta_gamma hk.1 hk.2.1 hk.2.2]
  ext x y
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [reindex, pairIndex, blockDiagonal, block, fromBlocks,
      DomainWallSpectrum.plus, DomainWallSpectrum.minus, gamma]

lemma blockDiagonal_charpoly (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagonal B).charpoly=∏ i, (B i).charpoly := by
  have hc : (blockDiagonal B).charmatrix=blockDiagonal (fun i => (B i).charmatrix) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hab : a=b
    · subst b
      by_cases hij : i=j
      · subst j; simp [blockDiagonal_apply]
      · simp [blockDiagonal_apply, hij]
    · have hp : (i,a) ≠ (j,b) := fun h => hab (congrArg Prod.snd h)
      simp [blockDiagonal_apply, hab, hp]
  unfold Matrix.charpoly
  rw [hc, det_blockDiagonal]

/-- Both blocks have the same characteristic polynomial. -/
theorem block_polynomial (s δ : ℝ) (i : Fin 4) :
    (block s δ i).charpoly =
      (X-C ((s+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ))*
      (X-C ((s+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ)) := by
  have hd : δ^2=(DetuningGap.lightGap δ)^2+DetuningGap.lightGap δ := by
    nlinarith [DetuningGap.gap_relation δ]
  rw [charpoly_fin_two]
  have ht : (block s δ i).trace = ((s+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ)+
      ((s+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ) := by
    have hreal₁ : s+δ^2+(s+δ^2+1) =
        (s+(DetuningGap.lightGap δ)^2)+(s+(DetuningGap.lightGap δ+1)^2) := by
      nlinarith [DetuningGap.gap_relation δ]
    have hreal₂ : s+δ^2+1+(s+δ^2) =
        (s+(DetuningGap.lightGap δ)^2)+(s+(DetuningGap.lightGap δ+1)^2) := by
      nlinarith [DetuningGap.gap_relation δ]
    unfold block
    split_ifs <;> simp [trace, Fin.sum_univ_two]
    · exact_mod_cast hreal₁
    · exact_mod_cast hreal₂
  have hdet : (block s δ i).det =
      ((s+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ)*
      ((s+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ) := by
    have hreal : (s+δ^2)*(s+δ^2+1)-δ*δ =
        (s+(DetuningGap.lightGap δ)^2)*(s+(DetuningGap.lightGap δ+1)^2) := by
      calc
        _ = (s+δ^2)*(s+δ^2+1)-δ^2 := by ring
        _ = _ := by rw [hd]; ring
    unfold block
    split_ifs <;> simp [det_fin_two]
    · exact_mod_cast hreal
    · exact_mod_cast (by nlinarith [hreal] :
        (s+δ^2+1)*(s+δ^2)-δ*δ =
        (s+(DetuningGap.lightGap δ)^2)*(s+(DetuningGap.lightGap δ+1)^2))
  rw [ht,hdet,map_add,map_mul]
  ring

/-- Both squared-energy branches occur, each with algebraic multiplicity four. -/
theorem square_charpoly (v : Fin 3 → ℝ) (δ : ℝ) :
    (lineHamiltonian v δ*lineHamiltonian v δ).charpoly =
      (X-C ((lineNorm v+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ))^4 *
      (X-C ((lineNorm v+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ))^4 := by
  rw [← charpoly_reindex pairIndex, square_blocks, blockDiagonal_charpoly]
  simp_rw [block_polynomial]
  simp [mul_pow]

theorem branches_distinct (s δ : ℝ) :
    (s+(DetuningGap.lightGap δ)^2 : ℝ) < s+(DetuningGap.lightGap δ+1)^2 := by
  have hm := (DetuningGap.gap_le δ).1
  nlinarith

/-- Root multiplicity here is the algebraic multiplicity of H², not signed H. -/
theorem square_branch_multiplicities (v : Fin 3 → ℝ) (δ : ℝ) :
    (lineHamiltonian v δ*lineHamiltonian v δ).charpoly.rootMultiplicity
      ((lineNorm v+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ) = 4 ∧
    (lineHamiltonian v δ*lineHamiltonian v δ).charpoly.rootMultiplicity
      ((lineNorm v+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ) = 4 := by
  let a : ℂ := ((lineNorm v+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ)
  let b : ℂ := ((lineNorm v+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ)
  have hab : a ≠ b := by
    intro h
    have hr := Complex.ofReal_injective h
    exact (ne_of_lt (branches_distinct (lineNorm v) δ)) hr
  change (lineHamiltonian v δ*lineHamiltonian v δ).charpoly.rootMultiplicity a = 4 ∧
    (lineHamiltonian v δ*lineHamiltonian v δ).charpoly.rootMultiplicity b = 4
  rw [square_charpoly]
  change (((X-C a)^4)*((X-C b)^4)).rootMultiplicity a = 4 ∧
    (((X-C a)^4)*((X-C b)^4)).rootMultiplicity b = 4
  constructor
  · rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero 4 (X_sub_C_ne_zero b))]
    have hz : ((X-C b)^4).rootMultiplicity a = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot, sub_eq_zero, hab])
    rw [hz]
  · rw [rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero 4 (X_sub_C_ne_zero a))]
    have hz : ((X-C a)^4).rootMultiplicity b = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot, sub_eq_zero, Ne.symm hab])
    rw [hz]

end E8Action.ConcreteSpectrum
