import E8Action.ConcreteSpectrum

/-! Signed characteristic polynomial of the two-wall line Hamiltonian `lineHamiltonian v δ`. -/
noncomputable section
namespace E8Action.SignedSpectrum
open Matrix Polynomial ConcreteFermion

/-- Real symplectic spin matrix; transpose, rather than adjoint, is intentional. -/
def spinPair : Spin := !![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0]
def pair : Matrix Sites Sites ℂ := fromBlocks spinPair 0 0 spinPair

theorem pair_square : pair*pair = -1 := by
  have hs : spinPair*spinPair = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [spinPair, mul_apply, Fin.sum_univ_four]
  simp only [pair, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, hs]
  rw [← neg_zero, ← fromBlocks_neg, fromBlocks_one]

set_option maxHeartbeats 2000000 in
/-- Transpose pairing implies equal algebraic multiplicities at E and -E. -/
theorem pairing (v : Fin 3 → ℝ) (δ : ℝ) :
    pair*(lineHamiltonian v δ)ᵀ = -(lineHamiltonian v δ)*pair := by
  ext x y
  cases x with
  | inl i => cases y with
    | inl j => fin_cases i <;> fin_cases j <;>
        simp [pair, spinPair, lineHamiltonian, DomainWallSpectrum.H, kineticVector,
          DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
          DomainWallSpectrum.minus, alpha, beta, gamma, mul_apply, vecMul, dotProduct, transpose_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three]
    | inr j => fin_cases i <;> fin_cases j <;>
        norm_num [pair, spinPair, lineHamiltonian, DomainWallSpectrum.H, kineticVector,
          DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
          DomainWallSpectrum.minus, alpha, beta, gamma, mul_apply, vecMul, dotProduct, transpose_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three]
  | inr i => cases y with
    | inl j => fin_cases i <;> fin_cases j <;>
        norm_num [pair, spinPair, lineHamiltonian, DomainWallSpectrum.H, kineticVector,
          DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
          DomainWallSpectrum.minus, alpha, beta, gamma, mul_apply, vecMul, dotProduct, transpose_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three]
    | inr j => fin_cases i <;> fin_cases j <;>
        simp [pair, spinPair, lineHamiltonian, DomainWallSpectrum.H, kineticVector,
          DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
          DomainWallSpectrum.minus, alpha, beta, gamma, mul_apply, vecMul, dotProduct, transpose_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three]

theorem neg_charpoly (v : Fin 3 → ℝ) (δ : ℝ) :
    (-lineHamiltonian v δ).charpoly = (lineHamiltonian v δ).charpoly := by
  have h := charpoly_mul_comm (pair*(lineHamiltonian v δ)ᵀ) (-pair)
  have hleft : (pair*(lineHamiltonian v δ)ᵀ)*(-pair) = -lineHamiltonian v δ := by
    rw [pairing]
    simp only [mul_neg, neg_mul, neg_neg]
    rw [mul_assoc, pair_square, mul_neg_one]
  have hright : (-pair)*(pair*(lineHamiltonian v δ)ᵀ) = (lineHamiltonian v δ)ᵀ := by
    rw [← mul_assoc, neg_mul, pair_square, neg_neg, one_mul]
  rw [hleft, hright, charpoly_transpose] at h
  exact h

/-- Generic determinant identity linking a matrix and its square. -/
lemma square_charpoly_identity {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    A.charpoly * (-A).charpoly = (A*A).charpoly.comp (X^2) := by
  let f : ℂ[X] →+* ℂ[X] := compRingHom (X^2)
  have hc : f.mapMatrix (A*A).charmatrix = A.charmatrix * (-A).charmatrix := by
    have hf : f.mapMatrix (A*A).charmatrix =
        scalar n (X^2) - C.mapMatrix (A*A) := by
      apply Matrix.ext; intro i j
      by_cases h : i=j
      · subst j; simp [f, scalar_apply, -Matrix.map_mul]
      · simp [f, scalar_apply, h, -Matrix.map_mul]
    rw [hf]
    simp only [charmatrix, map_neg, sub_neg_eq_add]
    rw [mul_add, sub_mul, sub_mul]
    have hcomm := scalar_comm (n := n) X (Commute.all _) (C.mapMatrix A)
    rw [hcomm]
    simp only [← map_mul, pow_two]
    abel
  change _ = f (A*A).charmatrix.det
  rw [RingHom.map_det, hc, det_mul]
  rfl

/-- Exact signed characteristic polynomial, including the zero-energy case. -/
theorem signed_charpoly (v : Fin 3 → ℝ) (δ : ℝ) :
    (lineHamiltonian v δ).charpoly =
      (X^2-C ((ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ))^2 *
      (X^2-C ((ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ))^2 := by
  let a : ℂ := ((ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ)
  let b : ℂ := ((ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ)
  let q : ℂ[X] := (X^2-C a)^2*(X^2-C b)^2
  have hq : q.Monic := ((monic_X_pow_sub_C a (by decide : 2 ≠ 0)).pow 2).mul
    ((monic_X_pow_sub_C b (by decide : 2 ≠ 0)).pow 2)
  have hs : (lineHamiltonian v δ).charpoly^2 = q^2 := by
    rw [pow_two]
    nth_rw 2 [← neg_charpoly v δ]
    rw [square_charpoly_identity, ConcreteSpectrum.square_charpoly]
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    change (X^2-C a)^4*(X^2-C b)^4 = q^2
    dsimp [q]; ring
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h | h
  · exact h
  · have hc := congrArg Polynomial.leadingCoeff h
    rw [(lineHamiltonian v δ).charpoly_monic.leadingCoeff, leadingCoeff_neg, hq.leadingCoeff] at hc
    norm_num at hc

lemma quadratic_multiplicity (a b e : ℂ) (he : e^2=a) (hne : e ≠ 0) (hab : a ≠ b) :
    ((X^2-C a)^2*(X^2-C b)^2).rootMultiplicity e = 2 := by
  let p : ℂ[X] := (X-C (-e))^2*(X^2-C b)^2
  have hp : p.Monic := ((monic_X_sub_C (-e)).pow 2).mul
    ((monic_X_pow_sub_C b (by decide : 2 ≠ 0)).pow 2)
  have hf : (X^2-C a)^2*(X^2-C b)^2 = p*(X-C e)^2 := by
    rw [← he, map_pow]
    dsimp [p]; simp only [map_neg]; ring
  have heneg : e ≠ -e := by
    intro h
    apply hne
    linear_combination h/2
  rw [hf, rootMultiplicity_mul_X_sub_C_pow hp.ne_zero]
  have hz : p.rootMultiplicity e = 0 :=
    rootMultiplicity_eq_zero (by simp [p, IsRoot, sub_eq_zero, he, hab, hne])
  rw [hz]

def lightEnergy (v : Fin 3 → ℝ) (δ : ℝ) : ℝ :=
  Real.sqrt (ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ)^2)
def heavyEnergy (v : Fin 3 → ℝ) (δ : ℝ) : ℝ :=
  Real.sqrt (ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ+1)^2)

/-- Positive and negative energies on either nonzero branch each occur twice. -/
theorem signed_multiplicity (v : Fin 3 → ℝ) (δ e : ℝ) (he : e ≠ 0)
    (hbranch : e^2=ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ)^2 ∨
      e^2=ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ+1)^2) :
    (lineHamiltonian v δ).charpoly.rootMultiplicity (e : ℂ) = 2 := by
  rw [signed_charpoly]
  have hd := ne_of_lt (ConcreteSpectrum.branches_distinct (ConcreteSpectrum.lineNorm v) δ)
  have hdc : ((ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ)^2 : ℝ) : ℂ) ≠
      ((ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ+1)^2 : ℝ) : ℂ) :=
    fun h => hd (Complex.ofReal_injective h)
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he
  rcases hbranch with h | h
  · exact quadratic_multiplicity _ _ _ (by exact_mod_cast h) hec hdc
  · rw [mul_comm]
    exact quadratic_multiplicity _ _ _ (by exact_mod_cast h) hec (Ne.symm hdc)

/-- Heavy energy is always positive; the light branch may meet zero. -/
theorem energy_order (v : Fin 3 → ℝ) (δ : ℝ) :
    0 ≤ lightEnergy v δ ∧ lightEnergy v δ < heavyEnergy v δ := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  exact Real.sqrt_lt_sqrt (add_nonneg (E8Action.ConcreteSpectrum.lineNorm_nonneg v) (sq_nonneg _))
    (ConcreteSpectrum.branches_distinct _ _)

/-- At the origin there are four zero roots, two +1 roots and two -1 roots. -/
theorem origin_charpoly : (lineHamiltonian 0 0).charpoly = X^4*(X-1)^2*(X+1)^2 := by
  rw [signed_charpoly]
  simp [ConcreteSpectrum.lineNorm, DetuningGap.light_gap_zero]
  ring

lemma light_energy_square (v : Fin 3 → ℝ) (δ : ℝ) :
    (lightEnergy v δ)^2=ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ)^2 :=
  Real.sq_sqrt (add_nonneg (E8Action.ConcreteSpectrum.lineNorm_nonneg v) (sq_nonneg _))

lemma heavy_energy_square (v : Fin 3 → ℝ) (δ : ℝ) :
    (heavyEnergy v δ)^2=ConcreteSpectrum.lineNorm v+(DetuningGap.lightGap δ+1)^2 :=
  Real.sq_sqrt (add_nonneg (E8Action.ConcreteSpectrum.lineNorm_nonneg v) (sq_nonneg _))

theorem heavy_pair_multiplicity (v : Fin 3 → ℝ) (δ : ℝ) :
    (lineHamiltonian v δ).charpoly.rootMultiplicity (heavyEnergy v δ : ℂ)=2 ∧
    (lineHamiltonian v δ).charpoly.rootMultiplicity (-(heavyEnergy v δ : ℂ))=2 := by
  have hp : 0 < heavyEnergy v δ := lt_of_le_of_lt (energy_order v δ).1 (energy_order v δ).2
  constructor
  · exact signed_multiplicity v δ _ (ne_of_gt hp) (Or.inr (heavy_energy_square v δ))
  · have h := signed_multiplicity v δ (-heavyEnergy v δ) (neg_ne_zero.mpr (ne_of_gt hp))
      (Or.inr (by simpa only [neg_sq] using heavy_energy_square v δ))
    simpa only [Complex.ofReal_neg] using h

theorem light_pair_multiplicity (v : Fin 3 → ℝ) (δ : ℝ) (h : lightEnergy v δ ≠ 0) :
    (lineHamiltonian v δ).charpoly.rootMultiplicity (lightEnergy v δ : ℂ)=2 ∧
    (lineHamiltonian v δ).charpoly.rootMultiplicity (-(lightEnergy v δ : ℂ))=2 := by
  constructor
  · exact signed_multiplicity v δ _ h (Or.inl (light_energy_square v δ))
  · have hh := signed_multiplicity v δ (-lightEnergy v δ) (neg_ne_zero.mpr h)
      (Or.inl (by simpa only [neg_sq] using light_energy_square v δ))
    simpa only [Complex.ofReal_neg] using hh

theorem light_zero_iff (v : Fin 3 → ℝ) (δ : ℝ) :
    lightEnergy v δ=0 ↔ ConcreteSpectrum.lineNorm v=0 ∧ δ=0 := by
  constructor
  · intro h
    have hs := light_energy_square v δ
    rw [h] at hs
    have hm := (DetuningGap.gap_le δ).1
    have hk := E8Action.ConcreteSpectrum.lineNorm_nonneg v
    have hz : DetuningGap.lightGap δ=0 := by nlinarith [sq_nonneg (DetuningGap.lightGap δ)]
    have hd := DetuningGap.gap_relation δ
    rw [hz] at hd
    constructor <;> nlinarith
  · rintro ⟨hs,rfl⟩
    simp [lightEnergy, hs, DetuningGap.light_gap_zero]

theorem origin_zero_multiplicity : (lineHamiltonian 0 0).charpoly.rootMultiplicity 0=4 := by
  rw [origin_charpoly]
  have hf : (X^4*(X-1)^2*(X+1)^2 : ℂ[X]) = ((X-1)^2*(X+1)^2)*(X-C 0)^4 := by
    simp; ring
  rw [hf, rootMultiplicity_mul_X_sub_C_pow (by
    exact mul_ne_zero (pow_ne_zero 2 (by simpa using (monic_X_sub_C (1 : ℂ)).ne_zero))
      (pow_ne_zero 2 (by simpa using (monic_X_add_C (1 : ℂ)).ne_zero)))]
  have hz : (((X-1)^2*(X+1)^2 : ℂ[X])).rootMultiplicity 0=0 :=
    rootMultiplicity_eq_zero (by norm_num [IsRoot])
  rw [hz]

end E8Action.SignedSpectrum
