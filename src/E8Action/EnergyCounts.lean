import E8Action.SignedSpectrum

/-! Occurrence counts for both signs, with the light zero handled separately. -/
noncomputable section
namespace E8Action.SignedSpectrum
open Matrix Polynomial ConcreteFermion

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
