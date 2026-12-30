import E8Substrate.E8Unique

/-!
# Two copies of E8

`E8 ⊕ E8` is positive, even and unimodular, and its rank is 16. So these three do not lead to rank eight
(`minimality_needed`). What each postulate of the vacuum rules out is in `VacuumIndependence`.
-/

noncomputable section
open Matrix

namespace E8Substrate.Postulates

/-- Block-diagonal sum of two copies of an 8×8 matrix (index type `Fin 8 ⊕ Fin 8`, rank 16). -/
def blk {R : Type*} [Zero R] (M : Matrix (Fin 8) (Fin 8) R) :
    Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) R :=
  fromBlocks M 0 0 M

lemma q_split {R : Type*} [CommRing R] (M : Matrix (Fin 8) (Fin 8) R) (x : Fin 8 ⊕ Fin 8 → R) :
    x ⬝ᵥ (blk M *ᵥ x) = (x ∘ Sum.inl) ⬝ᵥ (M *ᵥ (x ∘ Sum.inl))
      + (x ∘ Sum.inr) ⬝ᵥ (M *ᵥ (x ∘ Sum.inr)) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, blk]

/-- `E8 ⊕ E8`: positive-definite, even and unimodular of rank 16. Without the minimal-rank
postulate, the remaining postulates do not force rank eight. -/
theorem minimality_needed :
    Fintype.card (Fin 8 ⊕ Fin 8) = 16 ∧
    ((blk Lattices.gram).map (Int.cast : ℤ → ℝ)).PosDef ∧
      (∀ z : Fin 8 ⊕ Fin 8 → ℤ, Even (z ⬝ᵥ (blk Lattices.gram *ᵥ z))) ∧
      IsUnit (blk Lattices.gram).det := by
  refine ⟨by simp, ?_, fun z => ?_, ?_⟩
  · have hE := RankEight.e8_even_unimodular.1
    have hmap : (blk Lattices.gram).map (Int.cast : ℤ → ℝ)
        = blk (Lattices.gram.map (Int.cast : ℤ → ℝ)) := by
      simp [blk, fromBlocks_map]
    rw [hmap]
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · simp only [blk, IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero]
      rw [hE.1]
    · simp only [star_trivial]
      rw [q_split]
      have hl := fun (v : Fin 8 → ℝ) (hv : v ≠ 0) => hE.dotProduct_mulVec_pos hv
      have nn : ∀ v : Fin 8 → ℝ, 0 ≤ v ⬝ᵥ ((Lattices.gram.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
        intro v; by_cases hv : v = 0
        · simp [hv]
        · simpa using (hl v hv).le
      by_cases h1 : x ∘ Sum.inl = 0
      · have h2 : x ∘ Sum.inr ≠ 0 := by
          intro h2; apply hx; ext i
          cases i with
          | inl a => exact congrFun h1 a
          | inr a => exact congrFun h2 a
        have := hl _ h2
        simp only [star_trivial] at this
        linarith [nn (x ∘ Sum.inl)]
      · have := hl _ h1
        simp only [star_trivial] at this
        linarith [nn (x ∘ Sum.inr)]
  · rw [q_split]
    obtain ⟨k, hk⟩ := Lattices.even_norm (z ∘ Sum.inl)
    obtain ⟨l, hl⟩ := Lattices.even_norm (z ∘ Sum.inr)
    simp only [Lattices.pairing] at hk hl
    exact ⟨k + l, by rw [hk, hl]; ring⟩
  · rw [blk, det_fromBlocks_zero₂₁]
    exact Lattices.gram_unimodular.mul Lattices.gram_unimodular

end E8Substrate.Postulates
