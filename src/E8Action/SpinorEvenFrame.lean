import E8Action.Machine.VectorEvenFrame

/-!
# Complete even frame of the second glue class

The four antipodal pair sums of the actual spinor carriers form a complete
even frame, complementary to the existing coordinate-odd frame. Representatives
have first coordinate positive; their ordering is only a readout basis choice.
This is a proof basis inside the existing eight labels, not a new register or
physical allocation. It is used to check the class-blind root echo.
-/
noncomputable section
namespace E8Action.SpinorEvenFrame
open Matrix CarrierEvents
abbrev C := Carrier 1

def boxes : Fin 4 → Box := ![
  ![3,3,3,3], ![3,3,1,1], ![3,1,3,1], ![3,1,1,3]]
lemma boxes_valid : ∀ i, valid 1 (boxes i) := by decide +kernel

def representative (i : Fin 4) : C := ⟨boxes i, boxes_valid i⟩
def indicator (v : C) (i : Fin 4) : ℤ :=
  if v = representative i ∨ v = CarrierParity.antipode 1 (representative i) then 1 else 0

lemma pair_gram : ∀ i j : Fin 4,
    (∑ v : C, indicator v i * indicator v j) = if i = j then 2 else 0 := by decide +kernel
lemma carrier_gram : ∀ v w : C,
    (∑ i, indicator v i * indicator w i) =
      (if v = w then 1 else 0) + (if CarrierParity.antipode 1 v = w then 1 else 0) := by
  decide +kernel
lemma contrast_gram : ∀ i j : Fin 4,
    (∑ v : C, vector v i * indicator v j) = 0 := by decide +kernel

def embedding : Matrix C (Fin 4) ℂ := VectorEvenFrame.frame indicator

theorem isometry : embeddingᴴ * embedding = 1 := VectorEvenFrame.isometry_of pair_gram

theorem projector : embedding * embeddingᴴ =
    (1/2 : ℂ) • (1 + (CarrierParity.antipode 1).permMatrix ℂ) := VectorEvenFrame.projector_of carrier_gram

theorem complete : CarrierParity.embedding 1 * (CarrierParity.embedding 1)ᴴ +
    embedding * embeddingᴴ = 1 := by
  rw [CarrierParity.projector, projector]
  module

theorem odd_orthogonal : (CarrierParity.embedding 1)ᴴ * embedding = 0 := VectorEvenFrame.odd_orthogonal_of contrast_gram

/-- Agreement on the complete odd and even frames determines the full operator. -/
theorem eq_of_frames (A B : Matrix C C ℂ)
    (ho : A * CarrierParity.embedding 1 = B * CarrierParity.embedding 1)
    (he : A * embedding = B * embedding) : A = B := by
  calc
    A = A * (CarrierParity.embedding 1 * (CarrierParity.embedding 1)ᴴ +
        embedding * embeddingᴴ) := by rw [complete, Matrix.mul_one]
    _ = B * (CarrierParity.embedding 1 * (CarrierParity.embedding 1)ᴴ +
        embedding * embeddingᴴ) := by
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, ho, he]
    _ = B := by rw [complete, Matrix.mul_one]

end E8Action.SpinorEvenFrame
