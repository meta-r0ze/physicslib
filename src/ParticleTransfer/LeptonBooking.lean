import ParticleTransfer.MassMixing
import ParticleTransfer.GenerationBreaking

/-! Tests of an output registration as a proposed neutral price operator. -/
noncomputable section
namespace ParticleTransfer.LeptonBooking
open Matrix E8Action

/-- Every occupied input-output pair would need matching prices if
the returned coherent booking were diagonal in both bases. -/
theorem common_price (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U * Uᴴ = 1)
    (w m : Fin 3 → ℝ)
    (h : Uᴴ * LinkExpansion.genDiag w * U = LinkExpansion.genDiag m)
    (i j : Fin 3) (hne : U i j ≠ 0) : w i = m j := by
  have he := congrArg (fun B => U * B) h
  simp only [← Matrix.mul_assoc, hU, one_mul] at he
  have hij := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ => B i j) he
  simp only [LinkExpansion.genDiag, diagonal_mul, mul_diagonal] at hij
  rw [mul_comm (U i j)] at hij
  exact Complex.ofReal_injective (mul_right_cancel₀ hne hij)

/-- Even unequal prices on the charged outputs cannot yield a split
diagonal neutral operator by coherent transport through the proposed PMNS. -/
theorem no_split (w m : Fin 3 → ℝ)
    (h : PMNS.matrixᴴ * LinkExpansion.genDiag w * PMNS.matrix = LinkExpansion.genDiag m) :
    ∃ p, (∀ i, w i = p) ∧ (∀ j, m j = p) := by
  have hp (i j) := common_price _ PMNS.rows w m h i j (GenerationBreaking.pmns_all_nonzero i j)
  exact ⟨m 0, fun i => hp i 0, fun j => (hp 0 j).symm.trans (hp 0 0)⟩

/-- The coherent channel is unchanged by any supplied neutral spectrum.
The spectrum survives in evolution, independently of the route matrix. -/
theorem same_routes (m : Fin 3 → ℝ) :
    PMNS.matrixᴴ * FlavorEvolution.hamiltonian PMNS.matrix m * PMNS.matrix =
      LinkExpansion.genDiag m := by
  rw [Matrix.mul_assoc, MassMixing.diagonalizes _ m PMNS.rows, ← Matrix.mul_assoc,
    PMNS.columns, one_mul]

end ParticleTransfer.LeptonBooking
