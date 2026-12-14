import ParticleAction.PassageAction
import ParticleFlavor.CKM

/-! Counterexamples within the admitted operator class. No claim that
the physical interface executes either extreme. -/
noncomputable section
namespace ParticleFlavor.ProbeLimits
open Matrix ParticleAction NodeLaws NodeCarrier E8Action.CommonResponse

/-- Same fixed axis and comparison flag, with both extreme transfer
probabilities. Small glue needs more than a one-reference law. -/
theorem flag_ambiguity :
    ∃ A B : Register, OneClassNode A 1 ∧ OneClassNode B 1 ∧
      stateFlag A (Pi.single 0 1) = stateFlag B (Pi.single 0 1) ∧
      NodeRecord.branchWeight A 0 2 = 0 ∧ NodeRecord.branchWeight B 0 2 = 1 := by
  let z : Fin 3 → ℂ := ![Complex.I, 1, -Complex.I]
  have a := NodeDensity.fixed_reference z (by
    intro i
    fin_cases i <;> simp [z]) 1 rfl
  have b := CKM.rot13_one_reference (c := 0) (s := 1) (u := 1) (by norm_num) (by simp)
  refine ⟨_, _, a, b, ?_, ?_, ?_⟩
  · rw [PassageAction.basis_flag _ a.1, PassageAction.basis_flag _ b.1]
    simp [z, CKM.rot13]
  · simp [NodeRecord.branchWeight]
  · simp [NodeRecord.branchWeight, CKM.rot13]

/-- Branch powers and ordinary diagonal comparisons are CP-even.
The quarter-turn setting requires a separately oriented reference. -/
theorem conjugate_probe (W : Register) (h : W ∈ unitary _) :
    W.map star ∈ unitary Register ∧
    (∀ i j, NodeRecord.branchWeight (W.map star) i j = NodeRecord.branchWeight W i j) ∧
    (∀ j, stateFlag (W.map star) (Pi.single j 1) = stateFlag W (Pi.single j 1)) ∧
    CKM.jarlskog (W.map star) = -CKM.jarlskog W := by
  have hc : W.map star ∈ unitary Register := Matrix.map_star_mem_unitaryGroup_iff.mpr h
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro i j
    simp [NodeRecord.branchWeight]
  · intro j
    rw [PassageAction.basis_flag _ hc, PassageAction.basis_flag _ h]
    simp
  · have e := Complex.conj_im (W 0 0 * W 1 1 * star (W 0 1) * star (W 1 0))
    simpa [CKM.jarlskog, Complex.star_def] using e

end ParticleFlavor.ProbeLimits
