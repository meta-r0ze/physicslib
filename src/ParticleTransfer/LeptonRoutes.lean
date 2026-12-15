import ParticleTransfer.ReferenceFlavor
import ParticleTransfer.TransferGraph
import ParticleAction.Transfer.ActiveAddress
import E8Action.GenerationHistory

/-! Packet charts, conditional route readings and the observable exchange test. -/
noncomputable section
namespace ParticleTransfer.LeptonRoutes
open ParticleAction.NodeBoundary ParticleAction.Transfer.ExchangeConventions
open E8Action.GenerationHistory E8Action.GenerationWalls
open PMNS PMNSIntervals Matrix

/-- In charged family order, the whole packet omits 0,2,1. The two
retained addresses recover precisely this coordinate. -/
theorem packet : (indexTransport 1, indexTransport 0, indexTransport 2) = (0,2,1) ∧
    ∀ p : Fin 3, third (indexTransport p - 1) p = indexTransport p := by
  decide +kernel

/-- Use the same slot offset from the active address at both ends.
A one-leg 13 route uniquely selects the omitted slot. -/
theorem one_leg_chart : ∀ s : Fin 3,
    (legs (third (2+s) (0+s)) = 1 ↔ s = 1) ∧
    (legs (third (2+s) (1+s)) = 0 ↔ s = 0) ∧
    (legs (third (1+s) (0+s)) = 0 ↔ s = 1) := by decide +kernel

theorem omitted_routes :
    mode (third 0 2) = .jump ∧ mode (third 0 1) = .promotion ∧
    mode (third 2 1) = .conduction ∧
    legs (third 0 2) = 2 ∧ legs (third 0 1) = 1 ∧ legs (third 2 1) = 0 := by
  decide +kernel

/-- Translating all addresses is orientation preserving, unlike the
reference-omitted exchange in LinkFlux. -/
theorem cyclic : ∀ a b s : Fin 3,
    third (a+s) (b+s) = third a b + s ∧ side (a+s) (b+s) = side a b := by
  decide +kernel

/-- The solar probability cannot be paid independently on both legs
at the same isolated weight. -/
theorem solar_twice : sineSquared 0 * sineSquared 0 < sineSquared 0 := by
  exact mul_lt_of_lt_one_right (sineSquared_range 0).1 (sineSquared_range 0).2

/-- The coherent completion in route names is jump, promotion, conduction. -/
theorem ordered :
    PMNS.matrix = CKM.rot23 (cosine 1) (sine 1) *
      CKM.rot13 (cosine 2) (sine 2) phase * CKM.rot12 (cosine 0) (sine 0) :=
  CKM.ckm_eq_product _ _ _ _ _ _ _

/-- Deleting the interference term by a perfect path record changes the
column-two balance. The change is nonzero for the supplied readout. -/
theorem interference : crossTerm < 0 := by
  rw [crossTerm_exact]
  linarith [ruleNum_bounds.2]

/-- The proposed probe balances the middle column only. The signed
asymmetries on the two other columns cancel exactly. -/
theorem contrast :
    let D := fun j => Complex.normSq (PMNS.matrix 1 j) - Complex.normSq (PMNS.matrix 2 j)
    D 1 = 0 ∧ D 0 = -D 2 ∧ D 2 = Real.pi/21 * (1 - sineSquared 2) ∧ 0 < D 2 := by
  intro D
  have h : D 2 = Real.pi/21 * (1 - sineSquared 2) := by
    simp [D, normSq_expected, expected]
    rw [show sineSquared 1 = (1+Real.pi/21)/2 from rfl]
    ring
  refine ⟨sub_eq_zero.mpr ReferenceFlavor.paper_on_rule, ?_, h, ?_⟩
  · simp [D, normSq_expected, expected, crossTerm_exact, ruleNum]
    ring
  · rw [h]
    exact mul_pos (by positivity) (sub_pos.mpr (sineSquared_range 2).2)

end ParticleTransfer.LeptonRoutes
