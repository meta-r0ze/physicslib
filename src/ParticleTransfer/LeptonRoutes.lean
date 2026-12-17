import ParticleTransfer.HalfTurnAperture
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

/-- **The 23 rows differ by wall.** On the omitted chart the μ address
(`indexTransport 0 = 2`) starts inside the reference's interior and the τ
address (`indexTransport 2 = 1`) does not. The reference wall is derived
(`NodeBoundary.reference_support_wall`, from
`E8Action.ChiralityConvention.weak_acts_on_reference`), and the interior is
what the reference's record couples to (`startsInside_iff_couples`). So the
two 23 rows are not exchange-equivalent with respect to the reference, and
the sign of the 23 strength offset has a derived source. -/
theorem atmospheric_wall :
    startsInside (indexTransport 0) = true ∧ startsInside (indexTransport 2) = false := by
  decide +kernel

/-- **The reference exchange is the μ–τ exchange.** On the omitted chart the charged rows
e, μ, τ have addresses 0, 2, 1 (`packet`), and `referenceOmittedExchange` swaps addresses 1 and 2
while fixing the reference's 0. So the pair balanced by `ReferenceFlavor.reference_omitted_pair_balance`
is μ and τ, from the family order (ParticleConstants `MassHop.ladder_order`) and the chart, not as an
application input. The exchange does not preserve walls (`atmospheric_wall`). -/
theorem reference_exchange_mu_tau :
    referenceOmittedExchange (indexTransport 0) = indexTransport 2 ∧
      referenceOmittedExchange (indexTransport 2) = indexTransport 0 ∧
      referenceOmittedExchange (indexTransport 1) = indexTransport 1 := by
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

open ParticleSubstrate.HandoffAdmittance

/-- A single ten-channel Landauer response needs exactly one scalar
input beyond label blindness: the total conductance of the whole jump.
This applies to the complete port, with no registration on either leg. -/
theorem solar_current_iff (w : Fin 10 → ℝ)
    (hs : ∀ σ : Equiv.Perm (Fin 10), ∀ i, w (σ i) = w i) (i : Fin 10) :
    w i = sineSquared 0 ↔ ∀ l r : ℝ,
      (∑ j, (leftOutflow (w j) l r - l)) = Real.pi * (r-l) := by
  constructor
  · intro he l r
    have hc : ∀ j, w j = Real.pi / 10 := fun j =>
      (closure_one_price w hs j i).trans he
    simp only [node_current, hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro h
    apply HalfTurnAperture.equal_share_from_closure 10 (by decide) w hs _ i
    have ht := h 0 1
    simp only [node_current] at ht
    simpa using ht

/-- The same single-port law admits a passive strip. Even with
ten identical channels, its total current is strictly below the
half-turn. Axis membership does not occur in the drop equations.
The PM-5 owned boundary (BoundaryInterface.path_is_one_stream)
therefore cannot be dismissed by counting lepton channels. -/
theorem strip_witness (Z : ℝ) (hz : 1 ≤ Z) :
    ∃ I a b : ℝ, 0 < I ∧ I < 1 ∧
      1-a = Z*I ∧ a-b = Real.pi*1*I ∧ b = Z*I ∧
      (∀ l r, leftOutflow I l r - l = I*(r-l)) ∧
      (∑ _ : Fin 10, I) < Real.pi := by
  have hp := Real.pi_gt_three
  have hd : 5 < 2*Z + Real.pi := by linarith
  let I := 1 / (2*Z + Real.pi)
  have hi : I < 1/5 := (one_div_lt_one_div_of_lt (by norm_num) hd)
  have he : (2*Z + Real.pi)*I = 1 := by
    unfold I
    field_simp [show 0 < 2*Z + Real.pi by linarith]
  refine ⟨I, 1-Z*I, Z*I, one_div_pos.mpr (by linarith), by linarith,
    by ring, by linear_combination -he, rfl, node_current I, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

end ParticleTransfer.LeptonRoutes
