import PersistenceMechanics.Execution.TransitionExecution
import HadronConstants.MesonLines
import HadronTransitions.ChannelClass
import ParticleTransitions.MuonTransition

/-!
# K⁺ → e⁺ν as a transition between admitted executions

The same shape as π⁺ → e⁺ν (`PionTransition`): `before` the K⁺ composite (seven lines and one
binding line, HadronConstants `MesonLines.kaonPlus_binding_holds`), products the positron and the neutrino.
`kaonPlusTransition_holds`. The failing pillar is the whole's Margin; the channel is allowed and weak
(`HadronTransitions.ChannelClass.kaonPlus_enu_allowed`, `kaonPlus_enu_weak`). The dominant channels
(μ⁺ν, π⁺π⁰) have products that decay in turn (TODO: decay chains).
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions.KaonTransition
open PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open E8Action E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord

/-- The products: the positron and the neutrino, light records at the physical tick. -/
def kaonPlusProducts (leptons : Fin 2 → LightParams) :
    Fin 2 → PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol :=
  fun j => (leptons j).record E8Substrate.ClockScale.recordTick.electronUnits
    E8Substrate.ClockScale.recordTick.positive

/-- **K⁺ → e⁺ν**: the K⁺ composite (seven lines and one binding line) hands off at tick `n`. -/
def kaonPlusTransition {Q : Type*} (q : HadronAction.KaonExecution.KaonIndex → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ) :
    PersistenceMechanics.Execution.CompositeTransition ℝ UnitaryProtocol Q 7 (Fin 7) 2 where
  before := ParticleConstants.RowRecord.linesComposite (n := 6)
    (HadronAction.KaonExecution.kaonQRow q) b w
    HadronConstants.MesonLines.kaonPlusOverhead HadronConstants.MesonLines.kaonPlusOverhead_nonneg Real.pi
  products := kaonPlusProducts leptons
  handoff := n
  carry := fun _ j => (kaonPlusProducts leptons j).start
  carry_start := fun _ => rfl

theorem kaonPlusTransition_holds {Q : Type*} [ProtocolReading Q] (q : HadronAction.KaonExecution.KaonIndex → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ)
    (hb : ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ))
    (hw : w.ViableUntil n)
    (hl : ∀ j, lightEnergy (leptons j).ε (leptons j).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    (kaonPlusTransition q b w leptons n).Holds := by
  have hparts := (HadronConstants.MesonLines.kaonPlus_binding_holds q b w hb hq).1
  refine ⟨⟨fun i => ((kaonPlusTransition q b w leptons n).before.part i).viableUntil_of_persists
      (hparts i) n, hw⟩, fun j => ?_⟩
  exact E8Action.Execution.RestExecution.restExecution_persists _
    (movingProtocol_coherent (leptons j).ε (leptons j).m _ (leptons j).hε _ _ (leptons j).hm)
    _ _ (ModeRecord.single_line_iff.mpr (hl j))

end HadronTransitions.KaonTransition
