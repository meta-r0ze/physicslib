import PersistenceMechanics.Execution.TransitionExecution
import HadronConstants.MesonLines
import HadronTransitions.ChannelClass
import ParticleTransitions.MuonTransition

/-!
# π⁰ → e⁺e⁻ as a transition between admitted executions

The same shape as the muon (Decay `MuonTransition`) and the neutron (`NeutronTransition`):

* `before`: the π⁰ composite, two lines whose binding fits their slack (HadronConstants `MesonLines`,
  `pion0_binding_holds`; `RowRecord.linesComposite` with capacity `0`);
* products: the electron and the positron, light records at the physical tick;
* `carry`: each product starts at its own start.

`pion0Transition_holds`: with a coherent binding, the two lines within `pion0Beta` per tick, the
whole viable until the handoff and both leptons within one line, the transition holds.

**Which pillar fails.** The whole's Margin (`MuonTransition.open_channel_not_persists`). The channel is
allowed (`HadronTransitions.ChannelClass.pion0_ee_allowed`) and electromagnetic
(`HadronTransitions.ChannelClass.pion0_ee_em`). The dominant π⁰ channel, γγ, needs the photon as a record
(HadronTransitions TODO, "First open channel"); this one has stable products only.

π⁺ → e⁺ν (`pionPlusTransition_holds`): the π⁺ composite (two lines and one binding line,
`MesonLines.pionPlus_binding_holds`) to the positron and the neutrino; allowed and weak
(`ChannelClass.pionPlus_enu_allowed`, `pionPlus_enu_weak`). The muon channel π⁺ → μ⁺ν has a product
that decays in turn (TODO: decay chains).
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions.PionTransition
open PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open E8Action E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord

/-- The products: the electron and the positron, light records at the physical tick. -/
def pion0Products (leptons : Fin 2 → LightParams) :
    Fin 2 → PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol :=
  fun j => (leptons j).record E8Substrate.ClockScale.recordTick.electronUnits
    E8Substrate.ClockScale.recordTick.positive

/-- **π⁰ → e⁺e⁻**: the π⁰ composite hands off at tick `n` to the electron and the positron. -/
def pion0Transition {Q : Type*} (q : Fin 2 → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ) :
    PersistenceMechanics.Execution.CompositeTransition ℝ UnitaryProtocol Q 2 (Fin 2) 2 where
  before := ParticleConstants.RowRecord.linesComposite (n := 1) q b w HadronConstants.MesonLines.pion0Overhead
    HadronConstants.MesonLines.pion0Overhead_nonneg 0
  products := pion0Products leptons
  handoff := n
  carry := fun _ j => (pion0Products leptons j).start
  carry_start := fun _ => rfl

theorem pion0Transition_holds {Q : Type*} [ProtocolReading Q] (q : Fin 2 → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ)
    (hb : ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ HadronConstants.MesonLines.pion0Beta * (E8Substrate.E8Values.Delta : ℝ))
    (hw : w.ViableUntil n)
    (hl : ∀ j, lightEnergy (leptons j).ε (leptons j).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    (pion0Transition q b w leptons n).Holds := by
  have hparts := (HadronConstants.MesonLines.pion0_binding_holds q b w hb hq).1
  refine ⟨⟨fun i => ((pion0Transition q b w leptons n).before.part i).viableUntil_of_persists
      (hparts i) n, hw⟩, fun j => ?_⟩
  exact E8Action.Execution.RestExecution.restExecution_persists _
    (movingProtocol_coherent (leptons j).ε (leptons j).m _ (leptons j).hε _ _ (leptons j).hm)
    _ _ (ModeRecord.single_line_iff.mpr (hl j))

/-! ## π⁺ → e⁺ν -/

/-- The products: the positron and the neutrino, light records at the physical tick. -/
def pionPlusProducts (leptons : Fin 2 → LightParams) :
    Fin 2 → PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol :=
  fun j => (leptons j).record E8Substrate.ClockScale.recordTick.electronUnits
    E8Substrate.ClockScale.recordTick.positive

/-- **π⁺ → e⁺ν**: the π⁺ composite (two lines and one binding line) hands off at tick `n`. -/
def pionPlusTransition {Q : Type*} (q : Fin 2 → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ) :
    PersistenceMechanics.Execution.CompositeTransition ℝ UnitaryProtocol Q 2 (Fin 2) 2 where
  before := ParticleConstants.RowRecord.linesComposite (n := 1) q b w
    HadronConstants.MesonLines.pionPlusOverhead HadronConstants.MesonLines.pionPlusOverhead_nonneg Real.pi
  products := pionPlusProducts leptons
  handoff := n
  carry := fun _ j => (pionPlusProducts leptons j).start
  carry_start := fun _ => rfl

theorem pionPlusTransition_holds {Q : Type*} [ProtocolReading Q] (q : Fin 2 → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ)
    (hb : ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ))
    (hw : w.ViableUntil n)
    (hl : ∀ j, lightEnergy (leptons j).ε (leptons j).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    (pionPlusTransition q b w leptons n).Holds := by
  have hparts := (HadronConstants.MesonLines.pionPlus_binding_holds q b w hb hq).1
  refine ⟨⟨fun i => ((pionPlusTransition q b w leptons n).before.part i).viableUntil_of_persists
      (hparts i) n, hw⟩, fun j => ?_⟩
  exact E8Action.Execution.RestExecution.restExecution_persists _
    (movingProtocol_coherent (leptons j).ε (leptons j).m _ (leptons j).hε _ _ (leptons j).hm)
    _ _ (ModeRecord.single_line_iff.mpr (hl j))

end HadronTransitions.PionTransition
