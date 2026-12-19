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
that decays in turn (`pion_muon_chain`).
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions.PionTransition
open PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open E8Action E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord

/-- Two single-line products, light records at the physical tick. -/
def lightProducts (leptons : Fin 2 → LightParams) :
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
  products := lightProducts leptons
  handoff := n
  carry := fun _ j => (lightProducts leptons j).start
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

/-- Both charged-pion channels use the same two lines and binding line. -/
def pionPlusTo {Q : Type*} (q : Fin 2 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ UnitaryProtocol)
    (out : Fin 2 → AdmittedExecution ℝ UnitaryProtocol) (n : ℕ) :
    CompositeTransition ℝ UnitaryProtocol Q 2 (Fin 2) 2 where
  before := ParticleConstants.RowRecord.linesComposite (n := 1) q b w
    MesonLines.pionPlusOverhead MesonLines.pionPlusOverhead_nonneg Real.pi
  products := out
  handoff := n
  carry := fun _ j => (out j).start
  carry_start := fun _ => rfl

/-- **π⁺ → e⁺ν**: the π⁺ composite (two lines and one binding line) hands off at tick `n`. -/
def pionPlusTransition {Q : Type*} (q : Fin 2 → LightParams) (b : Q)
    (w : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ) :
    PersistenceMechanics.Execution.CompositeTransition ℝ UnitaryProtocol Q 2 (Fin 2) 2 :=
  pionPlusTo q b w (lightProducts leptons) n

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

open ParticleTransitions.MuonTransition

/-- Read a composite handoff on the passive whole. The carried states are
those of the actual composite trace at handoff. No reconstruction of the
parts from the whole is needed. -/
def wholeHandoff {Q G : Type*} {k m : ℕ}
    (x : CompositeTransition ℝ UnitaryProtocol Q k G m) :
    TransitionExecution ℝ UnitaryProtocol m where
  before := x.before.whole
  products := x.products
  handoff := x.handoff
  carry := fun _ => x.carry (x.before.tick^[x.handoff] x.before.start)
  carry_start := x.carry_start

/-- π⁺ → μ⁺ν followed by μ⁺ → e⁺νν̄. Slot zero is the very same
five-line muon whole at local time zero. Its lifetime is m ticks from
the pion handoff, with no persistence assumption on the muon. The
spectator neutrino persists. The composite clauses retain part viability
at both handoffs. Product species are channel roles as in MuonTransition,
with light parameters and handoff times supplied. -/
theorem pion_muon_chain {Q R : Type*} [ProtocolReading Q] [ProtocolReading R]
    (q : Fin 2 → LightParams) (b : Q) (w : AdmittedExecution ℝ UnitaryProtocol)
    (lines : Fin 5 → LightParams) (d : R) (u : AdmittedExecution ℝ UnitaryProtocol)
    (nu : AdmittedExecution ℝ UnitaryProtocol) (out : Fin 3 → LightParams) (n m : ℕ)
    (hb : ProtocolReading.Coherent b) (hd : ProtocolReading.Coherent d)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ))
    (hl : ∀ i, lightEnergy (lines i).ε (lines i).m ≤ 2 * (E8Substrate.E8Values.Delta : ℝ))
    (hw : w.ViableUntil n) (hu : u.ViableUntil m) (hn : nu.Persists)
    (hp : ∀ i, lightEnergy (out i).ε (out i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    let y := muonTransition lines d u out m
    let x := pionPlusTo q b w ![y.before.whole, nu] n
    x.before.ViableUntil n ∧ y.Holds ∧
      (wholeHandoff x).ChainHolds 0 (wholeHandoff y) rfl ∧
      ∀ t, (wholeHandoff x).HoldsUntil ![m, t] := by
  intro y x
  have hy : y.Holds := muonTransition_holds lines d u out m hd hl hu hp
  have parts := (MesonLines.pionPlus_binding_holds q b w hb hq).1
  have hx : x.before.ViableUntil n :=
    ⟨fun i => (x.before.part i).viableUntil_of_persists (parts i) n, hw⟩
  have chain : (wholeHandoff x).ChainHolds 0 (wholeHandoff y) rfl := by
    refine ⟨hx.2, ?_, hy.1.2, hy.2⟩
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hn
  refine ⟨hx, hy, chain, fun t => ⟨hx.2, ?_⟩⟩
  intro i
  fin_cases i
  · exact TransitionExecution.ChainHolds.product_viableUntil _ _ _ rfl chain
  · exact nu.viableUntil_of_persists hn t

end HadronTransitions.PionTransition
