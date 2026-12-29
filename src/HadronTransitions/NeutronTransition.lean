import PersistenceMechanics.Execution.TransitionExecution
import HadronAction.NucleonInterface
import HadronTransitions.ChannelClass
import ParticleTransitions.MuonTransition
import HadronConstants.NucleonBase

/-!
# Neutron decay as a transition between admitted executions

The decay shape is `PersistenceMechanics.Execution.PersistenceMechanics.Execution.CompositeTransition`, as for the muon
(Decay `MuonTransition`):

* `before`: the nucleon composite (`HadronAction.NucleonInterface.nucleon`: three light records, the
  binding, the interface with overhead the cone's phase `Δ`, and the whole `w`);
* products: the proton, the electron and the antineutrino, each a free record: the proton is its
  whole's record `pr` (it persists, its channel being closed, E8Action `HandoffUpdate.closed`),
  the leptons are light records at the same tick;
* `carry`: each product starts at its own start.

`neutronTransition_holds`: with a coherent binding, the three parts within one line per tick, the
neutron's whole viable until the handoff, the proton's record persisting and the leptons within one
line, the transition holds (`PersistenceMechanics.Execution.CompositeTransition.history_viable` then joins the histories).

**Which pillar fails.** The whole's Margin, as for the muon: the parts and the binding hold, and
the open channel is a coordinate of the whole with viable set `{0}`
(`MuonTransition.open_channel_not_persists`). The channel `n → p e ν̄` is allowed
(`HadronTransitions.Particle.neutron_beta`) and weak (`HadronTransitions.ChannelClass.neutron_beta_weak`); its rate
is `NeutronContinuum`'s.

**Built** (`built`, `built_holds`): the neutron and the proton are here the two nucleons of `NucleonInterface.slotNucleon`, from the same u and d, each with the whole that its three slots induce. No record of a nucleon is an argument. The neutron holds up to each handoff. This does not make it decay: its whole persists in this model, since the open channel is not in the update of the slots. `OpenChannel` puts it in, and then the neutron is not held and the proton is.

Open: the carry's weight (one channel, weight one).
-/

noncomputable section
open HadronSubstrate HadronAction HadronConstants
namespace HadronTransitions.NeutronTransition
open PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open E8Action E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord

/-- The products: the proton's record, the electron, the antineutrino. -/
def neutronProducts (τ : ℝ) (hτ : 0 < τ) (pr : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) : Fin 3 → PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol :=
  ![pr, (leptons 0).record τ hτ, (leptons 1).record τ hτ]

/-- **Neutron decay**: the nucleon composite hands off at tick `n` to the proton, the electron and
the antineutrino. -/
def neutronTransition {Q : Type*} (q : Fin 3 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q)
    (cap reserve : ℝ) (w pr : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ) :
    PersistenceMechanics.Execution.CompositeTransition ℝ UnitaryProtocol Q 3 (ZMod 3) 3 where
  before := HadronAction.NucleonInterface.nucleon q τ hτ b cap reserve w
  products := neutronProducts τ hτ pr leptons
  handoff := n
  carry := fun _ j => (neutronProducts τ hτ pr leptons j).start
  carry_start := fun _ => rfl

/-- **The transition holds**: coherent binding, parts within one line per tick, the neutron's whole
viable until `n`, the proton's record persisting, the leptons within one line. -/
theorem neutronTransition_holds {Q : Type*} [ProtocolReading Q] (q : Fin 3 → LightParams) (τ : ℝ)
    (hτ : 0 < τ) (b : Q) (cap reserve : ℝ) (w pr : PersistenceMechanics.Execution.AdmittedExecution ℝ UnitaryProtocol)
    (leptons : Fin 2 → LightParams) (n : ℕ)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hw : w.ViableUntil n) (hpr : pr.Persists)
    (hl : ∀ j, lightEnergy (leptons j).ε (leptons j).m * τ ≤ Real.pi) :
    (neutronTransition q τ hτ b cap reserve w pr leptons n).Holds := by
  have hpart : ∀ i, ((HadronAction.NucleonInterface.nucleon q τ hτ b cap reserve w).part i).Persists :=
    fun i => E8Action.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _ (hq i)
  refine ⟨⟨fun i => ((neutronTransition q τ hτ b cap reserve w pr leptons n).before.part i).viableUntil_of_persists
      (hpart i) n, hw⟩, ?_⟩
  intro j
  fin_cases j
  · exact hpr
  · exact E8Action.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (leptons 0).ε (leptons 0).m _ (leptons 0).hε _ _ (leptons 0).hm)
      _ _ (hl 0)
  · exact E8Action.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (leptons 1).ε (leptons 1).m _ (leptons 1).hε _ _ (leptons 1).hm)
      _ _ (hl 1)

section
open HadronAction.NucleonInterface
variable (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ) (cap reserve d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (leptons : Fin 2 → LightParams)

/-- **Neutron decay with both nucleons built** from the same u and d. -/
def built (n : ℕ) : CompositeTransition ℝ UnitaryProtocol ParticleSubstrate.WallRestPhase.StreamBinding 3 (ZMod 3) 3 where
  before := slotNucleon .neutron q τ hτ cap reserve d hd θ hθ
  products := neutronProducts τ hτ (slotNucleon .proton q τ hτ cap reserve d hd θ hθ).whole leptons
  handoff := n
  carry := fun _ j => (neutronProducts τ hτ (slotNucleon .proton q τ hτ cap reserve d hd θ hθ).whole leptons j).start
  carry_start := fun _ => rfl

/-- **It holds**, for each handoff. The proton is a whole that its own three quarks induce. -/
theorem built_holds (n : ℕ) (hπ : θ ≤ Real.pi) (hq : ∀ k, lightEnergy (q k).ε (q k).m * τ ≤ Real.pi) (hcap : (E8Substrate.E8Values.Delta : ℝ) ≤ cap + 3 * Real.pi) (hr : 0 ≤ reserve)
    (hl : ∀ j, lightEnergy (leptons j).ε (leptons j).m * τ ≤ Real.pi) :
    (built q τ hτ cap reserve d hd θ hθ leptons n).Holds ∧ (slotNucleon .proton q τ hτ cap reserve d hd θ hθ).Persists ∧ (slotNucleon .proton q τ hτ cap reserve d hd θ hθ).WholeLinked := by
  obtain ⟨hp, hn⟩ := proton_neutron_persist_at_rest q τ hτ cap reserve d hd θ hθ hπ hq hcap hr
  refine ⟨CompositeTransition.holds_of_persists _ hn fun j => ?_, hp, slot_linked .proton q τ hτ cap reserve d hd θ hθ⟩
  fin_cases j
  · exact RestProtocol.rest_record_persists d hd θ hθ hπ
  · exact RestExecution.restExecution_persists _ (movingProtocol_coherent (leptons 0).ε (leptons 0).m _ (leptons 0).hε _ _ (leptons 0).hm) _ _ (hl 0)
  · exact RestExecution.restExecution_persists _ (movingProtocol_coherent (leptons 1).ε (leptons 1).m _ (leptons 1).hε _ _ (leptons 1).hm) _ _ (hl 1)
end

end HadronTransitions.NeutronTransition
