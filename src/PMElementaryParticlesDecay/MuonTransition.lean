import PMAction.TransitionExecution
import PMAction.MovingRecord
import PMElementaryParticlesDecay.DecayLaw

/-!
# Muon decay as a transition between admitted executions

The decay shape is `PMAction.TransitionExecution`: a `before` execution viable until a handoff
tick, carried into free products that persist. For the muon:

* `before`: the muon's light record (`PMAction.MovingRecord.lightRecord`, light mass `mMu`);
* products: the electron and the two neutrinos, each a light record with its own light mass;
* `carry`: each product starts on its own mode at clock `0`.

`muonTransition_holds`: if the products' light records satisfy their six-pillar conditions, the
transition holds for every handoff tick, so the joined history is viable at every tick
(`TransitionExecution.history_viable`).

**Which pillar the muon lacks.** An open decay channel is a direction in which the record has no
room: read the channel amplitude as a position coordinate whose viable set is `{0}` (the muon
with no amplitude in the channel). Every disturbance off `0` leaves it, so the distance to the
non-viable set is `0` (`open_channel_no_margin`) and the record does not persist
(`open_channel_not_persists`, via `PillarNecessity.margin_necessary`). The muon's record is
coherent (Protocol) but its Margin fails in the channel direction.

**Handoff law.** The handoff tick is not fixed: survival to tick `n` is `exp(-beta c n)` for a
channel of per-tick cost `c` (`DecayLaw.ticks_exact`), positive hazard iff `c > 0`
(`DecayLaw.hazard_pos_iff`).

Open: the carry from the charged-current operator (`CarrierTransitionOperator.substrateOperator`)
in place of the fixed starts; the light masses (PMAction TODO: the lightest is off the wire); the
channel cost `c` from the substrate.
-/

noncomputable section
namespace PMElementaryParticlesDecay.MuonTransition
open PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open PMAction PMAction.MovingRecord

/-! ## The open channel removes Margin -/

/-- **An open channel leaves no room**: the point `0` is at distance `0` from `{0}ᶜ`. -/
theorem open_channel_no_margin : Metric.infDist (0 : ℝ) ({0}ᶜ : Set ℝ) = 0 := by
  apply Metric.infDist_zero_of_mem_closure
  rw [closure_compl_singleton]
  exact Set.mem_univ _

/-- **A record whose viable set in the channel is `{0}` and which sits at `0` does not persist.** -/
theorem open_channel_not_persists {P : Type*} [ProtocolReading P] (m : Model ℝ P)
    (hv : m.viable = {0}) (h0 : (m.trace 0).position = 0) : ¬ Persists m := by
  intro hp
  have hm : 0 < Metric.infDist (m.trace 0).position m.viableᶜ := margin_necessary m hp 0
  rw [h0, hv, open_channel_no_margin] at hm
  exact lt_irrefl _ hm

/-! ## The transition -/

/-- Light-record parameters: velocity term `epsilon`, light mass `m`, tick `tau`. -/
structure LightParams where
  ε : ℝ
  m : ℝ
  hε : ε ≠ 0
  hm : m ≠ 0

/-- A light record from its parameters. -/
def LightParams.record (p : LightParams) (τ : ℝ) (hτ : 0 < τ) : AdmittedExecution ℝ UnitaryProtocol :=
  lightRecord p.ε p.m p.hε p.hm τ hτ

/-- **Muon decay**: the muon's light record hands off at tick `n` to the electron and the two
neutrinos, each starting on its own mode. -/
def muonTransition (mu : LightParams) (products : Fin 3 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (n : ℕ) : TransitionExecution ℝ UnitaryProtocol 3 where
  before := mu.record τ hτ
  products := fun i => (products i).record τ hτ
  handoff := n
  carry := fun _ i => ((products i).record τ hτ).start
  carry_start := fun _ => rfl

/-- **The transition holds** for every handoff tick when the muon and every product satisfy the
light-record conditions (`E tau <= pi`). -/
theorem muonTransition_holds (mu : LightParams) (products : Fin 3 → LightParams) (τ : ℝ)
    (hτ : 0 < τ) (n : ℕ) (hmu : lightEnergy mu.ε mu.m * τ ≤ Real.pi)
    (hp : ∀ i, lightEnergy (products i).ε (products i).m * τ ≤ Real.pi) :
    (muonTransition mu products τ hτ n).Holds := by
  refine ⟨AdmittedExecution.viableUntil_of_persists _ ?_ n, fun i => ?_⟩
  · exact RestExecution.restExecution_persists _
      (movingProtocol_coherent mu.ε mu.m _ mu.hε _ _ mu.hm) _ _ hmu
  · exact RestExecution.restExecution_persists _
      (movingProtocol_coherent (products i).ε (products i).m _ (products i).hε _ _
        (products i).hm) _ _ (hp i)

end PMElementaryParticlesDecay.MuonTransition
