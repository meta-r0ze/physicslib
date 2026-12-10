import PersistenceMechanics.Execution.TransitionExecution
import PMAction.Execution.MovingRecord
import PMFermionConstants.RowRecord
import PMElementaryParticlesDecay.DecayLaw
import PMElementaryParticlesDecay.ExternalStates
import PersistenceMechanics.DecayChannel

/-!
# Muon decay as a transition between admitted executions

The decay shape is `PersistenceMechanics.Execution.CompositeTransition`: a composite `before` whose parts are
viable until a handoff tick, carried into free products that persist. The muon is not one mode
record (206.77 electron masses, above one line's `pi Delta`, `ModeRecord.single_line_iff`), so:

* `before`: the muon composite (`PMFermionConstants.RowRecord.muonComposite`: five coordinate lines
  at the physical tick, its binding paid from their slack);
* products: the electron and the two neutrinos, each a light record at the physical tick
  (`PMSubstrate.ClockScale.recordTick`), each within one line;
* `carry`: each product starts on its own mode at clock `0`.

`muonTransition_holds`: with a coherent binding, lines within `2` per tick, the muon's whole
(`CompositeExecution.whole`, its collective coordinates) viable until the handoff and products within
one line, the transition holds, so the joined history is viable at every tick
(`CompositeTransition.history_viable`).

**Which pillar the muon lacks.** Its whole's Margin (`CompositeExecution.not_persists_of_whole`): the
lines and the binding hold (`RowRecord.muon_binding_holds`), so the channel is a coordinate of the
whole. An open decay channel is a direction in which the record has no
room: read the channel amplitude as a position coordinate whose viable set is `{0}` (the muon
with no amplitude in the channel). Every disturbance off `0` leaves it, so the distance to the
non-viable set is `0` (`open_channel_no_margin`) and the record does not persist
(`open_channel_not_persists`, via `PillarNecessity.margin_necessary`). The muon's record is
coherent (Protocol) but its Margin fails in the channel direction. The channel sits in the
whole, not in a line or the binding: in the joint update the whole's weight falls each tick while
the parts are unchanged (PMAction `HandoffUpdate.Split.open_channel_drains`).

**Handoff law.** The handoff tick is not fixed: survival to tick `n` is `exp(-beta c n)` for a
channel of per-tick cost `c` (`DecayLaw.ticks_exact`), positive hazard iff `c > 0`
(`DecayLaw.hazard_pos_iff`).

The channel cost per tick is `MuonDecay.tickCost`; the channel itself is `MuonDecay.muonChannel`
(six pillars, `PersistenceMechanics.Decay.DecayChannel`). The whole's record is the parent component
of the joint update of the lines and the channel (PMAction `Execution.HandoffUpdate`): with
`|a|^2 = exp(-tickCost)` its weight after `n` ticks is `exp(-tickCost n)` (`whole_survival`), the
law above. Open: the neutrino light masses.
-/

noncomputable section
namespace PMElementaryParticlesDecay.MuonTransition
open PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open PMAction PMAction.Execution PersistenceMechanics.Execution PMAction.Execution.MovingRecord

/-! ## The open channel removes Margin -/

/-- **An open channel leaves no room**: the point `0` is at distance `0` from `{0}ᶜ`. -/
theorem open_channel_no_margin : Metric.infDist (0 : ℝ) ({0}ᶜ : Set ℝ) = 0 := by
  apply Metric.infDist_zero_of_mem_closure
  rw [closure_compl_singleton]
  exact Set.mem_univ _

/-- **A record whose viable set in the channel is `{0}` and which sits at `0` does not persist**
(`PillarNecessity.point_viable_not_persists`). -/
theorem open_channel_not_persists {P : Type*} [ProtocolReading P] (m : Model ℝ P)
    (hv : m.viable = {0}) (h0 : (m.trace 0).position = 0) : ¬ Persists m :=
  point_viable_not_persists m 0 hv h0

/-! ## The transition -/

/-- **Muon decay**: the muon composite hands off at tick `n` to the electron and the two neutrinos,
light records at the physical tick, each starting on its own mode. -/
def muonTransition {Q : Type*} (lines : Fin 5 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ UnitaryProtocol) (products : Fin 3 → LightParams) (n : ℕ) :
    CompositeTransition ℝ UnitaryProtocol Q 5 (Fin 5) 3 where
  before := PMFermionConstants.RowRecord.muonComposite lines b w
  products := fun i => (products i).record PMSubstrate.ClockScale.recordTick.electronUnits
    PMSubstrate.ClockScale.recordTick.positive
  handoff := n
  carry := fun _ i => ((products i).record PMSubstrate.ClockScale.recordTick.electronUnits
    PMSubstrate.ClockScale.recordTick.positive).start
  carry_start := fun _ => rfl

/-- **The transition holds** at handoff tick `n`: a coherent binding, the muon's lines within `2`
per tick (`RowRecord.muon_binding_holds`), its whole viable until `n` (the whole does not persist:
the channel is open), and every product within one line (`single_line_iff`). -/
theorem muonTransition_holds {Q : Type*} [ProtocolReading Q] (lines : Fin 5 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ UnitaryProtocol) (products : Fin 3 → LightParams) (n : ℕ)
    (hb : ProtocolReading.Coherent b)
    (hl : ∀ i, lightEnergy (lines i).ε (lines i).m ≤ 2 * (PMSubstrate.E8Values.Delta : ℝ))
    (hw : w.ViableUntil n)
    (hp : ∀ i, lightEnergy (products i).ε (products i).m ≤
      Real.pi * (PMSubstrate.E8Values.Delta : ℝ)) :
    (muonTransition lines b w products n).Holds :=
  ⟨⟨fun i => ((muonTransition lines b w products n).before.part i).viableUntil_of_persists
      ((PMFermionConstants.RowRecord.muon_binding_holds lines b w hb hl).1 i) n, hw⟩,
    fun i => RestExecution.restExecution_persists _
      (movingProtocol_coherent (products i).ε (products i).m _ (products i).hε _ _ (products i).hm)
      _ _ (ModeRecord.single_line_iff.mpr (hp i))⟩

/-! ## The carry is forced onto modes; its weight is the transition operator

A product that persists stays on its ray, so it has one frequency (`ExternalStates.persistent_on_shell`).
A light record's two branches have energies `E` and `-E`; a start with weight on both beats and
does not persist (`carry_lands_on_a_branch`). So the carry must start each product on one branch,
an eigenmode of its record, as `muonTransition` does: the carry's form is forced, up to the phase
and the branch sign. What the substrate supplies is the weight of each final cohort: its channel's share of the total
rate (`handoffWeight`; zero when the channel's Governor gate is closed).

The carry has three parts. Each is now placed:

| Part | Status |
| --- | --- |
| Overall phase | Free and not observable: persistence is a ray property (`PMAction.RayPersistence.persists_smul`). |
| Branch sign (`E` or `-E`) | Not selected by the record: its booking is the same on both branches (`ModeRecord.flag_branch_symm`). It is the conjugation label: the conjugate entry is the record on the `-E` branch (EP `CatalogueRecords.conjugate_record`). Lepton-number conservation at the vertex fixes it (EP `CatalogueRecords.weak_vertex_allowed`, `CatalogueSelection.leptonic_template`). |
| Weight | The channel's share of the total rate (`handoffWeight`). The muon has one channel, so its weight is one. |
-/

/-- **A product start on both branches does not persist.** -/
theorem carry_lands_on_a_branch (E : ℝ) (hE : E ≠ 0) (c1 c2 : ℂ) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    ¬ ∀ t : ℝ, ∃ k : ℂ, c1 * Complex.exp (-((E * t : ℝ) : ℂ) * Complex.I) = k * c1 ∧
      c2 * Complex.exp (-((-E * t : ℝ) : ℂ) * Complex.I) = k * c2 :=
  ExternalStates.branches_do_not_persist E (-E) c1 c2 h1 h2 (fun h => hE (by linarith))

/-- The weight of handing off through channel `c` of a family `cs`: its share of the total rate
(`PersistenceMechanics.Decay`). -/
def handoffWeight (β : ℝ) (cs : List PersistenceMechanics.Decay.DecayChannel)
    (c : PersistenceMechanics.Decay.DecayChannel) : ℝ :=
  PersistenceMechanics.Decay.rate β c / PersistenceMechanics.Decay.totalRate β cs

/-- A channel whose Governor gate is closed has weight zero. -/
theorem handoffWeight_closed (β : ℝ) (cs : List PersistenceMechanics.Decay.DecayChannel)
    (c : PersistenceMechanics.Decay.DecayChannel) (h : c.governor = 0) :
    handoffWeight β cs c = 0 := by
  simp [handoffWeight, PersistenceMechanics.Decay.rate, h]

end PMElementaryParticlesDecay.MuonTransition
