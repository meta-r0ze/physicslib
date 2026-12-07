import PMKAutomaton.SubstrateSchedule
import PMSubstrate.PersistenceEvents
import PersistenceMechanics.EventCount

/-!
# Toll frequency on the refresh's own labels

System 2 prices Toll as the probability that a vertex transition keeps the defect
(`PMSubstrate.PersistenceEvents.toll_persistence`). Its label spaces are three legs of
`nodeCapacity = 32` channels, `σ = 5` interaction directions and `R_M = D·Δ = 172` target
addresses. This module puts the same count on the labels of one record refresh
(`SubstrateSchedule.Refresh`): 43 ticks, 32 active, each active tick serving one `Service`.

| System 2 label | Refresh label | Status |
|---|---|---|
| Leg channel (`Fin 32`) | `Service` booked at an active tick | `service_card`, `tick_frequency` |
| Flux orientation (2 of 32) | input/output address of the third leg's service | `orient_card` |
| Interaction direction (`Fin σ`) | `Fin σ` | same set |
| Target address (`Fin 172`) | axis × tick cell `Fin D × Fin Δ` | `target_card` |

* `tick_frequency`: in every refresh each service is booked at exactly one active tick. The
  per-tick frequency of any service is `1/32`. This holds for every labelling `R.label`, so the
  uniform leg measure does not depend on a chosen schedule. It is the record-side form of
  `ChannelSymmetry.invariant_uniform`.
* `record_toll`: with legs and orientation read as above and any injective embedding of the `σ`
  directions into the target cells, `tollTerm baseline` is the probability of the keeping filter
  times the non-aliased fraction.

Readings, not derivations: a vertex leg is the service of an active tick; the flux orientation is
the input/output address (the refresh leaves that order free, and both orientations persist,
`Orientation.two_orientations`); the target address is an axis × tick cell. Open: the record
update acting on these vertex configurations (which successor a configuration has). With it,
the keeping filter would be a theorem about the update instead of System 2's filter on labels.
-/

noncomputable section
namespace PMKAutomaton.VertexTicks
open PMSubstrate PMSubstrate.E8Values PMKAutomaton.SubstrateSchedule
open PersistenceMechanics.EventCount

/-- Active ticks of a refresh. -/
abbrev ActiveTick (R : Refresh) := {s : Fin Delta // s ∈ R.active}

/-- The service booked at an active tick. -/
def tickService (R : Refresh) (t : ActiveTick R) : Service := R.label.symm t

/-- A leg has the System 2 channel count. -/
theorem service_card : Fintype.card Service = baseline.nodeCapacity := by
  simp only [Service, Fintype.card_prod, Fintype.card_fin, Channels.channel_capacity.1]
  rfl

/-- **Uniform leg frequency from the refresh.** Each service is booked at exactly one active
tick, so its per-tick frequency is `1/32` for every refresh labelling. -/
theorem tick_frequency (R : Refresh) (s : Service) :
    prob (Finset.univ.filter fun t : ActiveTick R => tickService R t = s) =
      1 / (baseline.nodeCapacity : ℝ) := by
  have hf : (Finset.univ.filter fun t : ActiveTick R => tickService R t = s) = {R.label s} := by
    ext t
    simp [tickService, Equiv.symm_apply_eq]
  have hc : Fintype.card (ActiveTick R) = baseline.nodeCapacity :=
    (Fintype.card_congr R.label).symm.trans service_card
  simp only [prob, hf, Finset.card_singleton, hc, Nat.cast_one]

/-- Vertex configuration on the refresh labels: three legs and an interaction direction. -/
abbrev Vertex := Service × Service × Service × Fin baseline.embeddingDimension

/-- Target address: an axis × tick cell. -/
abbrev Target := Fin baseline.dimension × Fin Delta

theorem vertex_card : Fintype.card Vertex =
    Fintype.card (Fin 32 × Fin 32 × Fin 32 × Fin 5) := by
  simp only [Vertex, Service, Fintype.card_prod, Fintype.card_fin, Channels.channel_capacity.1]
  rfl

theorem target_card : Fintype.card Target = baseline.resolution := by
  simp only [Target, Fintype.card_prod, Fintype.card_fin]
  rfl

/-- The two orientations of a service: same sector and carrier, either address. -/
def orient (s : Service) : Finset Service :=
  Finset.univ.image fun a : Fin 2 => (s.1, a, s.2.2)

theorem orient_card (s : Service) : (orient s).card = baseline.eulerCharacteristic := by
  unfold orient
  have hinj : Function.Injective fun a : Fin 2 => ((s.1, a, s.2.2) : Service) := by
    intro a b h
    exact congrArg (fun x : Service => x.2.1) h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Configurations that keep the defect relative to a reference: two legs and the direction
return, the third leg carries either orientation. -/
def keep (r : Vertex) : Finset Vertex :=
  {r.1} ×ˢ {r.2.1} ×ˢ orient r.2.2.1 ×ˢ {r.2.2.2}

theorem keep_prob (r : Vertex) :
    prob (keep r) = 2 / ((32 : ℝ) ^ 3 * 5) := by
  have hk : (keep r).card = 2 := by
    simp only [keep, Finset.card_product, Finset.card_singleton, orient_card, one_mul,
      mul_one] <;> rfl
  have hv : Fintype.card Vertex = 32 ^ 3 * 5 := by rw [vertex_card]; simp
  simp only [prob, hk, hv]
  norm_num

/-- **Toll on the refresh labels.** For any reference and any injective embedding of the `σ`
directions into the target cells, `tollTerm` is the keeping probability times the non-aliased
fraction. -/
theorem record_toll (r : Vertex) (e : Fin baseline.embeddingDimension → Target)
    (he : Function.Injective e) :
    tollTerm baseline = prob (keep r) * prob (Finset.univ \ Finset.univ.image e) := by
  have hs : (Finset.univ \ Finset.univ.image e).card = 167 := by
    rw [Finset.card_univ_diff, Finset.card_image_of_injective _ he, target_card]
    rfl
  simp only [keep_prob, prob, hs, target_card]
  norm_num [tollTerm, baseline, Parameters.nodeCapacity, Parameters.resolution]

end PMKAutomaton.VertexTicks
