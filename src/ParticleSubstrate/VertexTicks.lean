import ParticleSubstrate.SubstrateSchedule
import ParticleSubstrate.WallRestPhase
import PersistenceMechanics.StateIdentity
import E8Substrate.PersistenceEvents
import PersistenceMechanics.EventCount

/-!
# Toll frequency on the refresh's own labels

System 2 prices Toll as the probability that a vertex transition keeps the defect
(`E8Substrate.PersistenceEvents.toll_persistence`). Its label spaces are three legs of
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

Readings: a vertex leg is the service of an active tick; the target address is an axis × tick
cell. The orientation is not a reading: the refresh reverses every port, and the service's address
follows it (`address_follows_refresh`). The keeping filter is then a theorem about the update
(below, `toll_from_update`), and so is Protocol (`record_protocol`). The record's legs are one bit
(slot served or not, `record_leg_binary`), so the arity argument gives three (`record_three_legs`).
-/

noncomputable section
namespace ParticleSubstrate.VertexTicks
open E8Substrate E8Substrate.E8Values ParticleSubstrate.SubstrateSchedule
open PersistenceMechanics.EventCount

/-- Active ticks of a refresh. -/
abbrev ActiveTick (R : Refresh) := {s : Fin Delta // s ∈ R.active}

/-- The service booked at an active tick. -/
def tickService (R : Refresh) (t : ActiveTick R) : Service := R.label.symm t

/-- A leg has the System 2 channel count. -/
theorem service_card : Fintype.card Service = E8Substrate.E8Values.N := by
  simp only [Service, Fintype.card_prod, Fintype.card_fin, Channels.channel_capacity.1]
  rfl

/-- **Uniform leg frequency from the refresh.** Each service is booked at exactly one active
tick, so its per-tick frequency is `1/32` for every refresh labelling. -/
theorem tick_frequency (R : Refresh) (s : Service) :
    prob (Finset.univ.filter fun t : ActiveTick R => tickService R t = s) =
      1 / (E8Substrate.E8Values.N : ℝ) := by
  have hf : (Finset.univ.filter fun t : ActiveTick R => tickService R t = s) = {R.label s} := by
    ext t
    simp [tickService, Equiv.symm_apply_eq]
  have hc : Fintype.card (ActiveTick R) = E8Substrate.E8Values.N :=
    (Fintype.card_congr R.label).symm.trans service_card
  simp only [prob, hf, Finset.card_singleton, hc, Nat.cast_one]

/-- Vertex configuration on the refresh labels: three legs and an interaction direction. -/
abbrev Vertex := Service × Service × Service × Fin E8Substrate.E8Values.sigma

/-- Target address: an axis × tick cell. -/
abbrev Target := Fin E8Substrate.E8Values.D × Fin Delta

theorem vertex_card : Fintype.card Vertex =
    Fintype.card (Fin 32 × Fin 32 × Fin 32 × Fin 5) := by
  simp only [Vertex, Service, Fintype.card_prod, Fintype.card_fin,
    Channels.channel_capacity.1, E8Substrate.E8Values.sigma_eq]

theorem target_card : Fintype.card Target = E8Substrate.E8Values.RM := by
  simp only [Target, Fintype.card_prod, Fintype.card_fin]
  rfl

/-- The two orientations of a service: same sector and carrier, either address. -/
def orient (s : Service) : Finset Service :=
  Finset.univ.image fun a : Fin 2 => (s.1, a, s.2.2)

theorem orient_card (s : Service) : (orient s).card = E8Substrate.E8Values.chi := by
  unfold orient
  have hinj : Function.Injective fun a : Fin 2 => ((s.1, a, s.2.2) : Service) := by
    intro a b h
    exact congrArg (fun x : Service => x.2.1) h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    E8Substrate.E8Values.chi_eq]

/-- Configurations that keep the defect relative to a reference: two legs and the direction
return, the third leg carries either orientation. -/
def keep (r : Vertex) : Finset Vertex :=
  {r.1} ×ˢ {r.2.1} ×ˢ orient r.2.2.1 ×ˢ {r.2.2.2}

theorem keep_prob (r : Vertex) :
    prob (keep r) = 2 / ((32 : ℝ) ^ 3 * 5) := by
  have hk : (keep r).card = 2 := by
    simp only [keep, Finset.card_product, Finset.card_singleton, orient_card,
      E8Substrate.E8Values.chi_eq, one_mul, mul_one]
  have hv : Fintype.card Vertex = 32 ^ 3 * 5 := by rw [vertex_card]; simp
  simp only [prob, hk, hv]
  norm_num

/-- **Toll on the refresh labels.** For any reference and any injective embedding of the `σ`
directions into the target cells, `tollTerm` is the keeping probability times the non-aliased
fraction. -/
theorem record_toll (r : Vertex) (e : Fin E8Substrate.E8Values.sigma → Target)
    (he : Function.Injective e) :
    tollTerm baseline = prob (keep r) * prob (Finset.univ \ Finset.univ.image e) := by
  have hs : (Finset.univ \ Finset.univ.image e).card = 167 := by
    rw [Finset.card_univ_sdiff, Finset.card_image_of_injective _ he, target_card]
    rfl
  rw [keep_prob]
  simp only [prob, hs, target_card]
  norm_num [tollTerm, baseline, Parameters.nodeCapacity, Parameters.resolution]

/-! ### The keeping filter from the record's update

System 2's filter fixes two legs and lets the third leg's orientation be either. On the record the
filter comes from its own update and `PersistenceMechanics.StateIdentity`: a transition keeps the
record when it agrees with the reference on every reading the record holds, and the record holds
what its refresh re-establishes. The refresh reverses every port (`WallRestPhase.refresh_reverses`):
on the leg services it flips every input/output address at once (`address_follows_refresh`) and
changes nothing else. So the reading it does not hold is the global orientation, an involution
with no fixed point (`refreshAct`, `refreshAct_ne`), and the valid returns of a reference are its
two orientations (`valid_returns_eq`, `recordKeep_card`), the same count as System 2's filter.

The interaction direction: `σ = (D − q) + 2` (`DerivedParameters`), positions in space and points
of the boundary sphere. On the record these are the tick's three direction factors
(`SplitUpdate.direction`) and the two coordinates of the boundary sphere: `Fin 3 ⊕ Fin 2`
(`direction_card`). The refresh does not act on them.

Protocol: the update is a function, so a configuration has one successor among the residual target
cells, the cells the record's `σ` embedded addresses leave free (`residual_card`: `167`); its
frequency is `1/167` (`record_protocol`), Toll's non-aliasing set (`TollFilters`: one set). -/

/-- The refresh on a leg's service: flip the input/output address. -/
def flipAddr (s : Service) : Service := (s.1, Fin.rev s.2.1, s.2.2)

/-- A service's address read as a port direction (`true`: backward). -/
def addrDir (a : Fin 2) : Bool := decide (a = 1)

/-- **The address follows the refresh.** A service whose address reads a port's direction reads
that port's direction after one refresh once flipped (`WallRestPhase.refresh_reverses`). -/
theorem address_follows_refresh (p : WallRestPhase.Ports) (s : Service) (h : addrDir s.2.1 = p.2) :
    addrDir (flipAddr s).2.1 =
      ((WallRestPhase.step (RestWorkload.arcMarkers 43))^[43] p).2 := by
  obtain ⟨s1, a, c⟩ := s
  rw [WallRestPhase.refresh_reverses, ← h]
  fin_cases a <;> rfl

/-- The refresh on a vertex: every leg's address flips; the direction is untouched. -/
def refreshAct (v : Vertex) : Vertex :=
  (flipAddr v.1, flipAddr v.2.1, flipAddr v.2.2.1, v.2.2.2)

theorem refreshAct_invol (v : Vertex) : refreshAct (refreshAct v) = v := by
  ext <;> simp [refreshAct, flipAddr]

theorem refreshAct_ne (v : Vertex) : refreshAct v ≠ v := by
  intro h
  have h1 := congrArg (fun w : Vertex => w.1.2.1) h
  simp only [refreshAct, flipAddr] at h1
  revert h1
  generalize v.1.2.1 = a
  fin_cases a <;> decide

/-- The reading the record holds: a configuration up to the refresh, as its representative with
the first leg's address `0`. -/
def heldReading (v : Vertex) : Vertex := if v.1.2.1 = 0 then v else refreshAct v

/-- The record's valid returns of a reference: the reference and its reversed orientation. -/
def recordKeep (r : Vertex) : Finset Vertex := {r, refreshAct r}

theorem held_cases (v : Vertex) : heldReading v = v ∨ heldReading v = refreshAct v := by
  unfold heldReading
  split_ifs <;> simp

theorem held_refresh (v : Vertex) : heldReading (refreshAct v) = heldReading v := by
  unfold heldReading
  have h : (refreshAct v).1.2.1 = Fin.rev v.1.2.1 := rfl
  rw [h, refreshAct_invol]
  generalize v.1.2.1 = a
  fin_cases a <;> rfl

/-- **The keeping filter is the record's valid returns** (`StateIdentity.validReturns`). -/
theorem valid_returns_eq (r : Vertex) :
    PersistenceMechanics.StateIdentity.validReturns heldReading Finset.univ r = recordKeep r := by
  ext c
  rw [PersistenceMechanics.StateIdentity.validReturns, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, recordKeep, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases held_cases c with hc | hc <;> rcases held_cases r with hr | hr
    · exact Or.inl (hc.symm.trans (h.trans hr))
    · exact Or.inr (hc.symm.trans (h.trans hr))
    · have e : refreshAct c = r := hc.symm.trans (h.trans hr)
      right
      rw [← e, refreshAct_invol]
    · have e : refreshAct c = refreshAct r := hc.symm.trans (h.trans hr)
      left
      have e2 := congrArg refreshAct e
      rwa [refreshAct_invol, refreshAct_invol] at e2
  · rintro (rfl | rfl)
    · rfl
    · exact held_refresh r

theorem recordKeep_card (r : Vertex) : (recordKeep r).card = 2 :=
  PersistenceMechanics.StateIdentity.involution_orbit_card refreshAct r (refreshAct_ne r)

theorem recordKeep_prob (r : Vertex) : prob (recordKeep r) = 2 / ((32 : ℝ) ^ 3 * 5) := by
  have hv : Fintype.card Vertex = 32 ^ 3 * 5 := by rw [vertex_card]; simp
  simp only [prob, recordKeep_card, hv]
  norm_num

/-- **Toll from the record's update.** `tollTerm` is the probability of the record's valid returns
times the non-aliased fraction. -/
theorem toll_from_update (r : Vertex) (e : Fin E8Substrate.E8Values.sigma → Target)
    (he : Function.Injective e) :
    tollTerm baseline = prob (recordKeep r) * prob (Finset.univ \ Finset.univ.image e) := by
  rw [recordKeep_prob, ← keep_prob r]
  exact record_toll r e he

/-- The interaction directions: the tick's three direction factors and the boundary sphere's two
coordinates. -/
theorem direction_card : Fintype.card (Fin 3 ⊕ Fin 2) = E8Substrate.E8Values.sigma := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, E8Substrate.E8Values.sigma_eq]

/-- The residual target cells: those the record's `σ` embedded addresses leave free. -/
abbrev Residual (e : Fin E8Substrate.E8Values.sigma → Target) :=
  {t : Target // t ∉ Finset.univ.image e}

theorem residual_card (e : Fin E8Substrate.E8Values.sigma → Target) (he : Function.Injective e) :
    Fintype.card (Residual e) = 167 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun t : Target => t ∉ Finset.univ.image e) =
      Finset.univ \ Finset.univ.image e := by
    ext t
    rw [Finset.mem_filter, Finset.mem_sdiff]
  rw [h, Finset.card_univ_sdiff, Finset.card_image_of_injective _ he, target_card]
  rfl

/-- **Protocol from the record's update.** The update is a function: a configuration has one
successor among the residual cells, and its frequency is `1/167 = −protocolTerm`. -/
theorem record_protocol (e : Fin E8Substrate.E8Values.sigma → Target) (he : Function.Injective e)
    {X : Type*} (succ : X → Residual e) (x : X) :
    -protocolTerm baseline = prob ({succ x} : Finset (Residual e)) := by
  simp only [prob, Finset.card_singleton, residual_card e he]
  norm_num [protocolTerm, baseline, Parameters.resolution]

/-! ### Three legs

A leg is the service of an active tick; what the record observes locally about it is whether its
slot is served (`legObs`). That is one bit, and both values occur in every refresh (32 active, 11
idle; `record_leg_binary`). On one-bit legs a symmetric reversible two-leg update cannot couple the
legs and a three-leg update can (`E8Substrate.Arity`); Economy takes three (`record_three_legs`). -/

/-- The record's local observation of a leg: is its slot served. -/
def legObs (R : Refresh) (t : Fin Delta) : Bool := decide (t ∈ R.active)

theorem record_leg_binary (R : Refresh) :
    (∃ t, legObs R t = true) ∧ (∃ t, legObs R t = false) := by
  obtain ⟨h1, h2, -⟩ := refresh_counts R
  obtain ⟨s, hs⟩ : R.active.Nonempty := Finset.card_pos.1 (by rw [h1]; norm_num)
  obtain ⟨t, ht⟩ : (Finset.univ \ R.active).Nonempty := Finset.card_pos.1 (by rw [h2]; norm_num)
  exact ⟨⟨s, by simp [legObs, hs]⟩, ⟨t, by simpa [legObs] using ht⟩⟩

/-- **A record transition has three legs.** The record's legs are one bit; two such legs cannot
interact under a symmetric reversible update, three can. -/
theorem record_three_legs (R : Refresh) :
    ((∃ t, legObs R t = true) ∧ (∃ t, legObs R t = false)) ∧
    (∀ f : Equiv.Perm (Bool × Bool), (∀ x, f (Arity.swap2 x) = Arity.swap2 (f x)) →
      ∃ g : Equiv.Perm Bool, (∀ a b, f (a, b) = (g a, g b)) ∨ (∀ a b, f (a, b) = (g b, g a))) ∧
    ((∀ x, Arity.vertex (Arity.s12 x) = Arity.s12 (Arity.vertex x)) ∧
      (∀ x, Arity.vertex (Arity.s23 x) = Arity.s23 (Arity.vertex x)) ∧
      ∀ g : Equiv.Perm Bool, ∀ π : Equiv.Perm (Fin 3), ¬ ∀ x : Fin 3 → Bool,
        (Arity.vertex (x 0, x 1, x 2)).1 = g (x (π 0)) ∧
        (Arity.vertex (x 0, x 1, x 2)).2.1 = g (x (π 1)) ∧
        (Arity.vertex (x 0, x 1, x 2)).2.2 = g (x (π 2))) :=
  ⟨record_leg_binary R, Arity.two_legs_separable, Arity.three_legs_interact⟩

end ParticleSubstrate.VertexTicks
