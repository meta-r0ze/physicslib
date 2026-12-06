import PersistenceMechanics.PillarNecessity
import PersistenceMechanics.UnitaryPillars

/-!
# Six necessities with a unitary Protocol

`PillarNecessity.Model` reads Protocol as two real replicas averaged with a gain between `0` and
`1/2`. A unitary substrate couples its two components through a Hermitian generator instead
(`UnitaryPillars`). `UnitaryModel` is `PillarNecessity.Model` with that one reading changed: the
reserve, viable position, drifting record, tick floor and feedback are as before; Protocol is a
`UnitaryPillars.UnitaryProtocol` (unequal drives, coupling `J`, a state on both components, its
exact flow), and the coherence condition is a locked ratio.

`six_necessary`: a persisting unitary model has Capacity, Margin, Map, Toll, Governor (the same
failure lemmas as `PillarNecessity`) and `J != 0` (`UnitaryPillars.unitary_protocol_necessary`).
Substrate-independent.
-/

noncomputable section
namespace PersistenceMechanics.UnitaryNecessity
open UnitaryPillars

/-- The state without the two real replicas. -/
structure State (E : Type*) where
  reserve : ℝ
  position : E
  record : ℝ
  feedback : ℝ

/-- `PillarNecessity.Model` with a unitary Protocol. -/
structure UnitaryModel (E : Type*) [NormedAddCommGroup E] where
  trace : ℕ → State E
  intake : ℝ
  demand : ℝ
  intake_nonneg : 0 ≤ intake
  demand_nonneg : 0 ≤ demand
  reserve_step : ∀ t, (trace (t + 1)).reserve = (trace t).reserve - demand + intake
  viable : Set E
  nonviable : viableᶜ.Nonempty
  radius : ℝ
  radius_pos : 0 < radius
  reference : ℝ
  recordBound : ℝ
  mapGain : ℝ
  mapGain_nonneg : 0 ≤ mapGain
  mapGain_le_one : mapGain ≤ 1
  drift : ℝ
  drift_pos : 0 < drift
  record_step : ∀ t, (trace (t + 1)).record =
    (trace t).record - mapGain * ((trace t).record - reference) + drift
  protocol : UnitaryProtocol
  tollFloor : ℝ
  toll_nonneg : 0 ≤ tollFloor
  gain : ℝ
  feedbackBound : ℝ
  capped : Bool
  feedback_initial : 0 < (trace 0).feedback
  feedback_step : ∀ t, (trace (t + 1)).feedback =
    if capped then min (gain * (trace t).feedback) feedbackBound else gain * (trace t).feedback

variable {E : Type*} [NormedAddCommGroup E]

def Viable (m : UnitaryModel E) (s : State E) : Prop :=
  0 ≤ s.reserve ∧ s.position ∈ m.viable ∧ |s.record - m.reference| ≤ m.recordBound ∧
    s.feedback ≤ m.feedbackBound

def perturb (s : State E) (delta : E) : State E := {s with position := s.position + delta}

def AllowedDurations (m : UnitaryModel E) (dt : ℕ → ℝ) : Prop :=
  ∀ t, 0 < dt t ∧ m.tollFloor ≤ dt t

/-- Viable under every small disturbance, unbounded elapsed time, and a coherent Protocol. -/
def Persists (m : UnitaryModel E) : Prop :=
  (∀ t delta, ‖delta‖ < m.radius → Viable m (perturb (m.trace t) delta)) ∧
    (∀ dt, AllowedDurations m dt → ∀ T : ℝ, ∃ n : ℕ, T < ∑ k ∈ Finset.range n, dt k) ∧
      m.protocol.Coherent

def Capacity (m : UnitaryModel E) := m.demand ≤ m.intake
def Margin (m : UnitaryModel E) := ∀ t, 0 < Metric.infDist (m.trace t).position m.viableᶜ
def Map (m : UnitaryModel E) := 0 < m.mapGain
def Protocol (m : UnitaryModel E) := m.protocol.J ≠ 0
def Toll (m : UnitaryModel E) := 0 < m.tollFloor
def Governor (m : UnitaryModel E) := m.capped = true ∨ m.gain ≤ 1

theorem viable_at (m : UnitaryModel E) (hp : Persists m) (t : ℕ) : Viable m (m.trace t) := by
  simpa [perturb] using hp.1 t 0 (by simpa using m.radius_pos)

theorem capacity_necessary (m : UnitaryModel E) (hp : Persists m) : Capacity m := by
  by_contra h
  have hd : 0 < m.demand - m.intake := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨t, _, ht⟩ := Pillars.starvation (r := fun t => (m.trace t).reserve) hd
    (fun t => by rw [m.reserve_step]; ring_nf; exact le_rfl)
  exact (not_lt_of_ge (viable_at m hp t).1) ht

theorem margin_necessary (m : UnitaryModel E) (hp : Persists m) : Margin m := by
  intro t
  by_contra hn
  have hz : Metric.infDist (m.trace t).position m.viableᶜ = 0 :=
    le_antisymm (le_of_not_gt hn) Metric.infDist_nonneg
  obtain ⟨delta, hd, hbad⟩ := Pillars.fragility m.viable (m.trace t).position m.nonviable hz
    m.radius m.radius_pos
  exact hbad (hp.1 t delta hd).2.1

theorem map_necessary (m : UnitaryModel E) (hp : Persists m) : Map m := by
  by_contra h
  have hz : m.mapGain = 0 := le_antisymm (le_of_not_gt h) m.mapGain_nonneg
  obtain ⟨t, ht⟩ := Pillars.dissolution (x := fun t => (m.trace t).record) m.drift_pos
    (fun t => by rw [m.record_step, hz]; ring)
    (m.reference + m.recordBound)
  have hb := (abs_le.mp (viable_at m hp t).2.2.1).2
  linarith

theorem protocol_necessary (m : UnitaryModel E) (hp : Persists m) : Protocol m :=
  unitary_protocol_necessary m.protocol hp.2.2

theorem toll_necessary (m : UnitaryModel E) (hp : Persists m) : Toll m := by
  by_contra h
  have hz : m.tollFloor = 0 := le_antisymm (le_of_not_gt h) m.toll_nonneg
  obtain ⟨dt, hd, hzeno⟩ := Pillars.zeno_without_toll
  have ha : AllowedDurations m dt := fun t => ⟨hd t, by rw [hz]; exact (hd t).le⟩
  obtain ⟨n, hn⟩ := hp.2.1 dt ha 1
  exact (not_lt_of_ge (hzeno n).le) hn

theorem governor_necessary (m : UnitaryModel E) (hp : Persists m) : Governor m := by
  by_cases hc : m.capped = true
  · exact Or.inl hc
  · right
    by_contra hg
    obtain ⟨t, ht⟩ := Pillars.runaway (x := fun t => (m.trace t).feedback)
      (lt_of_not_ge hg) m.feedback_initial
      (fun t => by rw [m.feedback_step]; simp [hc]) m.feedbackBound
    exact (not_lt_of_ge (viable_at m hp t).2.2.2) ht

/-- **Six necessities with a unitary Protocol.** -/
theorem six_necessary (m : UnitaryModel E) (hp : Persists m) :
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  ⟨capacity_necessary m hp, margin_necessary m hp, map_necessary m hp,
    protocol_necessary m hp, toll_necessary m hp, governor_necessary m hp⟩

end PersistenceMechanics.UnitaryNecessity
