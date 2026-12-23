import PersistenceMechanics.Pillars
import Mathlib.Analysis.Normed.Group.Real

/-!
# Six necessities within one discrete robust-persistence model

This model combines a reserve with constant intake/demand, a viable position,
a record corrected toward a retained reference under positive constant drift,
a Protocol reading of two components, positive transition durations with a
declared floor, and linear or capped feedback.

Protocol is a slot: `Model E P` carries a Protocol reading `protocol : P`, and
`ProtocolReading P` says when that reading is coherent and what a coherent
reading forces (`necessary`). Two readings are provided:

* `Exchange` (here): two real replicas under different constant drives,
  averaged with a gain between `0` and `1/2`; coherent means a bounded
  disagreement, which forces a positive gain (`Pillars.decoherence`).
* `UnitaryPillars.UnitaryProtocol`: two components of a Hermitian generator
  with unequal drives and coupling `J`; coherent means a locked ratio, which
  forces `J != 0`.

Persists means viable at every discrete step under every position disturbance
smaller than the supplied positive radius, unbounded elapsed lifetime for
EVERY admitted positive-duration schedule, and a coherent Protocol. These
robustness quantifiers matter: zero distance is not fatal on every unperturbed
path, and a zero declared time floor permits Zeno schedules rather than forcing
every schedule to be Zeno. A nonempty non-viable set, positive record drift,
unequal component drives and positive initial feedback are explicit
restrictions of this model class.

The six necessary mechanisms follow by contradiction from the canonical
failure lemmas in Pillars. This is neither their sufficiency nor the general
six-pillar completeness conjecture. It selects no physical disturbance or
sector-price identification. All quantities here are substrate-independent.
-/
noncomputable section
namespace PersistenceMechanics.PillarNecessity

/-- A Protocol reading: when it is coherent, what it requires, and that coherence forces it. -/
class ProtocolReading (P : Type*) where
 Coherent : P → Prop
 Present : P → Prop
 necessary : ∀ p, Coherent p → Present p

/-- The scalar Protocol reading: two real replicas averaged with gain `exchange`. -/
structure Exchange where
 first : ℕ → ℝ
 second : ℕ → ℝ
 exchange : ℝ
 coherenceBound : ℝ
 exchange_nonneg : 0 ≤ exchange
 exchange_le_half : exchange ≤ 1/2
 driveA : ℝ
 driveB : ℝ
 different_drives : driveB < driveA
 first_step : ∀ t,first (t+1)=first t+exchange*(second t-first t)+driveA
 second_step : ∀ t,second (t+1)=second t+exchange*(first t-second t)+driveB

/-- Without exchange, different drives push the replicas apart. -/
theorem Exchange.necessary (e : Exchange)
    (h : ∀ t,|e.first t-e.second t| ≤ e.coherenceBound) : 0 < e.exchange := by
 by_contra hn
 have hz : e.exchange=0 := le_antisymm (le_of_not_gt hn) e.exchange_nonneg
 obtain ⟨t,ht⟩ := Pillars.decoherence e.different_drives (a := e.first) (b := e.second)
   (fun t => by rw [e.first_step,hz];ring)
   (fun t => by rw [e.second_step,hz];ring) e.coherenceBound
 have hb := (abs_le.mp (h t)).2
 linarith

instance : ProtocolReading Exchange where
 Coherent e := ∀ t,|e.first t-e.second t| ≤ e.coherenceBound
 Present e := 0 < e.exchange
 necessary := Exchange.necessary

structure State (E : Type*) where
 reserve : ℝ
 position : E
 record : ℝ
 feedback : ℝ

structure Model (E : Type*) [NormedAddCommGroup E] (P : Type*) where
 trace : ℕ → State E
 intake : ℝ
 demand : ℝ
 intake_nonneg : 0 ≤ intake
 demand_nonneg : 0 ≤ demand
 reserve_step : ∀ t,(trace (t+1)).reserve=(trace t).reserve-demand+intake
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
 record_step : ∀ t,(trace (t+1)).record=
   (trace t).record-mapGain*((trace t).record-reference)+drift
 protocol : P
 tollFloor : ℝ
 toll_nonneg : 0 ≤ tollFloor
 gain : ℝ
 feedbackBound : ℝ
 capped : Bool
 feedback_initial : 0 < (trace 0).feedback
 feedback_step : ∀ t,(trace (t+1)).feedback=
   if capped then min (gain*(trace t).feedback) feedbackBound else gain*(trace t).feedback

variable {E : Type*} [NormedAddCommGroup E] {P : Type*}

def Viable (m : Model E P) (s : State E) : Prop :=
 0 ≤ s.reserve ∧ s.position∈m.viable ∧ |s.record-m.reference| ≤ m.recordBound ∧
 s.feedback ≤ m.feedbackBound

def perturb (s : State E) (delta : E) : State E := {s with position := s.position+delta}

def AllowedDurations (m : Model E P) (dt : ℕ → ℝ) : Prop :=
 ∀ t,0 < dt t ∧ m.tollFloor ≤ dt t

/-- Infinite viable discrete lifetime with unbounded physical elapsed time,
robust against precisely the stated spatial disturbances and clock schedules,
with a coherent Protocol. -/
def Persists [ProtocolReading P] (m : Model E P) : Prop :=
 (∀ t delta,‖delta‖ < m.radius → Viable m (perturb (m.trace t) delta)) ∧
 (∀ dt,AllowedDurations m dt → ∀ T : ℝ,∃ n : ℕ,T < ∑ k∈Finset.range n,dt k) ∧
 ProtocolReading.Coherent m.protocol

def Capacity (m : Model E P) := m.demand ≤ m.intake
def Margin (m : Model E P) := ∀ t,0 < Metric.infDist (m.trace t).position m.viableᶜ
def Map (m : Model E P) := 0 < m.mapGain
def Protocol [ProtocolReading P] (m : Model E P) := ProtocolReading.Present m.protocol
def Toll (m : Model E P) := 0 < m.tollFloor
def Governor (m : Model E P) := m.capped=true ∨ m.gain ≤ 1

variable [ProtocolReading P]

theorem viable_at (m : Model E P) (hp : Persists m) (t : ℕ) : Viable m (m.trace t) := by
 simpa [perturb] using hp.1 t 0 (by simpa using m.radius_pos)

theorem capacity_necessary (m : Model E P) (hp : Persists m) : Capacity m := by
 by_contra h
 have hd : 0 < m.demand-m.intake := sub_pos.mpr (lt_of_not_ge h)
 obtain ⟨t,_,ht⟩ := Pillars.starvation (r := fun t => (m.trace t).reserve) hd
   (fun t => by rw [m.reserve_step];ring_nf;exact le_rfl)
 exact (not_lt_of_ge (viable_at m hp t).1) ht

theorem margin_necessary (m : Model E P) (hp : Persists m) : Margin m := by
 intro t
 by_contra hn
 have hz : Metric.infDist (m.trace t).position m.viableᶜ=0 :=
  le_antisymm (le_of_not_gt hn) Metric.infDist_nonneg
 obtain ⟨delta,hd,hbad⟩ := Pillars.fragility m.viable (m.trace t).position m.nonviable hz
   m.radius m.radius_pos
 exact hbad (hp.1 t delta hd).2.1

theorem map_necessary (m : Model E P) (hp : Persists m) : Map m := by
 by_contra h
 have hz : m.mapGain=0 := le_antisymm (le_of_not_gt h) m.mapGain_nonneg
 obtain ⟨t,ht⟩ := PersistenceMechanics.Pillars.drift_unbounded (x := fun t => (m.trace t).record) m.drift_pos
   (fun t => by rw [m.record_step,hz];ring)
   (m.reference+m.recordBound)
 have hb := (abs_le.mp (viable_at m hp t).2.2.1).2
 linarith

theorem protocol_necessary (m : Model E P) (hp : Persists m) : Protocol m :=
 ProtocolReading.necessary _ hp.2.2

theorem toll_necessary (m : Model E P) (hp : Persists m) : Toll m := by
 by_contra h
 have hz : m.tollFloor=0 := le_antisymm (le_of_not_gt h) m.toll_nonneg
 obtain ⟨dt,hd,hzeno⟩ := Pillars.zeno_without_toll
 have ha : AllowedDurations m dt := fun t => ⟨hd t,by rw [hz];exact (hd t).le⟩
 obtain ⟨n,hn⟩ := hp.2.1 dt ha 1
 exact (not_lt_of_ge (hzeno n).le) hn

theorem governor_necessary (m : Model E P) (hp : Persists m) : Governor m := by
 by_cases hc : m.capped=true
 · exact Or.inl hc
 · right
   by_contra hg
   obtain ⟨t,ht⟩ := Pillars.runaway (x := fun t => (m.trace t).feedback)
     (lt_of_not_ge hg) m.feedback_initial
     (fun t => by rw [m.feedback_step];simp [hc]) m.feedbackBound
   exact (not_lt_of_ge (viable_at m hp t).2.2.2) ht

/-- Six simultaneous necessities, within this explicitly restricted model class. -/
theorem six_necessary (m : Model E P) (hp : Persists m) :
 Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
 ⟨capacity_necessary m hp,margin_necessary m hp,map_necessary m hp,
 protocol_necessary m hp,toll_necessary m hp,governor_necessary m hp⟩

/-- **Map's gain covers the drift**: a persisting record drifts at most `gain * tolerance` per tick
(`drift <= mapGain * recordBound`). Otherwise the record moves away from its reference by at least
`drift - mapGain * recordBound > 0` every tick and leaves its tolerance. -/
theorem drift_le_gain_bound (m : Model E P) (hp : Persists m) :
    m.drift ≤ m.mapGain * m.recordBound := by
  by_contra h
  push Not at h
  set e := m.drift - m.mapGain * m.recordBound with he
  have hepos : 0 < e := by rw [he]; linarith
  have hx (t : ℕ) : (m.trace t).record - m.reference ≤ m.recordBound :=
    (abs_le.mp (viable_at m hp t).2.2.1).2
  have hlow : ∀ t : ℕ, (m.trace 0).record - m.reference + t * e ≤
      (m.trace t).record - m.reference := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      have hs := m.record_step k
      have hk := mul_le_mul_of_nonneg_left (hx k) m.mapGain_nonneg
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((m.recordBound - ((m.trace 0).record - m.reference)) / e)
  rw [div_lt_iff₀ hepos] at hN
  have := hlow N
  have := hx N
  linarith

/-- **A single-point viable set in a line leaves no Margin.** If the viable set is `{c}` in `ℝ` and
the record sits at `c`, every disturbance leaves it, so the record does not persist. -/
theorem point_viable_not_persists (m : Model ℝ P) (c : ℝ) (hv : m.viable = {c})
    (h0 : (m.trace 0).position = c) : ¬ Persists m := by
  intro hp
  have hm : 0 < Metric.infDist (m.trace 0).position m.viableᶜ := margin_necessary m hp 0
  have hz : Metric.infDist c ({c}ᶜ : Set ℝ) = 0 :=
    Metric.infDist_zero_of_mem_closure (by rw [closure_compl_singleton]; exact Set.mem_univ _)
  rw [h0, hv, hz] at hm
  exact lt_irrefl _ hm

/-- A concrete robust witness: the combined model class is nonempty. The
replicas can share a drift while their disagreement stays bounded. -/
def witness : Model ℝ Exchange where
 trace := fun _ => ⟨1,0,1,1⟩
 intake := 1
 demand := 1
 intake_nonneg := by norm_num
 demand_nonneg := by norm_num
 reserve_step := by intro t;norm_num
 viable := Set.Ioo (-2) 2
 nonviable := ⟨3,by norm_num⟩
 radius := 1
 radius_pos := by norm_num
 reference := 0
 recordBound := 1
 mapGain := 1
 mapGain_nonneg := by norm_num
 mapGain_le_one := le_rfl
 drift := 1
 drift_pos := by norm_num
 record_step := by intro t;norm_num
 protocol :=
  { first := fun t => 1+(t:ℝ)/2
    second := fun t => (t:ℝ)/2
    exchange := 1/2
    coherenceBound := 1
    exchange_nonneg := by norm_num
    exchange_le_half := le_rfl
    driveA := 1
    driveB := 0
    different_drives := by norm_num
    first_step := by intro t;push_cast;ring
    second_step := by intro t;push_cast;ring }
 tollFloor := 1
 toll_nonneg := by norm_num
 gain := 1
 feedbackBound := 1
 capped := false
 feedback_initial := by norm_num
 feedback_step := by intro t;norm_num

theorem witness_persists : Persists witness := by
 refine ⟨?_,?_,?_⟩
 · intro t delta hd
   have hb : |delta| < 1 := by simpa [witness] using hd
   obtain ⟨hl,hu⟩ := abs_lt.mp hb
   dsimp [Viable,perturb,witness]
   exact ⟨by norm_num,⟨by linarith,by linarith⟩,by norm_num,by norm_num⟩
 · intro dt hd T
   obtain ⟨N,hN⟩ := Pillars.toll_excludes_zeno (c := 1) (by norm_num)
     (fun k => (hd k).2) T
   exact ⟨N,hN N le_rfl⟩
 · show ∀ t : ℕ,|1+(t:ℝ)/2-(t:ℝ)/2| ≤ 1
   intro t
   have he : 1+(t:ℝ)/2-(t:ℝ)/2=1 := by ring
   rw [he]
   norm_num

end PersistenceMechanics.PillarNecessity
