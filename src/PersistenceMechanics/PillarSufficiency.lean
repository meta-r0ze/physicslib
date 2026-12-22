import PersistenceMechanics.PillarNecessity

/-!
# The six pillars are exactly what persistence needs in the model

`PillarNecessity.six_necessary` removes one pillar at a time and shows the system fails. This module
proves the converse for the same model class. `Held` states each pillar with its size: enough intake,
not only some intake. Then:

* `persists_iff_held`: a model persists exactly when all six are held;
* `no_seventh`: any requirement met by every persisting model already follows from the six;
* `none_redundant`: each pillar can fail alone while the other five hold.

The model's state is a reserve, a position, a record, a feedback level, two components and a clock.
The last section drops that restriction. For any system and any constraint, holding forever under every
disturbance is the same as two roles (`Completeness.always_iff`): a safe region that contains the start
and meets the constraint (provision), and an update that never leaves it (defense). Three constraints
therefore give six roles and no seventh (`Completeness.persists_iff_six`), and neither role replaces
the other. This is the paper's table of pillars. What it takes as given is the paper's first step: that
persisting means keeping Finiteness, Conservation and Causality. The count of two is proved and the
count of three is an input. `Distinguishability` replaces that list by one definition.
-/
noncomputable section
namespace PersistenceMechanics.PillarNecessity

variable {E : Type*} [NormedAddCommGroup E] {P : Type*} [ProtocolReading P]

/-- Capacity with its size: the reserve starts nonnegative and intake covers demand. -/
def CapacityHeld (m : Model E P) : Prop := 0 ≤ (m.trace 0).reserve ∧ m.demand ≤ m.intake
/-- Margin with its size: every admitted disturbance leaves the position viable. -/
def MarginHeld (m : Model E P) : Prop :=
  ∀ t delta, ‖delta‖ < m.radius → (m.trace t).position + delta ∈ m.viable
/-- Map with its size: the record starts within tolerance and correction covers the drift. -/
def MapHeld (m : Model E P) : Prop :=
  |(m.trace 0).record - m.reference| ≤ m.recordBound ∧ m.drift ≤ m.mapGain * m.recordBound
/-- Governor with its size: feedback starts within its bound, and is capped or not amplified. -/
def GovernorHeld (m : Model E P) : Prop :=
  (m.trace 0).feedback ≤ m.feedbackBound ∧ (m.capped = true ∨ |m.gain| ≤ 1)

/-- The six pillars, each with its size. -/
def Held (m : Model E P) : Fin 6 → Prop :=
  ![CapacityHeld m, MarginHeld m, MapHeld m, ProtocolReading.Coherent m.protocol, Toll m,
    GovernorHeld m]

omit [ProtocolReading P] in
theorem reserve_eq (m : Model E P) (t : ℕ) :
    (m.trace t).reserve = (m.trace 0).reserve + t * (m.intake - m.demand) := by
  induction t with
  | zero => simp
  | succ k ih => rw [m.reserve_step, ih]; push_cast; ring

omit [ProtocolReading P] in
theorem record_within (m : Model E P) (h : MapHeld m) (t : ℕ) :
    |(m.trace t).record - m.reference| ≤ m.recordBound := by
  induction t with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨hl, hu⟩ := abs_le.mp ih
    have hg := sub_nonneg.mpr m.mapGain_le_one
    have h1 := mul_le_mul_of_nonneg_left hu hg
    have h2 := mul_le_mul_of_nonneg_left hl hg
    have h3 := mul_nonneg m.mapGain_nonneg ((abs_nonneg _).trans h.1)
    have hd := m.drift_pos
    rw [m.record_step, abs_le]
    constructor <;> nlinarith [h.2]

omit [ProtocolReading P] in
theorem feedback_within (m : Model E P) (h : GovernorHeld m) (t : ℕ) :
    (m.trace t).feedback ≤ m.feedbackBound := by
  by_cases hc : m.capped = true
  · cases t with
    | zero => exact h.1
    | succ k => rw [m.feedback_step]; simp [hc]
  · have hg := h.2.resolve_left hc
    have hb : ∀ t, |(m.trace t).feedback| ≤ (m.trace 0).feedback := by
      intro t
      induction t with
      | zero => exact (abs_of_pos m.feedback_initial).le
      | succ k ih =>
        rw [m.feedback_step]
        simp only [hc, Bool.false_eq_true, ite_false, abs_mul]
        calc |m.gain| * |(m.trace k).feedback| ≤ 1 * |(m.trace k).feedback| :=
              mul_le_mul_of_nonneg_right hg (abs_nonneg _)
          _ ≤ (m.trace 0).feedback := by rw [one_mul]; exact ih
    exact (le_abs_self _).trans ((hb t).trans h.1)

/-- A persisting uncapped feedback is not amplified in either sign. -/
theorem governor_held (m : Model E P) (hp : Persists m) : GovernorHeld m := by
  refine ⟨(viable_at m hp 0).2.2.2, ?_⟩
  by_cases hc : m.capped = true
  · exact Or.inl hc
  · right
    by_contra hg
    have hstep : ∀ t, (m.trace (t+1)).feedback = m.gain * (m.trace t).feedback := by
      intro t; rw [m.feedback_step]; simp [hc]
    have hsq : 1 < m.gain ^ 2 := by
      have := one_lt_sq_iff₀ (abs_nonneg m.gain) |>.mpr (lt_of_not_ge hg)
      rwa [sq_abs] at this
    obtain ⟨t, ht⟩ := Pillars.runaway (x := fun t => (m.trace (2*t)).feedback)
      hsq m.feedback_initial
      (fun t => by
        show (m.trace (2*(t+1))).feedback = _
        rw [show 2*(t+1) = 2*t+1+1 by ring, hstep, hstep]; ring) m.feedbackBound
    exact (not_lt_of_ge (viable_at m hp (2*t)).2.2.2) ht

/-- **A model persists exactly when all six pillars are held.** -/
theorem persists_iff_held (m : Model E P) : Persists m ↔ ∀ i, Held m i := by
  constructor
  · intro hp i
    have h0 := viable_at m hp 0
    fin_cases i
    · exact ⟨h0.1, capacity_necessary m hp⟩
    · exact fun t delta hd => (hp.1 t delta hd).2.1
    · exact ⟨h0.2.2.1, drift_le_gain_bound m hp⟩
    · exact hp.2.2
    · exact toll_necessary m hp
    · exact governor_held m hp
  · intro h
    have hcap : CapacityHeld m := h 0
    have hmar : MarginHeld m := h 1
    have hmap : MapHeld m := h 2
    have hpro : ProtocolReading.Coherent m.protocol := h 3
    have htol : 0 < m.tollFloor := h 4
    have hgov : GovernorHeld m := h 5
    refine ⟨fun t delta hd => ⟨?_, hmar t delta hd, record_within m hmap t,
      feedback_within m hgov t⟩, fun dt hdt T => ?_, hpro⟩
    · show 0 ≤ (m.trace t).reserve
      rw [reserve_eq]
      exact add_nonneg hcap.1 (mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hcap.2))
    · obtain ⟨N, hN⟩ := Pillars.toll_excludes_zeno htol (fun k => (hdt k).2) T
      exact ⟨N, hN N le_rfl⟩

/-- **No seventh requirement in the model.** Whatever every persisting model satisfies already follows
from the six. -/
theorem no_seventh (requirement : Model E P → Prop) (h : ∀ m, Persists m → requirement m)
    (m : Model E P) (six : ∀ i, Held m i) : requirement m :=
  h m ((persists_iff_held m).mpr six)

/-- The witness with one pillar removed. -/
def without : Fin 6 → Model ℝ Exchange := ![
  { witness with trace := fun t => ⟨1 - t, 0, 1, 1⟩, intake := 0, intake_nonneg := le_rfl
                 reserve_step := by intro t; simp [witness] },
  { witness with viable := {0}, nonviable := ⟨1, by simp⟩ },
  { witness with trace := fun t => ⟨1, 0, t, 1⟩, mapGain := 0, mapGain_nonneg := le_rfl
                 mapGain_le_one := zero_le_one
                 record_step := by intro t; simp [witness] },
  { witness with protocol :=
      { first := fun t => t, second := fun _ => 0, exchange := 0, coherenceBound := 1
        exchange_nonneg := le_rfl, exchange_le_half := by norm_num, driveA := 1, driveB := 0
        different_drives := by norm_num
        first_step := by intro t; push_cast; ring
        second_step := by intro t; ring } },
  { witness with tollFloor := 0, toll_nonneg := le_rfl },
  { witness with trace := fun t => ⟨1, 0, 1, 2 ^ t⟩, gain := 2
                 feedback_initial := by norm_num
                 feedback_step := by intro t; simp [witness, pow_succ]; ring }]

/-- **None of the six is redundant.** Each can fail alone while the other five are held. -/
theorem none_redundant (i : Fin 6) :
    ¬ Held (without i) i ∧ ∀ j, j ≠ i → Held (without i) j := by
  have hw := (persists_iff_held witness).mp witness_persists
  have h0 : CapacityHeld witness := hw 0
  have h1 : MarginHeld witness := hw 1
  have h2 : MapHeld witness := hw 2
  have h3 : ProtocolReading.Coherent witness.protocol := hw 3
  have h4 : Toll witness := hw 4
  have h5 : GovernorHeld witness := hw 5
  fin_cases i
  · refine ⟨fun h => absurd h.2 (by simp [without, witness]), fun j hj => ?_⟩
    fin_cases j
    exacts [absurd rfl hj, h1, h2, h3, h4, h5]
  · refine ⟨fun h => ?_, fun j hj => ?_⟩
    · have := h 0 (1/2) (by simp [without, witness]; norm_num)
      simp [without, witness] at this
    · fin_cases j
      exacts [h0, absurd rfl hj, h2, h3, h4, h5]
  · refine ⟨fun h => absurd h.2 (by simp [without, witness]), fun j hj => ?_⟩
    fin_cases j
    exacts [h0, h1, absurd rfl hj, h3, h4, h5]
  · refine ⟨fun h => absurd (Exchange.necessary _ h) (by simp [without]), fun j hj => ?_⟩
    fin_cases j
    exacts [h0, h1, h2, absurd rfl hj, h4, h5]
  · refine ⟨fun h => absurd h (lt_irrefl _), fun j hj => ?_⟩
    fin_cases j
    exacts [h0, h1, h2, h3, absurd rfl hj, h5]
  · refine ⟨fun h => ?_, fun j hj => ?_⟩
    · rcases h.2 with h | h
      · simp [without, witness] at h
      · exact absurd h (by simp [without])
    · fin_cases j
      exacts [h0, h1, h2, h3, h4, absurd rfl hj]

end PersistenceMechanics.PillarNecessity

/-! ## Any system: three constraints, two roles each -/

namespace PersistenceMechanics.Completeness

variable {State Disturbance : Type*}

/-- Any system: a start and an update that a disturbance can alter. The state may hold anything,
including elapsed time. -/
structure System (State Disturbance : Type*) where
  start : State
  step : Disturbance → State → State

/-- The states some sequence of disturbances can produce. -/
inductive Reached (s : System State Disturbance) : State → Prop
  | start : Reached s s.start
  | step (d : Disturbance) {x : State} : Reached s x → Reached s (s.step d x)

/-- The constraint holds forever, whatever the disturbances. -/
def Always (s : System State Disturbance) (constraint : State → Prop) : Prop :=
  ∀ x, Reached s x → constraint x

/-- **Provision**: the system starts in a safe region where the constraint is met. -/
def Provides (s : System State Disturbance) (constraint safe : State → Prop) : Prop :=
  safe s.start ∧ ∀ x, safe x → constraint x

/-- **Defense**: no disturbance takes the system out of the safe region. -/
def Defends (s : System State Disturbance) (safe : State → Prop) : Prop :=
  ∀ d x, safe x → safe (s.step d x)

/-- **Keeping a constraint is providing it and defending it.** -/
theorem always_iff (s : System State Disturbance) (constraint : State → Prop) :
    Always s constraint ↔ ∃ safe, Provides s constraint safe ∧ Defends s safe := by
  constructor
  · exact fun h => ⟨Reached s, ⟨.start, h⟩, fun d _ hx => .step d hx⟩
  · rintro ⟨safe, ⟨h0, hmeets⟩, hkeep⟩ x hx
    refine hmeets x ?_
    induction hx with
    | start => exact h0
    | step d _ ih => exact hkeep d _ ih

/-- The paper's three constraints. -/
inductive Constraint | finiteness | conservation | causality

/-- **Three constraints, six roles.** A system keeps Finiteness, Conservation and Causality exactly
when each one is provided and each one is defended. -/
theorem persists_iff_six (s : System State Disturbance) (holds : Constraint → State → Prop) :
    (∀ c, Always s (holds c)) ↔
      ∃ safe : Constraint → State → Prop,
        (∀ c, Provides s (holds c) (safe c)) ∧ ∀ c, Defends s (safe c) := by
  constructor
  · intro h
    choose safe hsafe using fun c => (always_iff s (holds c)).mp (h c)
    exact ⟨safe, fun c => (hsafe c).1, fun c => (hsafe c).2⟩
  · rintro ⟨safe, hp, hd⟩ c
    exact (always_iff s (holds c)).mpr ⟨safe c, hp c, hd c⟩

/-- **No seventh role.** Whatever every system keeping the three constraints satisfies already follows
from the six roles. -/
theorem no_seventh_role (holds : Constraint → State → Prop)
    (requirement : System State Disturbance → Prop)
    (h : ∀ s, (∀ c, Always s (holds c)) → requirement s) (s : System State Disturbance)
    (safe : Constraint → State → Prop) (hp : ∀ c, Provides s (holds c) (safe c))
    (hd : ∀ c, Defends s (safe c)) : requirement s :=
  h s ((persists_iff_six s holds).mpr ⟨safe, hp, hd⟩)

/-- **Provision does not replace defense**: a system that starts well and is then disturbed. -/
theorem provision_alone_fails : ∃ (s : System Bool Unit) (constraint : Bool → Prop),
    Provides s constraint constraint ∧ ¬ Always s constraint :=
  ⟨⟨true, fun _ _ => false⟩, (· = true), ⟨rfl, fun _ h => h⟩,
    fun h => Bool.noConfusion (h _ (.step () .start))⟩

/-- **Defense does not replace provision**: a region that is never left, and never entered. -/
theorem defense_alone_fails : ∃ (s : System Bool Unit) (constraint : Bool → Prop),
    Defends s constraint ∧ ¬ Always s constraint :=
  ⟨⟨false, fun _ x => x⟩, (· = true), fun _ _ h => h,
    fun h => Bool.noConfusion (h _ .start)⟩

end PersistenceMechanics.Completeness
