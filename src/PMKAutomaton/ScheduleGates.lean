import PMKAutomaton.ScheduleClock
import PMKAutomaton.ClockGatedCycle

/-!
# Conditional turning at serialized schedule phases

The substrate schedule does not define a packet permutation. These results
explicitly use the existing marker-independent kind-1/kind-4 packet adapter.
They are conditional tests of that coupling, not its derivation from Causality.
Tick time determines the coefficient table; no mutable per-site phase field
is present. The global phase in Packet is a proof chart for tick modulo 43.

A distinguished zero-phase gate and each packet-label gate all have average
one and full return 86 on the 43-ring. Markers cannot change their routing.
The zero phase in the reversal-covariant test schedule is IDLE. Turning there
is not identity scattering: an additional clock-to-packet coupling is needed
if an idle slot is required to do nothing. The label-slot gates transform
covariantly only if the label is also reversed by the supplied reverseLabel.
There is no admitted E8 action identifying those 32 labels with packet labels.
-/
noncomputable section
namespace PMKAutomaton.ScheduleGates
open PMKAutomaton.AutonomousRing PMKAutomaton.PhaseTimedRing
open PMKAutomaton.ScheduleClock

/-- This is a chosen packet coupling, not ClockPostulates.schedule's output. -/
def rule (target : ScheduleClock.Phase) : Table := gateTable {target}

/-- Remove the chosen gate phase in the proof chart. -/
def shift {n : ℕ} (target : ScheduleClock.Phase) (s : Packet n) : Packet n := (s.1-target,s.2)

theorem shift_injective {n : ℕ} (target : ScheduleClock.Phase) : Function.Injective (shift (n := n) target) := by
  intro s t he
  apply Prod.ext
  · have hp := congrArg Prod.fst he
    change s.1-target = t.1-target at hp
    simpa only [sub_add_cancel] using congrArg (fun v : ScheduleClock.Phase => v+target) hp
  · simpa only [shift] using congrArg Prod.snd he

theorem shift_step {n : ℕ} (target : ScheduleClock.Phase) (s : Packet n) :
    shift target (packetStep (rule target) s) =
      packetStep ClockGatedCycle.rule (shift target s) := by
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  rw [show rule target = gateTable {target} from rfl,
    show ClockGatedCycle.rule = gateTable {0} from rfl]
  simp only [shift,gate_packet_formula,Finset.mem_singleton,sub_eq_zero,finRotate_apply]
  congr 1 <;> abel

theorem shift_iterate {n : ℕ} (target : ScheduleClock.Phase) (s : Packet n) (t : ℕ) :
    shift target ((packetStep (rule target))^[t] s) =
      (packetStep ClockGatedCycle.rule)^[t] (shift target s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',shift_step,ih,Function.iterate_succ_apply']

theorem turns_shift {n : ℕ} (target : ScheduleClock.Phase) (s : Packet n) (t : ℕ) :
    PhaseTimedRing.reversals (rule target) s t =
      PhaseTimedRing.reversals ClockGatedCycle.rule (shift target s) t := by
  unfold PhaseTimedRing.reversals
  rw [AutonomousRing.reversals_eq_sum,AutonomousRing.reversals_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← shift_iterate,← shift_iterate]
  rfl

theorem drift_shift {n : ℕ} (target : ScheduleClock.Phase) (s : Packet n) (t : ℕ) :
    PhaseTimedRing.displacement (rule target) s t =
      PhaseTimedRing.displacement ClockGatedCycle.rule (shift target s) t := by
  unfold PhaseTimedRing.displacement
  apply Finset.sum_congr rfl
  intro j _
  rw [← shift_iterate,← shift_step]
  rfl

/-- Covers every phase start, position, heading and marker word. -/
theorem unit_cycle (target : ScheduleClock.Phase) (s : Packet 43) :
    (packetStep (rule target))^[86] s = s ∧
      PhaseTimedRing.reversals (rule target) s 86 = 2 ∧
      PhaseTimedRing.displacement (rule target) s 86 = 0 ∧
      average (PhaseTimedRing.reversals (rule target) s 86) 86 = 1 := by
  have hz := ClockGatedCycle.unit_cycle (shift target s)
  refine ⟨?_,?_,?_,?_⟩
  · apply shift_injective target
    rw [shift_iterate,hz.1]
  · rw [turns_shift]; exact hz.2.1
  · rw [drift_shift]; exact hz.2.2.1
  · rw [turns_shift]; exact hz.2.2.2

theorem marker_robust (target : ScheduleClock.Phase) (s : Packet 43) (m : Fin 43 → Bool) :
    (packetStep (rule target))^[86] (s.1,(s.2.1,m)) = (s.1,(s.2.1,m)) ∧
      PhaseTimedRing.displacement (rule target) (s.1,(s.2.1,m)) 86 = 0 ∧
      average (PhaseTimedRing.reversals (rule target) (s.1,(s.2.1,m)) 86) 86 = 1 := by
  have h := unit_cycle target (s.1,(s.2.1,m))
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

/-- Candidate b is a rule reading the active-label observation, conditional
on that observation being native and locally available. -/
theorem own_rule_from_schedule (c : Label) (t : ScheduleClock.Phase) :
    rule (labelPhase c) t = explicitRule (if firstRead t = some c then 4 else 1) false := by
  simp [rule,gateTable,own_slot]

def timedTick (target : ScheduleClock.Phase) (t : ℕ) : Equiv.Perm (AutonomousRing.State 43) :=
  AutonomousRing.tick 43 (rule target (phaseOf t))

theorem timed_tick_period (target : ScheduleClock.Phase) (t : ℕ) :
    timedTick target (t+43) = timedTick target t := by simp [timedTick,phaseOf]

/-- Radius-one native scatter/stream update; fields contain no local clock copy. -/
theorem timed_tick_local (target : ScheduleClock.Phase) (t : ℕ) (f g : AutonomousRing.State 43) (x : Fin 43)
    (hm : f x = g x) (hl : f ((finRotate 43).symm x) = g ((finRotate 43).symm x))
    (hr : f (finRotate 43 x) = g (finRotate 43 x)) :
    timedTick target t f x = timedTick target t g x := by
  change ((((rule target (phaseOf t)) (f ((finRotate 43).symm x))).1.1,
      ((rule target (phaseOf t)) (f (finRotate 43 x))).1.2),
      ((rule target (phaseOf t)) (f x)).2) = _
  rw [hm,hl,hr]
  rfl

theorem phase_of_succ (t : ℕ) : phaseOf (t+1) = finRotate 43 (phaseOf t) := by
  have h : ∀ v : ScheduleClock.Phase, phaseOf (v.val+1) = finRotate 43 v := by decide +kernel
  have hm : phaseOf (t+1) = phaseOf ((phaseOf t).val+1) := by
    apply Fin.ext
    dsimp [phaseOf]
    omega
  exact hm.trans (h _)

theorem phase_rotation (t : ScheduleClock.Phase) (n : ℕ) :
    (finRotate 43)^[n] t = t+phaseOf n := by
  induction n with
  | zero => simp [phaseOf]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,phase_of_succ]
    simp [finRotate_apply,add_assoc]

/-- The complete schedule/packet return is primitive, not merely a return bound. -/
theorem no_short_return (target : ScheduleClock.Phase) (s : Packet 43) (t : ℕ)
    (hpos : 0 < t) (hlt : t < 86) : (packetStep (rule target))^[t] s ≠ s := by
  intro he
  have hs := congrArg (shift target) he
  rw [shift_iterate] at hs
  have hp := congrArg Prod.fst hs
  rw [ClockGatedCycle.native_phase_trace,phase_rotation] at hp
  have hz : phaseOf t = 0 := add_left_cancel (hp.trans (add_zero _).symm)
  have hm : t % 43 = 0 := congrArg Fin.val hz
  have ht : t = 43 := by omega
  subst t
  have hh := ClockGatedCycle.heading_certificate (ClockGatedCycle.heading (shift target s))
  have heh := congrArg ClockGatedCycle.heading hs
  rw [ClockGatedCycle.heading_iterate,hh.1] at heh
  have hd := congrArg Prod.snd heh
  have hn : ∀ d : Bool, (!d) ≠ d := by decide +kernel
  exact hn _ (by simpa only [ClockGatedCycle.heading] using hd)

/-- The actual time-dependent payload law; there is no Phase field in OnePacket. -/
def timedRun (target : ScheduleClock.Phase) (start : ℕ) (p : OnePacket 43) : ℕ → OnePacket 43
  | 0 => p
  | n+1 => AutonomousRing.packetStep (rule target (phaseOf (start+n))) (timedRun target start p n)

/-- The Phase coordinate in earlier lemmas is only a chart of this global tick law. -/
theorem time_chart (target : ScheduleClock.Phase) (start : ℕ) (p : OnePacket 43) (n : ℕ) :
    (packetStep (rule target))^[n] (phaseOf start,p) =
      (phaseOf (start+n),timedRun target start p n) := by
  induction n with
  | zero => simp [timedRun]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext
    · change finRotate 43 (phaseOf (start+n)) = phaseOf (start+(n+1))
      simpa only [Nat.add_assoc] using (phase_of_succ (start+n)).symm
    · rfl

theorem time_payload_return (target : ScheduleClock.Phase) (start : ℕ) (p : OnePacket 43) :
    timedRun target start p 86 = p := by
  have h := congrArg Prod.snd (unit_cycle target (phaseOf start,p)).1
  rw [time_chart] at h
  exact h

theorem localization (target : ScheduleClock.Phase) (s : Packet 43) (n : ℕ) :
    |PhaseTimedRing.displacement (rule target) s n| ≤ 43 := by
  rw [drift_shift]
  exact ClockGatedCycle.localization_bound _ _

/-- The distinguished phase is supplied by the retained negation chart,
not selected by the existential substrate schedule. -/
theorem distinguished_cycle (s : Packet 43) :
    (packetStep (rule 0))^[86] s = s ∧
      PhaseTimedRing.reversals (rule 0) s 86 = 2 ∧
      PhaseTimedRing.displacement (rule 0) s 86 = 0 ∧
      average (PhaseTimedRing.reversals (rule 0) s 86) 86 = 1 := unit_cycle 0 s

/-- All 32 labels get the SAME average. This gate alone gives no species split. -/
theorem every_label_cycle (c : Label) (s : Packet 43) :
    (packetStep (rule (labelPhase c)))^[86] s = s ∧
      PhaseTimedRing.reversals (rule (labelPhase c)) s 86 = 2 ∧
      PhaseTimedRing.displacement (rule (labelPhase c)) s 86 = 0 ∧
      average (PhaseTimedRing.reversals (rule (labelPhase c)) s 86) 86 = 1 :=
  unit_cycle (labelPhase c) s

theorem distinguished_invariant : ClockPhaseSymmetry.Invariant ({0} : Finset ScheduleClock.Phase) := by decide +kernel

/-- A fixed active label's gate is not invariant under phase negation. -/
theorem own_gate_not_invariant (c : Label) :
    ¬ ClockPhaseSymmetry.Invariant ({labelPhase c} : Finset ScheduleClock.Phase) := by
  rw [ClockPhaseSymmetry.invariant_singleton]
  exact own_phase_nonzero c

theorem own_gate_family_covariant (c : Label) : labelPhase (reverseLabel c) = -labelPhase c :=
  own_phase_reverse c

/-- Strict idle identity would forbid the distinguished gate's local action. -/
theorem distinguished_not_idle :
    firstRead 0 = none ∧ (rule 0 0) (single false false) ≠ single false false := by decide +kernel

/-- The time-zero gate can be expressed without a phase value, PROVIDED
the actual native site supplies this two-event history. -/
theorem distinguished_rule_from_past (t : ScheduleClock.Phase) :
    rule 0 t = explicitRule (if pastTwo firstRead t = (some 5,none) then 4 else 1) false := by
  simp [rule,gateTable,zero_guard_from_past]

theorem own_table_reversed (c : Label) (t : ScheduleClock.Phase) :
    rule (labelPhase (reverseLabel c)) (-t) = rule (labelPhase c) t := by
  simp [rule,gateTable,own_phase_reverse]

theorem own_inverse_counterexample : ∀ c : Label,
    (rule (labelPhase c) (-labelPhase c))
      ((rule (labelPhase c) (labelPhase c)) (single false false)) ≠ single false false := by decide +kernel

/-- With the label held fixed, candidate b fails the existing inverse-paired
condition. Covariance of the label-transforming family is a different statement. -/
theorem own_rule_not_inverse_paired (c : Label) : ¬ InversePaired (rule (labelPhase c)) := by
  intro h
  exact own_inverse_counterexample c (h (labelPhase c) (single false false))

/-- In the chosen old packet adapter even a non-turning idle updates the
marker. Thus neither candidate is derived from strict idle identity alone. -/
theorem own_idle_not_identity : ∀ c : Label,
    firstRead 0 = none ∧ (rule (labelPhase c) 0) (single false false) ≠ single false false := by decide +kernel

end PMKAutomaton.ScheduleGates
