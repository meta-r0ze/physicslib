import PMKAutomaton.ClassicalLimit
import PMKAutomaton.RootClockCalibration
import PMKAutomaton.OddReferenceSource
import Mathlib.Data.Fintype.Option

/-!
# Counterexamples from retired receiver particle constructions

These theorems constrain node models and future comparisons. They do not
supply particle dynamics. The native amplitude walk needs no gate to make
a chirality turn. None of the counterexamples is a new physical premise.

Reader: independent phases cannot be read from phase-erased fields.
Collision: Boolean occupations do not identify labelled collision turns;
collision-only passing ports cannot bind a nonempty pattern on a line.
Density: equal radius-two neighbourhood multisets prevent a local density
from matching two different classical at-rest turn averages. ClockSample
keeps only the finite offset chart needed by this negative certificate.
CarrierDirections and SerialFrame: sector directions are not full roots,
and no fixed serial word covering them has the specified full covariance.
AffineClock: both t+site and t-site trials fail at rest.
StationaryReference: the certified rest vectors are exactly stationary.

These are restricted counterexamples, not obstructions to the amplitude
walk or to every future energy observable. The timed certificate uses a
supplied phase, and the density samples use supplied offsets. These are
mathematical test inputs, not physical clock or vacuum identifications.
-/
noncomputable section

namespace PMKAutomaton.NoGo
open PMKAutomaton.ClassicalLimit
theorem mirror43_not_robust (b : Bool) : ¬ MarkerRateRobust (explicitRule 0 b) mirror43 1 := by
  intro h
  have hp := h 0 0
  rw [Function.iterate_zero_apply,remove_mirror] at hp
  obtain ⟨t,_,_,hr⟩ := hp
  have hz : nativeReversals (explicitRule 0 b) clear43 t = 0 := cleared_reversals b 0 t
  rw [hz] at hr
  norm_num [average] at hr


end PMKAutomaton.NoGo

namespace PMKAutomaton.NoGo.Reader
open PMAction PMKAutomaton.ClockRing

/-- Equality of two supplied-phase guards, not a physical clock construction. -/
theorem supplied_reference_guard (s : ClockControlledRoot.State) :
    decide (s.2 ∈ ClassicalLimit.SingleGate.gates) = ClockedRootTrials.fire (true,false) s.2 :=
  ClassicalLimit.SingleGate.native_trial_guard s.2

/-- The existing clock advances the supplied local phase without changing its root. -/
theorem supplied_reference_advance (s : ClockControlledRoot.State) :
    ClockControlledRoot.clock s = (s.1,finRotate 43 s.2) := rfl

/-- Forgetting the independent phase loses even its zero test. -/
theorem no_phase_blind_reader {A : Type*} (a : A) :
    ¬ ∃ read : A → Bool, ∀ (t : Fin 43) (v : A),
      read v = ClockedRootTrials.fire (true,false) t := by
  rintro ⟨read,h⟩
  have h0 := h 0 a
  have h1 := h 1 a
  simp [ClockedRootTrials.fire] at h0 h1
  exact Bool.noConfusion (h0.symm.trans h1)

/-- This obstruction already holds on the occupied single-packet candidate
family, not just on arbitrary empty receiver fields. All its phases and marker
words are allowed by ClassicalLimit.SingleGate.unit_cycle. -/
theorem no_packet_reader :
    ¬ ∃ read : ClassicalLimit.OnePacket 43 → Bool,
      ∀ s : ClassicalLimit.Timed.Packet 43,
        read s.2 = ClockedRootTrials.fire (true,false) s.1 := by
  rintro ⟨read,h⟩
  exact no_phase_blind_reader (ClassicalLimit.SingleGate.initial false).2
    ⟨read,fun t p => h (t,p)⟩

/-- Stronger than a radius-one obstruction: the entire phase-erased receiver
snapshot cannot supply a zero reader on all existing receiver states. -/
theorem no_receiver_field_reader :
    ¬ ∃ read : RingReceiver.Fields 43 → Fin 43 → Bool,
      ∀ (s : RingReceiver.State 43) (x : Fin 43),
        read s.2 x = ClockedRootTrials.fire (true,false) s.1 := by
  rintro ⟨read,h⟩
  let fields : RingReceiver.Fields 43 :=
    ⟨(fun _ => (false,false)), ⟨(fun _ => false), (fun _ => (false,false))⟩⟩
  apply no_phase_blind_reader fields
  exact ⟨fun f => read f 0,fun t f => h (t,f) 0⟩

/-- Root position alone does not determine the independent temporal phase. -/
theorem no_position_reader :
    ¬ ∃ read : V → Bool, ∀ (s : ClockControlledRoot.State),
      read s.1 = ClockedRootTrials.fire (true,false) s.2 := by
  rintro ⟨read,h⟩
  exact no_phase_blind_reader (0 : V) ⟨read,fun t z => h (z,t)⟩

theorem advance_ne_phase : ∀ t : Fin 43, finRotate 43 t ≠ t := by decide +kernel

theorem retreat_ne_advance : ∀ t : Fin 43,
    (finRotate 43).symm t ≠ finRotate 43 t := by decide +kernel

/-- An initially synchronized spatial site and temporal phase cease to agree
on a backward leg. This applies to every backward tick root. -/
theorem backward_site_not_temporal_advance (z b : V) (hb : clockReading b = -1)
    (t : Fin 43) (ht : ClockSites.site z = t) :
    ClockSites.site (z+b) ≠ finRotate 43 t := by
  rw [ClockSites.site_add_backward b z hb,ht]
  exact retreat_ne_advance t

/-- The standalone clock cannot maintain phase = site: it does not move z. -/
theorem standalone_clock_not_site (z : V) :
    (ClockControlledRoot.clock (z,ClockSites.site z)).2 ≠
      ClockSites.site (ClockControlledRoot.clock (z,ClockSites.site z)).1 :=
  advance_ne_phase (ClockSites.site z)

end PMKAutomaton.NoGo.Reader

namespace PMKAutomaton.NoGo.Collision
open PMKAutomaton.ClassicalLimit

theorem double_ports : ∀ k b m,
    (explicitRule k b ((true,true),m)).1 = (true,true) := by decide +kernel

theorem double_variants_only_marker : ∀ k m,
    explicitRule k false ((true,true),m) = ((true,true),m) ∧
    explicitRule k true ((true,true),m) = ((true,true),!m) := by decide +kernel

abbrev Token := Bool
abbrev LabelledPorts := Option Token × Option Token
abbrev LabelledSite := LabelledPorts × Bool

def erase (s : LabelledSite) : Site := ((s.1.1.isSome,s.1.2.isSome),s.2)

/-- Both lifts conserve labels. Neither routing choice is selected by the Boolean rule. -/
def liftFunction (turn b : Bool) (s : LabelledSite) : LabelledSite :=
  if s.1.1.isSome && s.1.2.isSome then
    ((if turn then (s.1.2,s.1.1) else s.1),xor s.2 b)
  else if s.1.1.isSome || s.1.2.isSome then (s.1,!s.2) else s

theorem lifts_involutive : ∀ turn b, Function.Involutive (liftFunction turn b) := by
  unfold Function.Involutive
  decide +kernel

def lifted (turn b : Bool) : Equiv.Perm LabelledSite := (lifts_involutive turn b).toPerm _

theorem lifts_same_native_rule : ∀ turn b s,
    erase (lifted turn b s) = explicitRule 1 b (erase s) := by decide +kernel

def exampleAB : LabelledSite := ((some false,some true),false)

def side (p : LabelledPorts) (token : Token) : Bool := decide (p.2 = some token)

def namedTurns (input output : LabelledPorts) : ℕ :=
  ∑ token : Token, if side input token ≠ side output token then 1 else 0

theorem collision_lift_counts :
    namedTurns exampleAB.1 (lifted false false exampleAB).1 = 0 ∧
    namedTurns exampleAB.1 (lifted true false exampleAB).1 = 2 ∧
    erase (lifted false false exampleAB) = erase (lifted true false exampleAB) := by decide +kernel

/-- Thus the requested collision mass needs a labelled routing operation, not a guess of 0 or 2. -/
theorem no_native_collision_turn_readout :
    ¬ ∃ read : Site → Site → ℕ, ∀ turn,
      read (erase exampleAB) (erase (lifted turn false exampleAB)) =
        namedTurns exampleAB.1 (lifted turn false exampleAB).1 := by
  rintro ⟨read,h⟩
  have h0 := h false
  have h1 := h true
  rw [← collision_lift_counts.2.2] at h1
  rw [collision_lift_counts.1] at h0
  rw [collision_lift_counts.2.1] at h1
  omega

/-- Collision-only means no isolated packet is turned by a marker or phase fixture. -/
def SinglePass (f : Rule) : Prop := ∀ s, population s = 1 → (f s).1 = s.1

theorem single_pass_kinds : ∀ k b, SinglePass (explicitRule k b) ↔ k = 1 := by
  unfold SinglePass
  decide +kernel

theorem conserving_double (f : Rule) (h : Admissible f) (m : Bool) :
    (f ((true,true),m)).1 = (true,true) := by
  have hp := h.1 ((true,true),m)
  rcases he : f ((true,true),m) with ⟨⟨u,v⟩,a⟩
  cases u <;> cases v <;> simp_all [population]

theorem conserving_empty (f : Rule) (h : Admissible f) (m : Bool) :
    (f ((false,false),m)).1 = (false,false) := by
  have hp := h.1 ((false,false),m)
  rcases he : f ((false,false),m) with ⟨⟨u,v⟩,a⟩
  cases u <;> cases v <;> simp_all [population]

theorem collision_only_ports_identity (f : Rule) (h : Admissible f) (hs : SinglePass f) :
    ∀ s, (f s).1 = s.1 := by
  rintro ⟨⟨u,v⟩,m⟩
  cases u <;> cases v
  · exact conserving_empty f h m
  · exact hs _ rfl
  · exact hs _ rfl
  · exact conserving_double f h m

/-- This remains true phase by phase; writing collision markers does not bind the ports. -/
theorem collision_only_tick_ports (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f)
    (s : State n) : (fun x => (tick n f s x).1) = RingReceiver.arrivals (fun x => (s x).1) := by
  funext x
  change ((f (s ((finRotate n).symm x))).1.1,(f (s (finRotate n x))).1.2) = _
  rw [collision_only_ports_identity f h hs,collision_only_ports_identity f h hs]
  rfl

def forward (n : ℕ) (s : State n) : ℕ := ∑ x, if (s x).1.1 then 1 else 0
def backward (n : ℕ) (s : State n) : ℕ := ∑ x, if (s x).1.2 then 1 else 0
def current (n : ℕ) (s : State n) : ℤ := (forward n s : ℤ)-backward n s

theorem three_packet_current_nonzero (n : ℕ) (s : State n)
    (h : forward n s + backward n s = 3) : current n s ≠ 0 := by
  unfold current
  omega

theorem forward_conserved (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f) (s : State n) :
    forward n (tick n f s) = forward n s := by
  change (∑ x, if (f (s ((finRotate n).symm x))).1.1 then 1 else 0) = _
  simp_rw [collision_only_ports_identity f h hs]
  exact Equiv.sum_comp (finRotate n).symm (fun x => if (s x).1.1 then (1 : ℕ) else 0)

theorem backward_conserved (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f) (s : State n) :
    backward n (tick n f s) = backward n s := by
  change (∑ x, if (f (s (finRotate n x))).1.2 then 1 else 0) = _
  simp_rw [collision_only_ports_identity f h hs]
  exact Equiv.sum_comp (finRotate n) (fun x => if (s x).1.2 then (1 : ℕ) else 0)

theorem current_conserved (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f) (s : State n) :
    current n (tick n f s) = current n s := by
  simp only [current,forward_conserved n f h hs,backward_conserved n f h hs]

theorem current_iterate (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f) (s : State n) (t : ℕ) :
    current n ((tick n f)^[t] s) = current n s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',current_conserved n f h hs,ih]

def totalDisplacement (n : ℕ) (f : Rule) (s : State n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, current n ((tick n f)^[j] s)

theorem collision_only_displacement (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f)
    (s : State n) (t : ℕ) : totalDisplacement n f s t = (t : ℤ)*current n s := by
  unfold totalDisplacement
  simp_rw [current_iterate n f h hs]
  simp

theorem three_packets_not_at_rest (n : ℕ) (f : Rule) (h : Admissible f) (hs : SinglePass f)
    (s : State n) (t : ℕ) (ht : 0 < t) (hn : forward n s + backward n s = 3) :
    totalDisplacement n f s t ≠ 0 := by
  rw [collision_only_displacement n f h hs]
  apply mul_ne_zero
  · exact_mod_cast (Nat.ne_of_gt ht)
  · exact three_packet_current_nonzero n s hn

/-- A free stream cannot remain in any fixed finite interval of the infinite line. -/
theorem forward_escapes (x upper : ℤ) : ∃ t : ℕ, upper < x+t := by
  have h : upper-x ≤ ((upper-x).natAbs : ℤ) := Int.le_natAbs
  exact ⟨(upper-x).natAbs+1,by omega⟩

theorem backward_escapes (x lower : ℤ) : ∃ t : ℕ, x-t < lower := by
  have h : x-lower ≤ ((x-lower).natAbs : ℤ) := Int.le_natAbs
  exact ⟨(x-lower).natAbs+1,by omega⟩

/-- Uniform local rule on the infinite cover, with the same scatter-then-stream stencil. -/
def lineTick (f : Rule) (s : ℤ → Site) : ℤ → Site := fun x =>
  (((f (s (x-1))).1.1,(f (s (x+1))).1.2),(f (s x)).2)

/-- A universal proof device, not an external-controller proposal: it includes every
native phase schedule whose isolated occupied ports pass at every phase. -/
def lineRun (r : ℕ → Rule) (s : ℤ → Site) : ℕ → (ℤ → Site)
  | 0 => s
  | t+1 => lineTick (r t) (lineRun r s t)

theorem line_forward_travels (r : ℕ → Rule) (h : ∀ t, Admissible (r t))
    (hp : ∀ t, SinglePass (r t)) (s : ℤ → Site) (x : ℤ) (t : ℕ) :
    (lineRun r s t (x+t)).1.1 = (s x).1.1 := by
  induction t with
  | zero => simp [lineRun]
  | succ t ih =>
    change (r t (lineRun r s t (x+(t+1)-1))).1.1 = _
    rw [collision_only_ports_identity _ (h t) (hp t)]
    have he : x+((t : ℤ)+1)-1 = x+(t : ℤ) := by omega
    rw [he]
    exact ih

theorem line_backward_travels (r : ℕ → Rule) (h : ∀ t, Admissible (r t))
    (hp : ∀ t, SinglePass (r t)) (s : ℤ → Site) (x : ℤ) (t : ℕ) :
    (lineRun r s t (x-t)).1.2 = (s x).1.2 := by
  induction t with
  | zero => simp [lineRun]
  | succ t ih =>
    change (r t (lineRun r s t (x-(t+1)+1))).1.2 = _
    rw [collision_only_ports_identity _ (h t) (hp t)]
    have he : x-((t : ℤ)+1)+1 = x-(t : ℤ) := by omega
    rw [he]
    exact ih

def Confined (r : ℕ → Rule) (s : ℤ → Site) (lo hi : ℤ) : Prop :=
  ∀ t x, (x < lo ∨ hi < x) → (lineRun r s t x).1 = (false,false)

/-- No nonempty collision-only pattern is a localized bound state, even with
phase-dependent collisions or labels that leave the same Boolean occupation law. -/
theorem no_confined_single_pass (r : ℕ → Rule) (h : ∀ t, Admissible (r t))
    (hp : ∀ t, SinglePass (r t)) (s : ℤ → Site)
    (occupied : ∃ x, (s x).1.1 = true ∨ (s x).1.2 = true) (lo hi : ℤ) : ¬ Confined r s lo hi := by
  intro hc
  obtain ⟨x,hx | hx⟩ := occupied
  · obtain ⟨t,ht⟩ := forward_escapes x hi
    have hf := line_forward_travels r h hp s x t
    have he := congrArg Prod.fst (hc t (x+t) (Or.inr ht))
    rw [hf,hx] at he
    cases he
  · obtain ⟨t,ht⟩ := backward_escapes x lo
    have hf := line_backward_travels r h hp s x t
    have he := congrArg Prod.snd (hc t (x-t) (Or.inl ht))
    rw [hf,hx] at he
    cases he

/-- Passing is required only at the encountered singleton input, not off the orbit. -/
theorem port_identity_at (f : Rule) (h : Admissible f) (z : Site)
    (hp : population z = 1 → (f z).1 = z.1) : (f z).1 = z.1 := by
  rcases z with ⟨⟨u,v⟩,m⟩
  cases u <;> cases v
  · exact conserving_empty f h m
  · exact hp rfl
  · exact hp rfl
  · exact conserving_double f h m

/-- The candidate orbit, rather than the whole rule, has no isolated turns. -/
def CollisionOnlyAlong (r : ℕ → Rule) (s : ℤ → Site) : Prop :=
  ∀ t x, population (lineRun r s t x) = 1 →
    (r t (lineRun r s t x)).1 = (lineRun r s t x).1

theorem along_forward_travels (r : ℕ → Rule) (h : ∀ t, Admissible (r t))
    (s : ℤ → Site) (hp : CollisionOnlyAlong r s) (x : ℤ) (t : ℕ) :
    (lineRun r s t (x+t)).1.1 = (s x).1.1 := by
  induction t with
  | zero => simp [lineRun]
  | succ t ih =>
    change (r t (lineRun r s t (x+(t+1)-1))).1.1 = _
    rw [port_identity_at _ (h t) _ (hp t _)]
    have he : x+((t : ℤ)+1)-1 = x+(t : ℤ) := by omega
    rw [he]
    exact ih

theorem along_backward_travels (r : ℕ → Rule) (h : ∀ t, Admissible (r t))
    (s : ℤ → Site) (hp : CollisionOnlyAlong r s) (x : ℤ) (t : ℕ) :
    (lineRun r s t (x-t)).1.2 = (s x).1.2 := by
  induction t with
  | zero => simp [lineRun]
  | succ t ih =>
    change (r t (lineRun r s t (x-(t+1)+1))).1.2 = _
    rw [port_identity_at _ (h t) _ (hp t _)]
    have he : x-((t : ℤ)+1)+1 = x-(t : ℤ) := by omega
    rw [he]
    exact ih

/-- Covers any candidate orbit whose only possible turns occur at collisions,
even if its rule would turn isolated packets at unvisited inputs. -/
theorem no_confined_collision_only (r : ℕ → Rule) (h : ∀ t, Admissible (r t))
    (s : ℤ → Site) (hp : CollisionOnlyAlong r s)
    (occupied : ∃ x, (s x).1.1 = true ∨ (s x).1.2 = true) (lo hi : ℤ) : ¬ Confined r s lo hi := by
  intro hc
  obtain ⟨x,hx | hx⟩ := occupied
  · obtain ⟨t,ht⟩ := forward_escapes x hi
    have hf := along_forward_travels r h s hp x t
    have he := congrArg Prod.fst (hc t (x+t) (Or.inr ht))
    rw [hf,hx] at he
    cases he
  · obtain ⟨t,ht⟩ := backward_escapes x lo
    have hf := along_backward_travels r h s hp x t
    have he := congrArg Prod.snd (hc t (x-t) (Or.inl ht))
    rw [hf,hx] at he
    cases he

end PMKAutomaton.NoGo.Collision

namespace PMKAutomaton.NoGo.Density
open PMKAutomaton.ClassicalLimit

def trapped (gap : Fin 43) : OnePacket 43 :=
  ((4,false),fun x => decide (x = 0 ∨ x = gap))

def neighbourhood {A : Type*} (s : Fin 43 → A) (x : Fin 43) : Fin 5 → A :=
  fun j => s (x + ⟨j.val,by omega⟩)

def words {A : Type*} (s : Fin 43 → A) : Multiset (Fin 5 → A) :=
  (Finset.univ : Finset (Fin 43)).val.map (neighbourhood s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem equal_neighbourhood_multisets : words (embed (trapped 12)) = words (embed (trapped 20)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trapped_returns : ∀ b,
    (packetStep (explicitRule 0 b))^[24] (trapped 12) = trapped 12 ∧
      nativeReversals (explicitRule 0 b) (trapped 12) 24 = 2 ∧
      displacement (explicitRule 0 b) (trapped 12) 24 = 0 ∧
    (packetStep (explicitRule 0 b))^[40] (trapped 20) = trapped 20 ∧
      nativeReversals (explicitRule 0 b) (trapped 20) 40 = 2 ∧
      displacement (explicitRule 0 b) (trapped 20) 40 = 0 := by decide +kernel

def densitySum {A : Type*} (density : (Fin 5 → A) → ℚ) (s : Fin 43 → A) : ℚ :=
  ∑ x, density (neighbourhood s x)

theorem all_density_sums_equal (density : (Fin 5 → Site) → ℚ) :
    densitySum density (embed (trapped 12)) = densitySum density (embed (trapped 20)) := by
  have h := congrArg (fun m : Multiset (Fin 5 → Site) => (m.map density).sum) equal_neighbourhood_multisets
  simpa [words,Multiset.map_map,densitySum,Finset.sum] using h

/-- Applies only if both at-rest joint patterns must have energy equal to
reversal average. It is not an unconditional no-energy theorem. -/
theorem no_joint_turn_normalization :
    ¬ ∃ density : (Fin 5 → Site) → ℚ,
      densitySum density (embed (trapped 12)) = 43/12 ∧
      densitySum density (embed (trapped 20)) = 43/20 := by
  rintro ⟨density,h12,h20⟩
  have he := all_density_sums_equal density
  rw [h12,h20] at he
  norm_num at he

end PMKAutomaton.NoGo.Density





namespace PMKAutomaton.NoGo.ClockSample
open PMKAutomaton.ClassicalLimit
/-! A finite counterexample chart. It carries supplied offsets only to state
an impossibility result. It is not an admitted background or a clock rule
for particles. The chart and samples are the former comparison values. -/
def chartStep {n : ℕ} (offset : (Fin n → Fin 43)) (s : ClassicalLimit.Timed.Packet n) : ClassicalLimit.Timed.Packet n :=
  let x := s.2.1.1
  let d := xor s.2.1.2 (decide (s.1+offset x = 0))
  (finRotate 43 s.1,((move x d,d),fun y => if y = x then !s.2.2 x else s.2.2 y))

def chartTurns {n : ℕ} (offset : (Fin n → Fin 43)) (s : ClassicalLimit.Timed.Packet n) (t : ℕ) :=
  reversals (chartStep offset) (fun s => s.2.1.2) s t

def chartDrift {n : ℕ} (offset : (Fin n → Fin 43)) (s : ClassicalLimit.Timed.Packet n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if ((chartStep offset)^[j+1] s).2.1.2 then -1 else 1


def oneError : Fin 43 → Fin 43 := fun x => if x = 0 then 1 else 0
end PMKAutomaton.NoGo.ClockSample


namespace PMKAutomaton.NoGo.Density
open PMKAutomaton.ClassicalLimit

def packet (x : Fin 43) : ClassicalLimit.Timed.Packet 43 := (5,((x,false),fun _ => false))

def sample (x : Fin 43) : ((Fin 43 → Fin 43) × OnePacket 43) :=
  (fun y => 5 + NoGo.ClockSample.oneError y,(packet x).2)

def snapshot (s : ((Fin 43 → Fin 43) × OnePacket 43)) : Fin 43 → Fin 43 × Site :=
  fun x => (s.1 x,embed s.2 x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem equal_joint_neighbourhoods : words (snapshot (sample 6)) = words (snapshot (sample 10)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sample_returns :
    (NoGo.ClockSample.chartStep NoGo.ClockSample.oneError)^[172] (packet 6) = packet 6 ∧
      NoGo.ClockSample.chartTurns NoGo.ClockSample.oneError (packet 6) 172 = 6 ∧
      NoGo.ClockSample.chartDrift NoGo.ClockSample.oneError (packet 6) 172 = 0 ∧
    (NoGo.ClockSample.chartStep NoGo.ClockSample.oneError)^[86] (packet 10) = packet 10 ∧
      NoGo.ClockSample.chartTurns NoGo.ClockSample.oneError (packet 10) 86 = 2 ∧
      NoGo.ClockSample.chartDrift NoGo.ClockSample.oneError (packet 10) 86 = 0 := by decide +kernel

theorem joint_density_sums_equal (density : (Fin 5 → (Fin 43 × Site)) → ℚ) :
    densitySum density (snapshot (sample 6)) = densitySum density (snapshot (sample 10)) := by
  have h := congrArg (fun m : Multiset (Fin 5 → (Fin 43 × Site)) => (m.map density).sum) equal_joint_neighbourhoods
  simpa [words,Multiset.map_map,densitySum,Finset.sum] using h

theorem no_joint_at_rest_normalization :
    ¬ ∃ density : (Fin 5 → (Fin 43 × Site)) → ℚ,
      densitySum density (snapshot (sample 6)) = 3/2 ∧
      densitySum density (snapshot (sample 10)) = 1 := by
  rintro ⟨density,h6,h10⟩
  have he := joint_density_sums_equal density
  rw [h6,h10] at he
  norm_num at he


end PMKAutomaton.NoGo.Density

namespace PMKAutomaton.NoGo.CarrierDirections
open Matrix PMSubstrate.Channels PMSubstrate.Lattices
open PMKAutomaton.ClockRing PMKAutomaton.ClockSymmetry

/-- Four times the aligned ambient coordinates of y/2 in one D4 factor.
This solves d4Basis * coefficients = y/2 before embedding the factor. -/
def fourVector (sector : Bool) (y : Fin 4 → ℤ) : V :=
  let offset := if sector then 4 else 0
  fun i =>
    2*y 0 * PMSubstrate.Channels.sectorBasis i ⟨offset,by cases sector <;> decide⟩ +
    2*(y 0+y 1) * PMSubstrate.Channels.sectorBasis i ⟨offset+1,by cases sector <;> decide⟩ +
    (y 0+y 1+y 2-y 3) * PMSubstrate.Channels.sectorBasis i ⟨offset+2,by cases sector <;> decide⟩ +
    (y 0+y 1+y 2+y 3) * PMSubstrate.Channels.sectorBasis i ⟨offset+3,by cases sector <;> decide⟩

def ambientDirection (sector : Bool) (y : Fin 4 → ℤ) : Fin 8 → ℚ :=
  fun i => (fourVector sector y i : ℚ)/4

def weights (sector : Bool) (c : Fin 3) : Finset V :=
  (Finset.univ.filter fun k : Fin 4 → Fin 5 =>
    glueClass (boxVec k) = c.val+1 ∧ norm4 (boxVec k) = 4).image
      (fun k => fourVector sector (boxVec k))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_counts : ∀ b c, (weights b c).card = 8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_norms : ∀ b c, ∀ v ∈ weights b c, pairing v v = 16 := by decide +kernel

/-- Integral E8 has even norms; division by four cannot produce an E8 vector. -/
theorem no_integral_direction (b : Bool) (c : Fin 3) (v : V) (hv : v ∈ weights b c) :
    ¬ ∃ z : V, v = (4 : ℤ) • z := by
  rintro ⟨z,rfl⟩
  have hn := weight_norms b c _ hv
  have hscale : pairing ((4 : ℤ) • z) ((4 : ℤ) • z) = 16 * pairing z z := by
    rw [ClockTickWeights.pair_smul_left]
    unfold pairing
    rw [Matrix.mulVec_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  obtain ⟨k,hk⟩ := even_norm z
  rw [hscale,hk] at hn
  omega

/-- Norm in the rational extension of the existing E8 Gram model. -/
def rationalNorm (x : Fin 8 → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * (PMSubstrate.Lattices.gram i j : ℚ) * x j

theorem rational_four_norm (v : V) :
    rationalNorm (fun i => (v i : ℚ)/4) = (pairing v v : ℚ)/16 := by
  simp [rationalNorm,pairing,dotProduct,mulVec,Fin.sum_univ_succ]
  ring

theorem ambient_norm_one (b : Bool) (c : Fin 3) (v : V) (hv : v ∈ weights b c) :
    rationalNorm (fun i => (v i : ℚ)/4) = 1 := by
  rw [rational_four_norm,weight_norms b c v hv]
  norm_num

theorem ambient_not_integral (b : Bool) (c : Fin 3) (v : V) (hv : v ∈ weights b c) :
    ¬ ∃ z : V, ∀ i, (v i : ℚ)/4 = (z i : ℚ) := by
  rintro ⟨z,hz⟩
  apply no_integral_direction b c v hv
  refine ⟨z,?_⟩
  funext i
  change v i = 4 * z i
  have hi := (div_eq_iff (show (4 : ℚ) ≠ 0 by norm_num)).mp (hz i)
  exact_mod_cast (by linarith : (v i : ℚ) = 4 * (z i : ℚ))

/-- Every completion is a FULL existing norm-two E8 root with this projection.
The factor four is the same rational-coordinate convention as fourVector. -/
def rootCompletions (sector : Bool) (v : V) : List V :=
  rootList.filter fun r =>
    (2 : ℤ) • (if sector then (2 : ℤ) • r - sectorProjection r else sectorProjection r) = v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_root_completions : ∀ b c, ∀ v ∈ weights b c,
    (rootCompletions b v).length = 8 := by decide +kernel

/-- No input/output class is fixed here; this records every possible choice. -/
def selected (excludedS excludedI : Fin 3) : Finset V :=
  ((Finset.univ.erase excludedS).biUnion (weights false)) ∪
  ((Finset.univ.erase excludedI).biUnion (weights true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem selected_count : ∀ a b, (selected a b).card = 32 := by decide +kernel

/-- Class indices here are zero-based: 0=vector, 1=spinor, 2=cospinor. -/
def classSwap (sector : Bool) : Equiv.Perm (Fin 3) :=
  if sector then Equiv.swap 0 1 else Equiv.swap 0 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inner_generator_classes : ∀ (g : Fin 6) b c,
    (weights b c).image (generatorWeyl ⟨g.val,by omega⟩).val = weights b c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem glued_generator_classes : ∀ b c,
    (weights b c).image swapWeyl.val = weights b (classSwap b c) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem negation_classes : ∀ b c,
    (weights b c).image (fun v => -v) = weights b c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disjoint_classes : ∀ b c d, c ≠ d → Disjoint (weights b c) (weights b d) := by decide +kernel

/-- In the existing central time reversal input cannot become a DISTINCT
output class. This refutes a universal input/output-swap identification. -/
theorem reversal_does_not_exchange_classes (b : Bool) (c d : Fin 3) (hcd : c ≠ d) :
    (weights b c).image reversingWeyl.val ≠ weights b d := by
  have hr : (reversingWeyl.val : V → V) = fun v => -v := funext reversing_neg
  rw [hr,negation_classes]
  intro he
  have hd := disjoint_classes b c d hcd
  rw [he] at hd
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (weights b d).card by rw [weight_counts]; decide)
  exact Finset.disjoint_left.mp hd hv hv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generator_stable_selection : ∀ a b,
    (∀ g : Fin 7, (selected a b).image (generatorWeyl g).val = selected a b) ↔
      a = 1 ∧ b = 2 := by decide +kernel

def stableDirections : Finset V := selected 1 2

theorem stable_count : stableDirections.card = 32 := selected_count 1 2

theorem word_stable (word : List (Fin 7)) :
    stableDirections.image (wordElement word).val.val = stableDirections := by
  induction word with
  | nil => simp [wordElement]
  | cons g rest ih =>
    change stableDirections.image ((generatorWeyl g).val ∘ (wordElement rest).val.val) = _
    rw [← Finset.image_image,ih]
    exact (generator_stable_selection 1 2).mpr ⟨rfl,rfl⟩ g

theorem positive_stable (w : Gplus) :
    stableDirections.image w.val.val = stableDirections := by
  obtain ⟨word,rfl⟩ := positive_generators_exhaustive w
  exact word_stable word

/-- Exact selection under the full positive group, not just the generators. -/
theorem positive_selection_iff (a b : Fin 3) :
    (∀ w : Gplus, (selected a b).image w.val.val = selected a b) ↔ a = 1 ∧ b = 2 := by
  constructor
  · intro h
    exact (generator_stable_selection a b).mp (fun g => h (positiveGenerator g))
  · rintro ⟨rfl,rfl⟩; exact positive_stable

theorem line_stable (w : Gpm) :
    stableDirections.image w.val.val = stableDirections := by
  obtain ⟨b,word,hw⟩ := line_generators_exhaustive w
  rw [hw]
  cases b with
  | false => exact word_stable word
  | true =>
    change stableDirections.image (reversingWeyl.val ∘ (wordElement word).val.val) = _
    rw [← Finset.image_image,word_stable]
    have hr : (reversingWeyl.val : V → V) = fun v => -v := funext reversing_neg
    rw [hr]
    decide +kernel

/-- A numbering exists by cardinality; this does not select a physical order. -/
theorem slot_numbering_exists : Nonempty (Fin 32 ≃ {v // v ∈ stableDirections}) := by
  have hc : Fintype.card {v // v ∈ stableDirections} = 32 := by simpa using stable_count
  exact ⟨(Fintype.equivFinOfCardEq hc).symm⟩

/-- One nontrivial generator fixes BOTH clock-plane vectors, so fixes phase. -/
theorem silent_generator :
    (generatorWeyl 0).val PMSubstrate.ClockPlane.cu = PMSubstrate.ClockPlane.cu ∧
    (generatorWeyl 0).val PMSubstrate.ClockPlane.cv = PMSubstrate.ClockPlane.cv := by decide +kernel

theorem silent_generator_phase (z : V) :
    ClockSites.site ((generatorWeyl 0).val z) = ClockSites.site z := by
  apply congrArg toFin
  change clockReading (PMAction.SubstrateWeylRoots.reflectIn (generatorRootVectors 0) z) = _
  apply ClockTickWeights.clockReading_reflect
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem silent_generator_moves_slot :
    ∃ v ∈ stableDirections, (generatorWeyl 0).val v ≠ v := by decide +kernel

end PMKAutomaton.NoGo.CarrierDirections

namespace PMKAutomaton.NoGo.SerialFrame
open PMKAutomaton.ClockRing PMKAutomaton.ClockSymmetry
open PMKAutomaton.NoGo.CarrierDirections

structure Frame where
  carrier : Fin 32 → V
  carrier_injective : Function.Injective carrier
  phase : Fin 32 → Fin 43
  phase_injective : Function.Injective phase

/-- Act on exactly this carrier's one polled phase. -/
def Acts (f : Frame) (c : V) (t : Fin 43) : Prop :=
  ∃ i, f.carrier i = c ∧ f.phase i = t

instance (f : Frame) (c : V) (t : Fin 43) : Decidable (Acts f c t) :=
  inferInstanceAs (Decidable (∃ i, f.carrier i = c ∧ f.phase i = t))

theorem distinct_carriers_serial (f : Frame) (c d : V) (t : Fin 43)
    (hc : Acts f c t) (hd : Acts f d t) : c = d := by
  obtain ⟨i,hi,ht⟩ := hc
  obtain ⟨j,hj,hu⟩ := hd
  have he := f.phase_injective (ht.trans hu.symm)
  subst j
  exact hi.symm.trans hj

theorem different_carriers_not_simultaneous (f : Frame) (c d : V) (h : c ≠ d) (t : Fin 43) :
    ¬ (Acts f c t ∧ Acts f d t) := fun he => h (distinct_carriers_serial f c d t he.1 he.2)

/-- Covers the actual sector-direction set, independently of a numbering. -/
def Covers (f : Frame) : Prop := ∀ v ∈ stableDirections, ∃ i, f.carrier i = v

/-- Covariance of a FIXED serialized word, with a specified phase action. -/
def Covariant (f : Frame) (w : Weyl) (sigma : Equiv.Perm (Fin 43)) : Prop :=
  ∀ i, ∃ j, f.carrier j = w.val (f.carrier i) ∧ f.phase j = sigma (f.phase i)

theorem identity_phase_fixes_slots (f : Frame) (w : Weyl) (h : Covariant f w 1) :
    ∀ i, w.val (f.carrier i) = f.carrier i := by
  intro i
  obtain ⟨j,hj,hp⟩ := h i
  have he : j = i := f.phase_injective hp
  subst j
  exact hj.symm

/-- This generator belongs to Gplus AND descends to identity on phase.
No slot order or idle placement repairs a fixed-word covariance failure. -/
theorem no_fixed_equivariant_frame (f : Frame) (hc : Covers f) :
    ¬ Covariant f (generatorWeyl 0) 1 := by
  intro h
  obtain ⟨v,hv,hm⟩ := silent_generator_moves_slot
  obtain ⟨i,hi⟩ := hc v hv
  exact hm (hi ▸ identity_phase_fixes_slots f (generatorWeyl 0) h i)

def invariantFrames : Set Frame :=
  {f | Covers f ∧ Covariant f (generatorWeyl 0) 1}

theorem invariant_frames_empty : invariantFrames = ∅ := by
  ext f
  simp only [invariantFrames,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
  rintro ⟨hc,hs⟩
  exact no_fixed_equivariant_frame f hc hs

theorem invariant_frames_count : invariantFrames.ncard = 0 := by
  rw [invariant_frames_empty,Set.ncard_empty]

end PMKAutomaton.NoGo.SerialFrame

namespace PMKAutomaton.NoGo.AffineClock
open PMKAutomaton.ClassicalLimit PMKAutomaton.ClockRing
abbrev Compact := Fin 43 × (Fin 43 × Bool)

def offset (reversed : Bool) (x : Fin 43) : Fin 43 := if reversed then -x else x

def phase (reversed : Bool) (s : Compact) : Fin 43 := s.1 + offset reversed s.2.1

def compactStep (reversed : Bool) (s : Compact) : Compact :=
  let d := xor s.2.2 (decide (phase reversed s = 0))
  (finRotate 43 s.1,(move s.2.1 d,d))

def project (s : ClassicalLimit.Timed.Packet 43) : Compact := (s.1,s.2.1)

theorem project_step (o : Bool) (s : ClassicalLimit.Timed.Packet 43) :
    project (NoGo.ClockSample.chartStep (offset o) s) = compactStep o (project s) := rfl

theorem project_iterate (o : Bool) (s : ClassicalLimit.Timed.Packet 43) (t : ℕ) :
    project ((NoGo.ClockSample.chartStep (offset o))^[t] s) = (compactStep o)^[t] (project s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',project_step,ih,Function.iterate_succ_apply']

def active (o : Bool) (s : Compact) : Bool := !(xor s.2.2 o) || decide (phase o s = 0)
def numerator (o : Bool) (s : Compact) : ℤ := if active o s then 21 else -22
def sign (o : Bool) : ℤ := if o then -1 else 1

def potential (o : Bool) (s : Compact) : ℤ :=
  if xor s.2.2 o then (if phase o s = 0 then -43 else 0)
  else if phase o s = 0 then 0 else (((22 * phase o s : Fin 43).val : ℤ)-43)

def velocity (s : Compact) : ℤ := if s.2.2 then -1 else 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem local_balance : ∀ (o : Bool) (s : Compact),
    numerator o (compactStep o s) = numerator o s ∧
      22*(sign o*velocity (compactStep o s)) =
        numerator o s + potential o (compactStep o s)-potential o s ∧
      numerator o s ≠ 0 := by decide +kernel

theorem numerator_iterate (o : Bool) (s : Compact) (t : ℕ) :
    numerator o ((compactStep o)^[t] s) = numerator o s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',(local_balance o _).1,ih]

def drift (o : Bool) (s : Compact) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, velocity ((compactStep o)^[j+1] s)

theorem drift_balance (o : Bool) (s : Compact) (t : ℕ) :
    22*(sign o*drift o s t) = (t : ℤ)*numerator o s +
      potential o ((compactStep o)^[t] s)-potential o s := by
  induction t with
  | zero => simp [drift]
  | succ t ih =>
    have hv := (local_balance o ((compactStep o)^[t] s)).2.1
    rw [numerator_iterate] at hv
    have hs : drift o s (t+1) = drift o s t + velocity ((compactStep o)^[t+1] s) := by
      simp only [drift,Finset.sum_range_succ]
    rw [hs,Function.iterate_succ_apply']
    calc
      22*(sign o*(drift o s t + velocity (compactStep o ((compactStep o)^[t] s)))) =
          22*(sign o*drift o s t) + 22*(sign o*velocity (compactStep o ((compactStep o)^[t] s))) := by ring
      _ = (t : ℤ)*numerator o s + potential o ((compactStep o)^[t] s)-potential o s +
          (numerator o s + potential o (compactStep o ((compactStep o)^[t] s))-potential o ((compactStep o)^[t] s)) := by rw [ih,hv]
      _ = _ := by push_cast; ring

theorem native_drift (o : Bool) (s : ClassicalLimit.Timed.Packet 43) (t : ℕ) :
    NoGo.ClockSample.chartDrift (offset o) s t = drift o (project s) t := by
  unfold NoGo.ClockSample.chartDrift drift
  apply Finset.sum_congr rfl
  intro j _
  change velocity (project ((NoGo.ClockSample.chartStep (offset o))^[j+1] s)) = _
  rw [project_iterate]

/-- No at-rest full-state cycle, for either geometric sign and any marker word. -/
theorem no_at_rest_return (o : Bool) (s : ClassicalLimit.Timed.Packet 43) (t : ℕ) (ht : 0 < t)
    (hc : (NoGo.ClockSample.chartStep (offset o))^[t] s = s) :
    NoGo.ClockSample.chartDrift (offset o) s t ≠ 0 := by
  rw [native_drift]
  intro hd
  have hp := congrArg project hc
  rw [project_iterate] at hp
  have hb := drift_balance o (project s) t
  rw [hp,hd] at hb
  have hn := (local_balance o (project s)).2.2
  have hprod : (t : ℤ)*numerator o (project s) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt ht)) hn
  apply hprod
  linarith

def latticePhase (z : V) (t : Fin 43) : Fin 43 := t + ClockSites.site z

theorem phase_forward (z f : V) (hf : clockReading f = 1) (t : Fin 43) :
    latticePhase (z+f) (finRotate 43 t) = latticePhase z t + 2 := by
  rw [latticePhase,ClockSites.site_add_forward f z hf]
  exact (by decide +kernel : ∀ a b : Fin 43,
    finRotate 43 a + finRotate 43 b = a+b+2) t (ClockSites.site z)

theorem phase_backward (z b : V) (hb : clockReading b = -1) (t : Fin 43) :
    latticePhase (z+b) (finRotate 43 t) = latticePhase z t := by
  rw [latticePhase,ClockSites.site_add_backward b z hb]
  exact (by decide +kernel : ∀ a b : Fin 43,
    finRotate 43 a + (finRotate 43).symm b = a+b) t (ClockSites.site z)

end PMKAutomaton.NoGo.AffineClock

namespace PMKAutomaton.NoGo.StationaryReference
open Matrix PMAction
open scoped Matrix.Norms.Operator

/-- Kernel states are fixed exactly by the Hamiltonian exponential. -/
theorem exponential_fixes_kernel {A : Type*} [Fintype A] [DecidableEq A]
    (H : Matrix A A ℂ) (v : A → ℂ) (h : H *ᵥ v = 0) (z : ℂ) :
    NormedSpace.exp (z • H) *ᵥ v = v := by
  let E : Matrix A Unit ℂ := fun i _ => v i
  have he : H * E = E * (0 : Matrix Unit Unit ℂ) := by
    ext i j
    rw [Matrix.mul_zero]
    change (H *ᵥ v) i = 0
    exact congrFun h i
  have hx := RectangularEvolution.scaled H (0 : Matrix Unit Unit ℂ) E he z
  have hy : NormedSpace.exp (z • H) * E = E := by simpa using hx
  funext i
  exact congrArg (fun M => M i ()) hy

theorem rest_evolution_fixed (c : Fin 3) (wall record : Bool) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1/2) (z : ℂ) :
    NormedSpace.exp (z • NativeSector.nativeHamiltonian c p 0 0) *ᵥ
      OddReferenceSource.restMode c wall record = OddReferenceSource.restMode c wall record :=
  exponential_fixes_kernel _ _ (OddReferenceSource.rest_stationary c wall record p hp hp') z

/-- This includes a time-independent reader of any one coordinate of the mode. -/
theorem no_rest_phase_reader (c : Fin 3) (wall record : Bool) :
    ¬ ∃ read : (CarrierVacuumSector.Labels c → ℂ) → Bool,
      ∀ t : Fin 43, read (OddReferenceSource.restMode c wall record) =
        ClockedRootTrials.fire (true,false) t := by
  rintro ⟨read,h⟩
  have h0 := h 0
  have h1 := h 1
  simp [ClockedRootTrials.fire] at h0 h1
  exact Bool.noConfusion (h0.symm.trans h1)

/-- The existing finite-reference tick fixes the full field, hence each site. -/
theorem reference_tick_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (o : X) (e : Equiv.Perm X) (r : Fin 2 → ℂ) :
    RootCarrierWalk.update o e *ᵥ NativeReferenceBackground.referenceField r =
      NativeReferenceBackground.referenceField (X := X) r :=
  NativeReferenceBackground.referenceField_fixed o e r

/-- Homogeneous native field with the certified coordinate rest seed. -/
def restField (c : Fin 3) (n : ℕ) (wall record : Bool) :
    NativeSplit.Lat n × CarrierVacuumSector.Labels c → ℂ :=
  NativeSplit.emb c *ᵥ (fun q => OddReferenceSource.wallCoordinate wall record q.2)

/-- Each site's native amplitudes are precisely the original rest mode. -/
theorem restField_at (c : Fin 3) (n : ℕ) (wall record : Bool)
    (x : NativeSplit.Lat n) (i : CarrierVacuumSector.Labels c) :
    restField c n wall record (x,i) = OddReferenceSource.restMode c wall record i := by
  simp only [restField,NativeSplit.emb,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single x]
  · simp [OddReferenceSource.restMode,Matrix.mulVec,dotProduct]
  · intro y _ hy; simp [Matrix.one_apply,hy,Ne.symm hy]
  · simp

/-- Exact discrete split-tick stationarity within the upstream theorem's
uniform small-tick interval. No claim about its separate scheduling microsteps. -/
theorem split_rest_fixed (c : Fin 3) (p : ℝ) (hp : 0 < p) (hp' : p < 1/2)
    (wall record : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ τ : ℝ, τ ≠ 0 → |τ| < δ →
      NativeSplit.updateN c p (SplitUpdate.axisShift (n+1)) τ *ᵥ restField c n wall record =
        restField c n wall record := by
  obtain ⟨δ,hδ,h⟩ := NativeSplit.stationary_iff (c := c) hp hp'
  refine ⟨δ,hδ,fun n τ hτ ht => ?_⟩
  have hr : (NativeSplit.emb c)ᴴ *ᵥ restField c n wall record =
      (fun q => OddReferenceSource.wallCoordinate wall record q.2) := by
    unfold restField
    rw [Matrix.mulVec_mulVec,NativeSplit.emb_isometry,Matrix.one_mulVec]
  have ho : NativeSplit.Odd n (restField c n wall record) := by
    unfold NativeSplit.Odd
    rw [hr]
    rfl
  apply (h n τ hτ ht _ ho).mpr
  refine ⟨OddReferenceSource.wallCoordinate wall record,?_,hr⟩
  change ConcreteFermion.hamiltonian 0 0 *ᵥ _ = 0
  rw [ConcreteFermion.kernel_coordinates]
  cases wall <;> cases record <;>
    norm_num [OddReferenceSource.wallCoordinate,OddReferenceSource.axis,Pi.single_apply]

end PMKAutomaton.NoGo.StationaryReference
