import PMKAutomaton.SiteClockReading

/-!
# Packet motion with stored receiver-site clock readings

The local gate reads its own site's stored clock. Each clock advances by the
existing law. Uniform fields reproduce the checked recurring at-rest packet
for both directions and every marker word.

The offset chart describes that autonomous state without external requests.
A one-site clock change can produce a recurring moving packet with zero turns,
or a six-turn / 172-tick at-rest pattern. These examples compare different
joint invariant sectors (JointInvariants.single_phase_change_not_preserving).
They do not establish a native transition that changes a conserved quantity.
Marker changes alone leave the uniform packet's rate unchanged. Native finite
ring return does not prove infinite-cover field return or physical identity.
-/
noncomputable section
namespace PMKAutomaton.SiteClockPacket
open PMKAutomaton.AutonomousRing
abbrev State (n : ℕ) := SiteClockReading.Field (Fin n) × OnePacket n
abbrev Native (n : ℕ) := SiteClockReading.Field (Fin n) × AutonomousRing.State n

def localScatter {n : ℕ} (e : SiteClockReading.Field (Fin n)) : Equiv.Perm (AutonomousRing.State n) :=
  Equiv.piCongrRight fun x => ClockGatedCycle.rule (e x)

def tick (n : ℕ) : Equiv.Perm (Native n) :=
  (Equiv.prodCongrRight fun e => (localScatter e).trans (stream n)).trans
    (Equiv.prodCongr (SiteClockReading.advance (Fin n)) (Equiv.refl _))

def step {n : ℕ} (s : State n) : State n :=
  let x := s.2.1.1
  let d := xor s.2.1.2 (decide (s.1 x = 0))
  (SiteClockReading.advance (Fin n) s.1,((move x d,d),fun y => if y = x then !s.2.2 x else s.2.2 y))

def embed {n : ℕ} (s : State n) : Native n := (s.1,AutonomousRing.embed s.2)

theorem local_scatter_embed {n : ℕ} (e : SiteClockReading.Field (Fin n)) (p : OnePacket n) :
    localScatter e (AutonomousRing.embed p) = AutonomousRing.embed
      ((p.1.1,xor p.1.2 (decide (e p.1.1 = 0))),
        fun y => if y = p.1.1 then !p.2 p.1.1 else p.2 y) := by
  funext x
  by_cases hx : x = p.1.1
  · subst x
    change ClockGatedCycle.rule (e p.1.1) (AutonomousRing.embed p p.1.1) = _
    simpa [AutonomousRing.embed,single,ClockGatedCycle.gates,ClockGatedCycle.rule] using
      PhaseTimedRing.gate_single_output ClockGatedCycle.gates (e p.1.1) p.1.2 (p.2 p.1.1)
  · change ClockGatedCycle.rule (e x) (AutonomousRing.embed p x) = _
    simpa [AutonomousRing.embed,hx] using
      empty_fixed (ClockGatedCycle.rule (e x)) (ClockGatedCycle.rule_admissible (e x)) (p.2 x)

theorem realizes_tick {n : ℕ} (s : State n) : tick n (embed s) = embed (step s) := by
  apply Prod.ext
  · rfl
  · change stream n (localScatter s.1 (AutonomousRing.embed s.2)) = _
    rw [local_scatter_embed,stream_embed]
    rfl

/-- In the absence of a packet the candidate per-site clock reading still ticks locally. -/
theorem empty_tick {n : ℕ} (e : SiteClockReading.Field (Fin n)) :
    tick n (e,fun _ => vacuum) = (SiteClockReading.advance (Fin n) e,fun _ => vacuum) := by
  have hs : localScatter e (fun _ => vacuum) = fun _ => vacuum := by
    funext x
    exact (ClockGatedCycle.rule_admissible (e x)).2.1
  change (_,stream n (localScatter e (fun _ => vacuum))) = _
  rw [hs]
  rfl

def fromUniform {n : ℕ} (s : PhaseTimedRing.Packet n) : State n := (SiteClockReading.uniform s.1,s.2)

theorem uniform_step {n : ℕ} (s : PhaseTimedRing.Packet n) :
    step (fromUniform s) = fromUniform (PhaseTimedRing.packetStep ClockGatedCycle.rule s) := by
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  rw [show ClockGatedCycle.rule = PhaseTimedRing.gateTable ClockGatedCycle.gates from rfl,
    PhaseTimedRing.gate_packet_formula]
  simp [step,fromUniform,SiteClockReading.uniform_advance,SiteClockReading.uniform,ClockGatedCycle.gates]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem uniform_iterate {n : ℕ} (s : PhaseTimedRing.Packet n) (t : ℕ) :
    step^[t] (fromUniform s) = fromUniform ((PhaseTimedRing.packetStep ClockGatedCycle.rule)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,uniform_step,Function.iterate_succ_apply']

def turns {n : ℕ} (s : State n) (t : ℕ) := reversals step (fun s => s.2.1.2) s t

def drift {n : ℕ} (s : State n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if (step^[j+1] s).2.1.2 then -1 else 1

theorem uniform_turns {n : ℕ} (s : PhaseTimedRing.Packet n) (t : ℕ) :
    turns (fromUniform s) t = PhaseTimedRing.reversals ClockGatedCycle.rule s t := by
  unfold turns PhaseTimedRing.reversals
  rw [reversals_eq_sum,reversals_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [uniform_iterate,uniform_iterate]
  rfl

theorem uniform_drift {n : ℕ} (s : PhaseTimedRing.Packet n) (t : ℕ) :
    drift (fromUniform s) t = PhaseTimedRing.displacement ClockGatedCycle.rule s t := by
  unfold drift PhaseTimedRing.displacement
  apply Finset.sum_congr rfl
  intro j _
  rw [uniform_iterate,Function.iterate_succ_apply']
  rfl

/-- Includes arbitrary positions, phases, markers and both stream directions. -/
theorem uniform_recurring_at_rest (s : PhaseTimedRing.Packet 43) :
    step^[86] (fromUniform s) = fromUniform s ∧ turns (fromUniform s) 86 = 2 ∧
      drift (fromUniform s) 86 = 0 ∧ average (turns (fromUniform s) 86) 86 = 1 := by
  have h := ClockGatedCycle.unit_cycle s
  rw [uniform_iterate,h.1,uniform_turns,uniform_drift]
  exact ⟨rfl,h.2⟩

/-- Every offset profile is retained by the candidate clock update. -/
def fromProfile {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) : State n :=
  (SiteClockReading.profile offset s.1,s.2)

def chartStep {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) : PhaseTimedRing.Packet n :=
  let x := s.2.1.1
  let d := xor s.2.1.2 (decide (s.1+offset x = 0))
  (finRotate 43 s.1,((move x d,d),fun y => if y = x then !s.2.2 x else s.2.2 y))

theorem profile_step {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) :
    step (fromProfile offset s) = fromProfile offset (chartStep offset s) := by
  apply Prod.ext
  · exact SiteClockReading.profile_advance _ _
  · rfl

theorem profile_iterate {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) (t : ℕ) :
    step^[t] (fromProfile offset s) = fromProfile offset ((chartStep offset)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,profile_step,Function.iterate_succ_apply']

def chartTurns {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) (t : ℕ) :=
  reversals (chartStep offset) (fun s => s.2.1.2) s t

theorem profile_turns {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) (t : ℕ) :
    turns (fromProfile offset s) t = chartTurns offset s t := by
  unfold turns chartTurns
  rw [reversals_eq_sum,reversals_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [profile_iterate,profile_iterate]
  rfl

/-- Marker XOR perturbations commute with the autonomous chart dynamics. -/
theorem chart_marker_offset {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (m : Fin n → Bool)
    (s : PhaseTimedRing.Packet n) :
    chartStep offset (PhaseTimedRing.markerOffset m s) =
      PhaseTimedRing.markerOffset m (chartStep offset s) := by
  rcases s with ⟨t,⟨⟨x,d⟩,v⟩⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext y
      by_cases hy : y = x <;> cases hv : v x <;> cases hm : m x <;>
        simp [chartStep,PhaseTimedRing.markerOffset,hy,hv,hm]

def chartDrift {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if ((chartStep offset)^[j+1] s).2.1.2 then -1 else 1

theorem profile_drift {n : ℕ} (offset : SiteClockReading.Field (Fin n)) (s : PhaseTimedRing.Packet n) (t : ℕ) :
    drift (fromProfile offset s) t = chartDrift offset s t := by
  unfold drift chartDrift
  apply Finset.sum_congr rfl
  intro j _
  rw [profile_iterate]
  rfl

def oneError : SiteClockReading.Field (Fin 43) := fun x => if x = 0 then 1 else 0

def initial (x : Fin 43) (d : Bool) : PhaseTimedRing.Packet 43 := (0,((x,d),fun _ => false))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem error_recurring_movers : ∀ d,
    (chartStep oneError)^[86] (initial 0 d) = initial 0 d ∧
      chartTurns oneError (initial 0 d) 86 = 0 ∧
      chartDrift oneError (initial 0 d) 86 = (if d then -86 else 86) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem error_recurring_at_rest :
    (chartStep oneError)^[172] (initial 1 false) = initial 1 false ∧
      chartTurns oneError (initial 1 false) 172 = 6 ∧
      chartDrift oneError (initial 1 false) 172 = 0 := by decide +kernel

/-- A native full-state recurring localized difference from the vacuum with a changed average: universal
single-site per-site clock reading-error robustness is false for this candidate. -/
theorem changed_average :
    step^[172] (fromProfile oneError (initial 1 false)) = fromProfile oneError (initial 1 false) ∧
      average (turns (fromProfile oneError (initial 1 false)) 172) 172 = 3/2 := by
  rw [profile_iterate,error_recurring_at_rest.1,profile_turns,error_recurring_at_rest.2.1]
  norm_num [average,PMSubstrate.E8Values.Delta,PMSubstrate.E8Values.Delta_eq]

theorem native_error_recurring_movers (d : Bool) :
    step^[86] (fromProfile oneError (initial 0 d)) = fromProfile oneError (initial 0 d) ∧
      turns (fromProfile oneError (initial 0 d)) 86 = 0 ∧
      drift (fromProfile oneError (initial 0 d)) 86 = (if d then -86 else 86) := by
  rw [profile_iterate,(error_recurring_movers d).1,profile_turns,profile_drift]
  exact ⟨rfl,(error_recurring_movers d).2⟩

theorem phase_error_changes_rate :
    average (turns (fromProfile oneError (initial 1 false)) 172) 172 ≠ 1 := by
  rw [changed_average.2]
  norm_num

end PMKAutomaton.SiteClockPacket
