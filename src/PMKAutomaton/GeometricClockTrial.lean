import PMKAutomaton.SiteClockPacket
import PMKAutomaton.ClockSites

/-!
# The geometric phase t plus or minus the receiver-site reading

The trial uses the existing spatial clock reading and tick index, not an
independently stored phase at each site. The sign and zero origin specify
this trial; neither is a selected physical clock. Forward and backward
root steps change the spatial reading by plus and minus one. Thus t+site
advances by two on a forward leg and is constant on a backward leg; t-site
has the reversed behavior.

For BOTH signs no positive full-state return has zero lifted displacement.
An exact local balance proves this for every marker word and every horizon,
not just a finite cycle sample. The nonzero speed numerator is 21 or -22
in units with denominator 22. Consequently this geometric trial supplies
no recurring at-rest average-one packet. There are no independent local
clock errors, but packet, marker, initial-clock-origin and geometric
placement perturbations remain distinct questions.
-/
noncomputable section
namespace PMKAutomaton.GeometricClockTrial
open PMKAutomaton.AutonomousRing PMKAutomaton.ClockRing
abbrev Compact := Fin 43 × (Fin 43 × Bool)

def offset (reversed : Bool) (x : Fin 43) : Fin 43 := if reversed then -x else x

def phase (reversed : Bool) (s : Compact) : Fin 43 := s.1 + offset reversed s.2.1

def compactStep (reversed : Bool) (s : Compact) : Compact :=
  let d := xor s.2.2 (decide (phase reversed s = 0))
  (finRotate 43 s.1,(move s.2.1 d,d))

def project (s : PhaseTimedRing.Packet 43) : Compact := (s.1,s.2.1)

theorem project_step (o : Bool) (s : PhaseTimedRing.Packet 43) :
    project (SiteClockPacket.chartStep (offset o) s) = compactStep o (project s) := rfl

theorem project_iterate (o : Bool) (s : PhaseTimedRing.Packet 43) (t : ℕ) :
    project ((SiteClockPacket.chartStep (offset o))^[t] s) = (compactStep o)^[t] (project s) := by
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

theorem native_drift (o : Bool) (s : PhaseTimedRing.Packet 43) (t : ℕ) :
    SiteClockPacket.chartDrift (offset o) s t = drift o (project s) t := by
  unfold SiteClockPacket.chartDrift drift
  apply Finset.sum_congr rfl
  intro j _
  change velocity (project ((SiteClockPacket.chartStep (offset o))^[j+1] s)) = _
  rw [project_iterate]

/-- No at-rest full-state cycle, for either geometric sign and any marker word. -/
theorem no_at_rest_return (o : Bool) (s : PhaseTimedRing.Packet 43) (t : ℕ) (ht : 0 < t)
    (hc : (SiteClockPacket.chartStep (offset o))^[t] s = s) :
    SiteClockPacket.chartDrift (offset o) s t ≠ 0 := by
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

end PMKAutomaton.GeometricClockTrial
