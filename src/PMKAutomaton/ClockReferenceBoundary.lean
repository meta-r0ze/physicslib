import PMKAutomaton.ClockGatedCycle
import PMKAutomaton.RootClockCalibration

/-!
# Local clock-reference admission boundary

The phase-zero gate reads an origin-marked Fin 43 clock, not just a period
length or a moving root. The existing ClockControlledRoot.State has such a
SUPPLIED phase coordinate. Its clock advances it by finRotate. Conditional
on retaining that coordinate locally, the gate is exactly the existing
ClockedRootTrials.fire (true,false). This conditional read is already possible.

It does not establish the physical retention. RingReceiver.State stores one
shared phase outside Fields; its requests, probes and stream ports do not
encode that phase on the full product state space. Even the entire Fields
snapshot cannot recover the zero test. A restricted admitted family could
encode it, but no such encoding/transport relation is supplied here.

ClockSites.site is a spatial lattice reading. A backward root retreats it,
whereas the temporal clock advances at every tick. Identifying these two
coordinates fails after a backward step. The standalone clock also leaves
the lattice point fixed while advancing its independent phase coordinate.
RootClockCalibration reads supplied coherent pulses/trials; it does not
construct a site-local zero reference from a packet or receiver field.

Missing interface (one admission, not a chosen new clock): an admitted local
clock-reference encoding in the occupied packet/node registers, with a
zero-marked readout equal to the existing phase and a transport/update law
intertwining the occupied tick with ClockControlledRoot.clock. It must work
along both forward and backward legs and specify the retained clock-plane
reference under symmetries. A copied free phase would supply this interface,
not derive it. No independent clock state, offset rule or premise is added.

The requested collision and 1+1 tasks stop at this boundary. These theorems
are obstructions to the proposed phase-blind readers, not a no-go for every
future admitted background or reference encoding. No physical tick duration
is selected. No electromagnetic identity or mass value is asserted.
-/
namespace PMKAutomaton.ClockReferenceBoundary
open PMAction PMKAutomaton.ClockRing

/-- If the existing supplied phase is retained locally, its guard is precisely
that of the timed candidate. This is conditional, not an admission theorem. -/
theorem supplied_reference_guard (s : ClockControlledRoot.State) :
    decide (s.2 ∈ ClockGatedCycle.gates) = ClockedRootTrials.fire (true,false) s.2 :=
  ClockGatedCycle.native_trial_guard s.2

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
words are allowed by ClockGatedCycle.unit_cycle. -/
theorem no_packet_reader :
    ¬ ∃ read : AutonomousRing.OnePacket 43 → Bool,
      ∀ s : PhaseTimedRing.Packet 43,
        read s.2 = ClockedRootTrials.fire (true,false) s.1 := by
  rintro ⟨read,h⟩
  exact no_phase_blind_reader (ClockGatedCycle.initial false).2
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

end PMKAutomaton.ClockReferenceBoundary
