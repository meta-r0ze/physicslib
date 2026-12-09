import PMConstants.ProgramClasses
import PMElementaryParticles.SpacetimeProgram

/-!
# Registration and stream reversal

A localized packet has a site and a direction. False means the live forward
stream. True means the retained backward stream. A tick first shifts along
that stream, then swaps streams exactly when the receiver exchanges.
Registrations count both directions of reversal. The result holds for every
request field, either guard and every finite horizon. It is not a probability
or the coherent phase flag `DiagonalReadout.flag`.

Kinematics alone does not prove that every physical held event is a reversal.
No Dirac equation or mass unit conversion is inferred. The telegraph-process
analogy is context only.
-/

noncomputable section
namespace PMElementaryParticles.ReversalEvents
open PMElementaryParticles.IsolatedExcitation PMElementaryParticles.RingRates
open PMElementaryParticles.HeavyFlipControl
open PMElementaryParticles.RingSurvivors
open PMKAutomaton

/-- Site and stream; true is backward. -/
abbrev Located (n : ℕ) := Fin n × Bool

def arrival {n : ℕ} (s : Located n) : Fin n :=
  if s.2 then (finRotate n).symm s.1 else finRotate n s.1

def step {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (s : Located n) : Located n :=
  (arrival s, if RingReceiver.exchange either (r (arrival s)) then !s.2 else s.2)

def ports {n : ℕ} (s : Located n) : RingReceiver.PortField n :=
  if s.2 then recordPortsN n s.1 else localizedPortsN n s.1 activePacket

/-- The missing reverse-to-forward companion of RingRates.portStep_fire. -/
theorem record_fire {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (y : Fin n)
    (hf : RingReceiver.exchange either (r ((finRotate n).symm y)) = true) :
    RingReceiver.portStep either r (recordPortsN n y) =
      localizedPortsN n ((finRotate n).symm y) activePacket := by
  funext x
  rw [portStep_apply, arrivals_record]
  by_cases hx : x = (finRotate n).symm y
  · subst x
    simp_all [LocalController.applyGuard, localizedPortsN, active_activePacket]
  · simp_all [LocalController.applyGuard, localizedPortsN]

theorem step_ports {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (s : Located n) :
    ports (step either r s) = RingReceiver.portStep either r (ports s) := by
  rcases s with ⟨y, d⟩
  cases d
  · cases h : RingReceiver.exchange either (r (finRotate n y))
    · rw [show ports (y, false) = localizedPortsN n y activePacket from rfl,
        portStep_quiet either r y h]
      simp_all [ports, step, arrival]
    · rw [show ports (y, false) = localizedPortsN n y activePacket from rfl,
        portStep_fire either r y h]
      simp_all [ports, step, arrival]
  · cases h : RingReceiver.exchange either (r ((finRotate n).symm y))
    · rw [show ports (y, true) = recordPortsN n y from rfl,
        portStep_record_quiet either r y h]
      simp_all [ports, step, arrival]
    · rw [show ports (y, true) = recordPortsN n y from rfl, record_fire either r y h]
      simp_all [ports, step, arrival]

def trace {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (x0 : Fin n) (t : ℕ) : Located n :=
  (step either r)^[t] (x0, false)

theorem trace_ports {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (x0 : Fin n) (t : ℕ) :
    ports (trace either r x0 t) =
      (RingReceiver.portStep either r)^[t] (localizedPortsN n x0 activePacket) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trace, Function.iterate_succ_apply'] at ih ⊢
    rw [step_ports, ih]

def reversal {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (s : Located n) : ℕ :=
  if (step either r s).2 ≠ s.2 then 1 else 0

theorem registration_eq_reversal {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (s : Located n) :
    tickCount either r (ports s) = reversal either r s := by
  rcases s with ⟨y, d⟩
  cases d
  · change tickCount either r (localizedPortsN n y activePacket) = _
    rw [tick_localized]
    cases h : RingReceiver.exchange either (r (finRotate n y)) <;>
      simp_all [reversal, step, arrival]
  · change tickCount either r (recordPortsN n y) = _
    rw [tick_record]
    cases h : RingReceiver.exchange either (r ((finRotate n).symm y)) <;>
      simp_all [reversal, step, arrival]

/-- Registration flips the stream in either direction. -/
theorem registration_iff_opposite_direction {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (s : Located n) :
    tickCount either r (ports s) = 1 ↔ (step either r s).2 = !s.2 := by
  rw [registration_eq_reversal]
  unfold reversal
  cases hd : s.2 <;> cases hk : (step either r s).2 <;> simp_all

theorem no_registration_iff_same_direction {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (s : Located n) :
    tickCount either r (ports s) = 0 ↔ (step either r s).2 = s.2 := by
  rw [registration_eq_reversal]
  simp [reversal]

def count {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests) (x0 : Fin n) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, reversal either r (trace either r x0 t)

/-- Equality for arbitrary patterns, not just one-site firing. -/
theorem registrations_eq_reversals {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (x0 : Fin n) (T : ℕ) :
    localizedSumN n either r x0 T = count either r x0 T := by
  unfold localizedSumN count
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_flag_eq_tick, ← trace_ports, registration_eq_reversal]

theorem direction_between_registrations {n : ℕ} (either : Bool)
    (r : Fin n → IsolatedRequests) (x0 : Fin n) (start len : ℕ)
    (h : ∀ j < len, tickCount either r (ports (trace either r x0 (start+j))) = 0) :
    (trace either r x0 (start+len)).2 = (trace either r x0 start).2 := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hj := (no_registration_iff_same_direction either r _).mp (h len (by omega))
    change (trace either r x0 (start+(len+1))).2 = _
    rw [show start+(len+1) = (start+len)+1 by omega]
    rw [show trace either r x0 (start+len+1) =
      step either r (trace either r x0 (start+len)) from
      Function.iterate_succ_apply' _ _ _]
    rw [hj]
    exact ih (fun j hj => h j (by omega))

end PMElementaryParticles.ReversalEvents
