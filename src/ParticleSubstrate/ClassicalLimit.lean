import ParticleSubstrate.RingReceiver
import ParticleSubstrate.ClockSites
import ParticleSubstrate.ClockSymmetryGenerators
import Mathlib.Data.Fintype.Perm
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Classical receiver limits and comparison certificates

The particle construction uses the E8Action amplitude walk. This module
keeps deterministic stream/marker examples for node processing and for
comparison with a classical limit. These examples do not select a physical
generator, particle identity, clock duration or mass spectrum.

The site rule scatters two Boolean streams and a marker, then streams.
The kind-1 packet has zero turns and recurs on every finite ring.
A closed direction cycle has even turn count. One packet turns at most
once per tick, so its average over 43 ticks is at most 43.

SingleGate is a conditional timed comparison. With a supplied shared
phase, every 43-site packet returns in 86 ticks, turns twice and has zero
lifted displacement. This holds for all marker words and phase starts.
The result assumes the phase coordinate; it is not a retained local clock
construction. No stored per-site clock field is used here.

Average means 43*R/T for a full return of T ticks and R turns. Recurrence
on a finite ring is not attraction or recovery to an identical orbit.
The finite enumeration program is historical; it is not a particle census.
-/
noncomputable section

namespace ParticleSubstrate.ClassicalLimit.PhaseReading
open ParticleSubstrate.ClockSymmetry E8Action.ClockRing

abbrev Phase := Fin 43

def negPhase : Equiv.Perm Phase := ⟨fun t => -t,fun t => -t,neg_neg,neg_neg⟩

def Descends (w : Weyl) (sigma : Equiv.Perm Phase) : Prop :=
  ∀ z, ClockSites.site (w.val z) = sigma (ClockSites.site z)

/-- The doubled time axis reads 2 mod 43; 22 is its multiplicative inverse. -/
def representative (t : Phase) : V := (22*(t.val : ℤ)) • axis 0

theorem representative_sites : ∀ t : Phase,
    ClockSites.site (representative t) = t ∧ ClockSites.site (-representative t) = -t := by
  decide +kernel

theorem representative_image {reverse : Bool} (w : fullGroup reverse) (b : Bool)
    (hw : w.val.val E8Substrate.ClockPlane.cu = signed b E8Substrate.ClockPlane.cu) (t : Phase) :
    w.val.val (representative t) = signed b (representative t) := by
  unfold representative
  have ha : w.val.val (axis 0) = signed b (axis 0) := by
    simpa [timeIndex] using time_axes w b hw false
  rw [map_smul,ha]
  cases b <;> simp [signed]

theorem descended_action {reverse : Bool} (w : fullGroup reverse) (b : Bool)
    (hw : w.val.val E8Substrate.ClockPlane.cu = signed b E8Substrate.ClockPlane.cu)
    (sigma : Equiv.Perm Phase) (h : Descends w.val sigma) (t : Phase) :
    sigma t = if b then -t else t := by
  have he := h (representative t)
  rw [representative_image w b hw t,(representative_sites t).1] at he
  cases b
  · simpa [signed,(representative_sites t).1] using he.symm
  · simpa [signed,(representative_sites t).2] using he.symm

def induced (reverse : Bool) : Set (Equiv.Perm Phase) :=
  {sigma | ∃ w : fullGroup reverse, Descends w.val sigma}

theorem positive_image : induced false = {1} := by
  ext sigma
  constructor
  · rintro ⟨w,h⟩
    have he : sigma = 1 := by
      apply Equiv.ext
      exact descended_action w false (positive_clock w) sigma h
    exact he
  · intro h
    have he : sigma = 1 := h
    subst sigma
    exact ⟨1,fun _ => rfl⟩

theorem full_image : induced true = {1,negPhase} := by
  ext sigma
  constructor
  · rintro ⟨w,h⟩
    rcases w.property.2 with hw | ⟨_,hw⟩
    · left
      apply Equiv.ext
      exact descended_action w false hw sigma h
    · right
      apply Equiv.ext
      exact descended_action w true hw sigma h
  · rintro (rfl | rfl)
    · exact ⟨1,fun _ => rfl⟩
    · refine ⟨reversingElement,?_⟩
      intro z
      change ClockSites.site (reversingWeyl.val z) = -ClockSites.site z
      rw [reversing_neg]
      change toFin (clockReading (-z)) = -toFin (clockReading z)
      rw [clockReading_neg]
      rfl

/-- A full-group action on phases cannot be assumed: this existing element has no descent. -/
theorem swap_has_no_phase_action : ¬ ∃ sigma, Descends (swapElement false).val sigma := by
  rintro ⟨sigma,h⟩
  have he : sigma ∈ induced false := ⟨swapElement false,h⟩
  rw [positive_image] at he
  have hs : sigma = 1 := he
  have hc := h (basis 2)
  rw [hs] at hc
  exact swap_changes_clockReading hc

/-- The outer swap can take a zero-reading vector to any phase. It is not a phase permutation. -/
def kernelRepresentative (t : Phase) : V :=
  (t.val : ℤ) • (16 : ℤ) • (basis 2 - (22 : ℤ) • basis 1)

theorem kernel_representative_sites : ∀ t : Phase,
    ClockSites.site (kernelRepresentative t) = 0 ∧
      ClockSites.site (swapWeyl.val (kernelRepresentative t)) = t := by decide +kernel

/-- If the ENTIRE root stabilizer is imposed on a phase-only scalar, it forces constancy.
Restricting to descending clock symmetries requires retaining the actual clock structure. -/
theorem full_root_invariance_constant {A : Type*} (f : Phase → A)
    (h : ∀ z, f (ClockSites.site (swapWeyl.val z)) = f (ClockSites.site z)) : ∀ t, f t = f 0 := by
  intro t
  have he := h (kernelRepresentative t)
  rw [(kernel_representative_sites t).1,(kernel_representative_sites t).2] at he
  exact he

def Invariant (s : Finset Phase) : Prop := ∀ t, t ∈ s ↔ -t ∈ s
instance (s : Finset Phase) : Decidable (Invariant s) := inferInstanceAs (Decidable (∀ _, _))

end ParticleSubstrate.ClassicalLimit.PhaseReading

namespace ParticleSubstrate.ClassicalLimit

abbrev Site := (Bool × Bool) × Bool
abbrev Rule := Equiv.Perm Site

def population (s : Site) : ℕ := (if s.1.1 then 1 else 0)+(if s.1.2 then 1 else 0)
def vacuum : Site := ((false,false),false)
def exchangeStreams (s : Site) : Site := ((s.1.2,s.1.1),s.2)

def frozenReceiver (s : Site) : Bool × Bool :=
  LocalController.applyGuard (fun _ => RingReceiver.exchange true (s.2,false)) s.1

/-- These clauses constrain a site permutation; they are not an extra selection law. -/
def Admissible (f : Rule) : Prop :=
  (∀ s, population (f s) = population s) ∧ f vacuum = vacuum ∧
  (∀ s, f (exchangeStreams s) = exchangeStreams (f s)) ∧
  (∀ s, (f s).2 = s.2 → (f s).1 = frozenReceiver s)

instance (f : Rule) : Decidable (Admissible f) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Native direction changes in a finite observation window. -/
def reversals {S : Type*} (step : S → S) (direction : S → Bool) (s : S) : ℕ → ℕ
  | 0 => 0
  | t+1 => reversals step direction s t +
      if direction (step^[t+1] s) ≠ direction (step^[t] s) then 1 else 0

theorem reversals_eq_sum {S : Type*} (step : S → S) (direction : S → Bool) (s : S) (t : ℕ) :
    reversals step direction s t = ∑ j ∈ Finset.range t,
      if direction (step^[j+1] s) ≠ direction (step^[j] s) then 1 else 0 := by
  induction t with
  | zero => simp [reversals]
  | succ t ih => rw [reversals,Finset.sum_range_succ,ih]

theorem reversals_le_ticks {S : Type*} (step : S → S) (direction : S → Bool) (s : S) (t : ℕ) :
    reversals step direction s t ≤ t := by
  induction t with
  | zero => simp [reversals]
  | succ t ih =>
    rw [reversals]
    split <;> omega

theorem reversal_parity {S : Type*} (step : S → S) (direction : S → Bool) (s : S) (t : ℕ) :
    reversals step direction s t % 2 = if direction (step^[t] s) = direction s then 0 else 1 := by
  induction t with
  | zero => simp [reversals]
  | succ t ih =>
    rw [reversals, Nat.add_mod, ih]
    cases h0 : direction s <;> cases ht : direction (step^[t] s) <;>
      cases hn : direction (step^[t+1] s) <;> simp_all

theorem closed_cycle_even {S : Type*} (step : S → S) (direction : S → Bool) (s : S) (t : ℕ)
    (h : step^[t] s = s) : reversals step direction s t % 2 = 0 := by
  rw [reversal_parity,h]
  simp

theorem no_one_reversal_cycle {S : Type*} (step : S → S) (direction : S → Bool) (s : S) (t : ℕ)
    (h : step^[t] s = s) : reversals step direction s t ≠ 1 := by
  have hp := closed_cycle_even step direction s t h
  omega




def ruleFunction (kind : Fin 5) (doubleFlip : Bool) (s : Site) : Site :=
  if s.1.1 = s.1.2 then
    (s.1, if s.1.1 then xor s.2 doubleFlip else s.2)
  else
    let turn := if kind = 0 then s.2 else if kind = 1 then false else
      if kind = 2 then s.2 else if kind = 3 then !s.2 else true
    ((if turn then (s.1.2,s.1.1) else s.1), if kind = 0 then s.2 else !s.2)

theorem ruleFunction_bijective : ∀ k b, Function.Bijective (ruleFunction k b) := by decide +kernel

def explicitRule (k : Fin 5) (b : Bool) : Rule := Equiv.ofBijective _ (ruleFunction_bijective k b)

theorem explicit_admissible : ∀ k b, Admissible (explicitRule k b) := by decide +kernel

abbrev State (n : ℕ) := Fin n → Site

def stream (n : ℕ) : Equiv.Perm (State n) where
  toFun s x := (((s ((finRotate n).symm x)).1.1,(s (finRotate n x)).1.2),(s x).2)
  invFun s x := (((s (finRotate n x)).1.1,(s ((finRotate n).symm x)).1.2),(s x).2)
  left_inv s := by funext x; simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply,Prod.eta]
  right_inv s := by funext x; simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply,Prod.eta]

def scatter (n : ℕ) (f : Rule) : Equiv.Perm (State n) := Equiv.piCongrRight fun _ => f

def tick (n : ℕ) (f : Rule) : Equiv.Perm (State n) := (scatter n f).trans (stream n)

theorem tick_bijective (n : ℕ) (f : Rule) : Function.Bijective (tick n f) := (tick n f).bijective

theorem stream_ports (n : ℕ) (s : State n) :
    (fun x => (stream n s x).1) = RingReceiver.arrivals (fun x => (s x).1) := rfl

def packetNumber (n : ℕ) (s : State n) : ℕ := ∑ x, population (s x)

theorem stream_conserves (n : ℕ) (s : State n) : packetNumber n (stream n s) = packetNumber n s := by
  simp only [packetNumber,population,stream,Equiv.coe_fn_mk,Finset.sum_add_distrib]
  congr 1
  · exact Equiv.sum_comp (finRotate n).symm (fun x => if (s x).1.1 then (1 : ℕ) else 0)
  · exact Equiv.sum_comp (finRotate n) (fun x => if (s x).1.2 then (1 : ℕ) else 0)

theorem tick_conserves (n : ℕ) (f : Rule) (h : Admissible f) (s : State n) :
    packetNumber n (tick n f s) = packetNumber n s := by
  rw [show tick n f s = stream n (scatter n f s) from rfl, stream_conserves]
  exact Finset.sum_congr rfl (fun _ _ => h.1 _)

theorem vacuum_fixed (n : ℕ) (f : Rule) (h : Admissible f) :
    tick n f (fun _ => vacuum) = fun _ => vacuum := by
  have hs : scatter n f (fun _ => vacuum) = fun _ => vacuum := by
    funext x; exact h.2.1
  change stream n (scatter n f (fun _ => vacuum)) = _
  rw [hs]; rfl

/-- The shift/scatter order differs by a change between incoming/outgoing port charts. -/
def outputTick (n : ℕ) (f : Rule) : Equiv.Perm (State n) := (stream n).trans (scatter n f)

theorem incoming_output_conjugacy (n : ℕ) (f : Rule) (s : State n) :
    stream n (outputTick n f s) = tick n f (stream n s) := rfl

/-- Exact frozen-marker reduction on ports; the full RingReceiver tick also has phase/probe. -/
theorem frozen_receiver_reduction (n : ℕ) (f : Rule) (h : Admissible f) (s : State n)
    (hm : ∀ x, (f (stream n s x)).2 = (s x).2) :
    (fun x => (outputTick n f s x).1) = RingReceiver.portStep true
      (fun x => ((s x).2,false)) (fun x => (s x).1) := by
  funext x
  exact h.2.2.2 (stream n s x) (hm x)



/-- Negation of the unwrapped aligned root line, then reduction modulo the ring length. -/
theorem clock_line_reflection (a : ℤ) :
    ClockSymmetry.reversingWeyl.val (a • E8Substrate.ClockPlane.cu) =
      (-a) • E8Substrate.ClockPlane.cu := by
  rw [ClockSymmetry.reversing_neg,neg_smul]

/-- On the actual 43-state clock reading this is exactly cyclic negation. -/
theorem clock_site_reflection (z : E8Action.ClockRing.V) :
    ClockSites.site (ClockSymmetry.reversingWeyl.val z) = -ClockSites.site z := by
  rw [ClockSymmetry.reversing_neg]
  change E8Action.ClockRing.toFin (E8Action.ClockRing.clockReading (-z)) = -E8Action.ClockRing.toFin (E8Action.ClockRing.clockReading z)
  rw [E8Action.ClockRing.clockReading_neg]
  rfl

def reflect {n : ℕ} [NeZero n] (s : State n) : State n :=
  fun x => exchangeStreams (s (-x))

theorem reflect_involutive {n : ℕ} [NeZero n] : Function.Involutive (reflect (n := n)) := by
  intro s; funext x
  simp [reflect,exchangeStreams]

theorem reflect_stream {n : ℕ} [NeZero n] (s : State n) :
    reflect (stream n s) = stream n (reflect s) := by
  funext x
  simp [reflect,stream,exchangeStreams,finRotate_apply,finRotate_symm_apply,sub_eq_add_neg,
    neg_add_rev,add_comm]

theorem reflect_tick {n : ℕ} [NeZero n] (f : Rule) (h : Admissible f) (s : State n) :
    reflect (tick n f s) = tick n f (reflect s) := by
  have hs : reflect (scatter n f s) = scatter n f (reflect s) := by
    funext x
    exact (h.2.2.1 (s (-x))).symm
  change reflect (stream n (scatter n f s)) = stream n (scatter n f (reflect s))
  rw [reflect_stream,hs]



def single (d m : Bool) : Site := (( !d,d),m)

theorem single_output (f : Rule) (h : Admissible f) (d m : Bool) :
    f (single d m) = single (f (single d m)).1.2 (f (single d m)).2 := by
  have hp := h.1 (single d m)
  cases he : f (single d m) with
  | mk p a =>
    rcases p with ⟨u,v⟩
    cases d <;> cases u <;> cases v <;> simp_all [population,single]

/-- Native located packet and local marker field, observed immediately before scattering. -/
abbrev OnePacket (n : ℕ) := (Fin n × Bool) × (Fin n → Bool)

def packetStep {n : ℕ} (f : Rule) (s : OnePacket n) : OnePacket n :=
  let out := f (single s.1.2 (s.2 s.1.1))
  ((if out.1.2 then (finRotate n).symm s.1.1 else finRotate n s.1.1, out.1.2),
    fun x => if x = s.1.1 then out.2 else s.2 x)


/-- Conservation and the fixed zero-marker vacuum leave empty marked sites fixed as well. -/
theorem empty_fixed (f : Rule) (h : Admissible f) (m : Bool) :
    f ((false,false),m) = ((false,false),m) := by
  cases m
  · exact h.2.1
  · have hp := h.1 ((false,false),true)
    cases he : f ((false,false),true) with
    | mk p a =>
      rcases p with ⟨u,v⟩
      cases u <;> cases v <;> cases a <;> simp_all [population]
      have hh : f ((false,false),true) = f vacuum := he.trans h.2.1.symm
      have hn := f.injective hh
      cases hn

def embed {n : ℕ} (s : OnePacket n) : State n := fun x =>
  ((decide (x = s.1.1) && !s.1.2,decide (x = s.1.1) && s.1.2),s.2 x)

def move {n : ℕ} (x : Fin n) (d : Bool) : Fin n :=
  if d then (finRotate n).symm x else finRotate n x

theorem scatter_embed {n : ℕ} (f : Rule) (h : Admissible f) (s : OnePacket n) :
    scatter n f (embed s) = embed
      ((s.1.1,(f (single s.1.2 (s.2 s.1.1))).1.2),
       fun x => if x = s.1.1 then (f (single s.1.2 (s.2 s.1.1))).2 else s.2 x) := by
  funext x
  by_cases hx : x = s.1.1
  · subst x
    simpa [scatter,embed,single] using single_output f h s.1.2 (s.2 s.1.1)
  · simpa [scatter,embed,hx] using empty_fixed f h (s.2 x)

theorem stream_embed {n : ℕ} (s : OnePacket n) :
    stream n (embed s) = embed ((move s.1.1 s.1.2,s.1.2),s.2) := by
  funext x
  have hf : decide ((finRotate n).symm x = s.1.1) = decide (x = finRotate n s.1.1) :=
    decide_eq_decide.mpr (Equiv.symm_apply_eq (finRotate n))
  have hb : decide (finRotate n x = s.1.1) = decide (x = (finRotate n).symm s.1.1) :=
    decide_eq_decide.mpr (Equiv.eq_symm_apply (finRotate n)).symm
  cases hd : s.1.2 <;>
    simp only [stream,embed,move,hd,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,Bool.not_true,Bool.and_false,Bool.and_true,hf,hb]

/-- Exact lifting to the full stream/marker automaton for every ring size, including 43. -/
theorem packetStep_realizes_tick {n : ℕ} (f : Rule) (h : Admissible f) (s : OnePacket n) :
    tick n f (embed s) = embed (packetStep f s) := by
  change stream n (scatter n f (embed s)) = _
  rw [scatter_embed f h,stream_embed]
  rfl

/-- The tracked marker word has no hidden time-dependent instruction field. -/
theorem packetStep_uses_local_state {n : ℕ} (f : Rule) (s t : OnePacket n)
    (hp : s.1 = t.1) (hm : s.2 s.1.1 = t.2 t.1.1) :
    (packetStep f s).1 = (packetStep f t).1 := by
  simp only [packetStep]
  rw [hp] at hm
  rw [hp,hm]

/-- No new code: the observable is the native stream slot of the sole packet. -/
def nativeReversals {n : ℕ} (f : Rule) (s : OnePacket n) (t : ℕ) : ℕ :=
  reversals (packetStep f) (fun a => a.1.2) s t


theorem embed_injective {n : ℕ} : Function.Injective (embed (n := n)) := by
  rintro ⟨⟨x,d⟩,m⟩ ⟨⟨y,e⟩,r⟩ h
  have hxy : x = y := by
    by_contra hn
    have hp := congrArg (fun u : State n => (u x).1) h
    cases d <;> simp [embed,hn] at hp
  subst y
  have hd : d = e := by
    have hp := congrArg (fun u : State n => (u x).1.2) h
    simpa [embed] using hp
  subst e
  have hm : m = r := by
    funext i
    exact congrArg (fun u : State n => (u i).2) h
  subst r
  rfl

theorem packet_iterate_realizes {n : ℕ} (f : Rule) (h : Admissible f) (s : OnePacket n) (t : ℕ) :
    (tick n f)^[t] (embed s) = embed ((packetStep f)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,packetStep_realizes_tick f h,Function.iterate_succ_apply']

/-- Full-state native return also excludes one reversal; tracking discards no stream/marker data. -/
theorem native_closed_cycle_not_one {n : ℕ} (f : Rule) (h : Admissible f) (s : OnePacket n) (t : ℕ)
    (hc : (tick n f)^[t] (embed s) = embed s) : nativeReversals f s t ≠ 1 := by
  have ht : (packetStep f)^[t] s = s :=
    embed_injective ((packet_iterate_realizes f h s t).symm.trans hc)
  exact no_one_reversal_cycle (packetStep f) (fun a => a.1.2) s t ht

/-- The ten rules have five single-packet behaviours; double-occupancy updates are invisible here. -/
theorem double_flip_unseen : ∀ k d m,
    explicitRule k false (single d m) = explicitRule k true (single d m) := by decide +kernel

end ParticleSubstrate.ClassicalLimit

namespace ParticleSubstrate.ClassicalLimit

/-- The exact common-window rate, in reversals per Delta root updates. -/
def average (r t : ℕ) : ℚ := (E8Substrate.E8Values.Delta : ℚ)*r/t

def turns (k : Fin 5) (m : Bool) : Bool :=
  if k = 0 then m else if k = 1 then false else if k = 2 then m else if k = 3 then !m else true

theorem single_table : ∀ k b d m, explicitRule k b (single d m) =
    single (xor d (turns k m)) (if k = 0 then m else !m) := by decide +kernel

theorem packet_formula {n : ℕ} (k : Fin 5) (b : Bool) (s : OnePacket n) :
    packetStep (explicitRule k b) s =
      ((move s.1.1 (xor s.1.2 (turns k (s.2 s.1.1))),xor s.1.2 (turns k (s.2 s.1.1))),
       fun x => if x = s.1.1 then (if k = 0 then s.2 s.1.1 else !s.2 s.1.1) else s.2 x) := by
  unfold packetStep
  rw [single_table]
  rfl

/-- Native one-tick reversal, read from the actual stream slot. -/
def turnCount {n : ℕ} (f : Rule) (s : OnePacket n) : ℕ :=
  if (packetStep f s).1.2 ≠ s.1.2 then 1 else 0

theorem turn_table {n : ℕ} (k : Fin 5) (b : Bool) (s : OnePacket n) :
    turnCount (explicitRule k b) s = if turns k (s.2 s.1.1) then 1 else 0 := by
  rw [turnCount,packet_formula]
  cases s.1.2 <;> cases turns k (s.2 s.1.1) <;> simp

def markerTotal {n : ℕ} (m : Fin n → Bool) : ℤ := ∑ x, if m x then 1 else 0

theorem marker_update {n : ℕ} (m : Fin n → Bool) (x : Fin n) (v : Bool) :
    markerTotal (fun y => if y = x then v else m y) =
      markerTotal m + (if v then 1 else 0) - (if m x then 1 else 0) := by
  have hlocal (y : Fin n) : (if (if y = x then v else m y) then 1 else 0 : ℤ) =
      (if m y then 1 else 0) +
        (if y = x then (if v then 1 else 0)-(if m x then 1 else 0) else 0) := by
    by_cases h : y = x
    · subst y; cases v <;> cases m x <;> simp
    · simp [h]
  simp only [markerTotal,hlocal,Finset.sum_add_distrib]
  simp
  ring

/-- Generic discrete balance: no probabilistic or code-dependent cost enters. -/
theorem reversal_balance {S : Type*} (f : S → S) (d : S → Bool) (v : S → ℤ)
    (h : ∀ s, v (f s)+2*(if d (f s) ≠ d s then 1 else 0) = v s+1) (s : S) (t : ℕ) :
    v (f^[t] s)+2*(reversals f d s t : ℤ) = v s+t := by
  induction t with
  | zero => simp [reversals]
  | succ t ih =>
    have hs := h (f^[t] s)
    rw [reversals]
    push_cast
    rw [Function.iterate_succ_apply']
    split <;> split at hs <;> simp_all <;> omega

theorem marker_balance_two {n : ℕ} (b : Bool) (s : OnePacket n) :
    markerTotal (packetStep (explicitRule 2 b) s).2 +
      2*(turnCount (explicitRule 2 b) s : ℤ) = markerTotal s.2+1 := by
  rw [turn_table,packet_formula,marker_update]
  cases _hm : s.2 s.1.1 <;> simp [turns]
  ring

theorem marker_balance_three {n : ℕ} (b : Bool) (s : OnePacket n) :
    -markerTotal (packetStep (explicitRule 3 b) s).2 +
      2*(turnCount (explicitRule 3 b) s : ℤ) = -markerTotal s.2+1 := by
  rw [turn_table,packet_formula,marker_update]
  cases _hm : s.2 s.1.1 <;> simp [turns] <;> ring

theorem closed_half_rate_two {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ)
    (hc : (packetStep (explicitRule 2 b))^[t] s = s) :
    2*nativeReversals (explicitRule 2 b) s t = t := by
  have h := reversal_balance (packetStep (explicitRule 2 b)) (fun s => s.1.2)
    (fun s => markerTotal s.2) (by intro u; simpa [turnCount] using marker_balance_two b u) s t
  rw [hc] at h
  change _ + 2*(nativeReversals _ _ _ : ℤ) = _ at h
  omega

theorem closed_half_rate_three {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ)
    (hc : (packetStep (explicitRule 3 b))^[t] s = s) :
    2*nativeReversals (explicitRule 3 b) s t = t := by
  have h := reversal_balance (packetStep (explicitRule 3 b)) (fun s => s.1.2)
    (fun s => -markerTotal s.2) (by intro u; simpa [turnCount] using marker_balance_three b u) s t
  rw [hc] at h
  change _ + 2*(nativeReversals _ _ _ : ℤ) = _ at h
  omega

/-- Per-tick certificates for both marker-independent scattering behaviours. -/
theorem passive_turn {n : ℕ} (b : Bool) (s : OnePacket n) :
    turnCount (explicitRule 1 b) s = 0 := by rw [turn_table]; simp [turns]

theorem saturated_turn {n : ℕ} (b : Bool) (s : OnePacket n) :
    turnCount (explicitRule 4 b) s = 1 := by rw [turn_table]; simp [turns]

theorem fixed_turn_count {n : ℕ} (f : Rule) (c : ℕ) (h : ∀ s : OnePacket n, turnCount f s = c)
    (s : OnePacket n) (t : ℕ) : nativeReversals f s t = t*c := by
  induction t with
  | zero => simp [nativeReversals,reversals]
  | succ t ih =>
    change reversals (packetStep f) (fun a => a.1.2) s (t+1) = _
    rw [reversals,Function.iterate_succ_apply']
    change nativeReversals f s t + turnCount f ((packetStep f)^[t] s) = _
    rw [ih,h]
    ring

theorem passive_reversals {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ) :
    nativeReversals (explicitRule 1 b) s t = 0 := by
  simpa using fixed_turn_count _ 0 (passive_turn b) s t

theorem saturated_reversals {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ) :
    nativeReversals (explicitRule 4 b) s t = t := by
  simpa using fixed_turn_count _ 1 (saturated_turn b) s t

/-- Every one-packet marker state recurs on a finite ring; no attractor is inferred. -/
theorem packet_injective {n : ℕ} (f : Rule) (h : Admissible f) : Function.Injective (packetStep (n := n) f) := by
  intro s t he
  apply embed_injective
  apply (tick n f).injective
  rw [packetStep_realizes_tick f h,packetStep_realizes_tick f h,he]

theorem packet_periodic {n : ℕ} (f : Rule) (h : Admissible f) (s : OnePacket n) :
    ∃ t > 0, (packetStep f)^[t] s = s :=
  Function.mem_periodicPts.mp ((packet_injective f h).mem_periodicPts s)

/-- Lifted displacement, not displacement modulo n (which vanishes on every closed ring cycle). -/
def displacement {n : ℕ} (f : Rule) (s : OnePacket n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if (packetStep f ((packetStep f)^[j] s)).1.2 then -1 else 1

theorem saturated_four_return {n : ℕ} (b : Bool) (s : OnePacket n) :
    (packetStep (explicitRule 4 b))^[4] s = s := by
  rcases s with ⟨⟨x,d⟩,m⟩
  by_cases hf0 : finRotate n x = x
  · have hb0 : (finRotate n).symm x = x := (Equiv.symm_apply_eq (finRotate n)).mpr hf0.symm
    cases d <;> simp [Function.iterate_succ_apply',packet_formula,move,turns,hf0,hb0,
      -finRotate_apply,-finRotate_symm_apply]
    all_goals
      funext y
      by_cases hy : y = x <;> simp [hy]
  · have hb0 : (finRotate n).symm x ≠ x := by
      intro h
      exact hf0 ((Equiv.symm_apply_eq (finRotate n)).mp h).symm
    cases d <;> apply Prod.ext
    all_goals
      try { simp [Function.iterate_succ_apply',packet_formula,move,turns,hf0,hb0,
        -finRotate_apply,-finRotate_symm_apply] }
    all_goals
      funext y
      by_cases h : y = x <;>
        by_cases hf : y = finRotate n x <;>
          by_cases hb : y = (finRotate n).symm x <;>
            simp [h,hf,hb,hf0,hb0,Ne.symm hf0,Ne.symm hb0,
              Function.iterate_succ_apply',packet_formula,move,turns,
              -finRotate_apply,-finRotate_symm_apply]
    all_goals split_ifs <;> aesop

theorem saturated_four_displacement {n : ℕ} (b : Bool) (s : OnePacket n) :
    displacement (explicitRule 4 b) s 4 = 0 := by
  cases hd : s.1.2 <;>
    simp [displacement,Finset.sum_range_succ,packet_formula,turns,hd,
      Function.iterate_succ_apply',move,-finRotate_apply,-finRotate_symm_apply]

/-- Frozen markers retain their supplied layout exactly. -/
def staticStep {n : ℕ} (s : OnePacket n) : OnePacket n :=
  ((move s.1.1 (xor s.1.2 (s.2 s.1.1)),xor s.1.2 (s.2 s.1.1)),s.2)

theorem static_packet_step {n : ℕ} (b : Bool) :
    packetStep (n := n) (explicitRule 0 b) = staticStep := by
  funext s
  rw [packet_formula]
  apply Prod.ext
  · rfl
  · funext x
    by_cases hx : x = s.1.1 <;> simp [staticStep,hx]

/-- Recurrence with a specified native average, not restoration to the same perturbed orbit. -/
def RecursWithAverage {n : ℕ} (f : Rule) (s : OnePacket n) (q : ℚ) : Prop :=
  ∃ t > 0, (packetStep f)^[t] s = s ∧ average (nativeReversals f s t) t = q

theorem average_half (r t : ℕ) (ht : 0 < t) (h : 2*r = t) : average r t = 43/2 := by
  have hq : (t : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have he : (2 : ℚ)*r = t := by exact_mod_cast h
  change (43 : ℚ)*r/t = 43/2
  rw [div_eq_iff hq]
  linarith

theorem recurrent_passive {n : ℕ} (b : Bool) (s : OnePacket n) :
    RecursWithAverage (explicitRule 1 b) s 0 := by
  obtain ⟨t,ht,hc⟩ := packet_periodic _ (explicit_admissible 1 b) s
  refine ⟨t,ht,hc,?_⟩
  simp [average,passive_reversals]

theorem recurrent_half_two {n : ℕ} (b : Bool) (s : OnePacket n) :
    RecursWithAverage (explicitRule 2 b) s (43/2) := by
  obtain ⟨t,ht,hc⟩ := packet_periodic _ (explicit_admissible 2 b) s
  exact ⟨t,ht,hc,average_half _ _ ht (closed_half_rate_two b s t hc)⟩

theorem recurrent_half_three {n : ℕ} (b : Bool) (s : OnePacket n) :
    RecursWithAverage (explicitRule 3 b) s (43/2) := by
  obtain ⟨t,ht,hc⟩ := packet_periodic _ (explicit_admissible 3 b) s
  exact ⟨t,ht,hc,average_half _ _ ht (closed_half_rate_three b s t hc)⟩

theorem recurrent_saturated {n : ℕ} (b : Bool) (s : OnePacket n) :
    RecursWithAverage (explicitRule 4 b) s 43 := by
  refine ⟨4,by norm_num,saturated_four_return b s,?_⟩
  rw [saturated_reversals]
  norm_num [average,E8Substrate.E8Values.Delta,E8Substrate.E8Values.Delta_eq]

def perturbMarker {n : ℕ} (s : OnePacket n) (x : Fin n) : OnePacket n :=
  (s.1,fun y => if y = x then !s.2 y else s.2 y)

/-- All-state rate theorems apply at every phase and after every one-marker perturbation. -/
theorem rate_robustness {n : ℕ} (f : Rule) (q : ℚ)
    (h : ∀ s : OnePacket n, RecursWithAverage f s q) (s : OnePacket n) (t : ℕ) (x : Fin n) :
    RecursWithAverage f (perturbMarker ((packetStep f)^[t] s) x) q := h _

/-- Corrected at-rest cycle test; the average is over Delta updates, not over one return. -/
def RestingAtRate {n : ℕ} (f : Rule) (s : OnePacket n) (q : ℚ) : Prop :=
  ∃ t > 0, (packetStep f)^[t] s = s ∧ displacement f s t = 0 ∧
    average (nativeReversals f s t) t = q

def MarkerRateRobust {n : ℕ} (f : Rule) (s : OnePacket n) (q : ℚ) : Prop :=
  ∀ t x, RecursWithAverage f (perturbMarker ((packetStep f)^[t] s) x) q

theorem saturated_resting {n : ℕ} (b : Bool) (s : OnePacket n) :
    RestingAtRate (explicitRule 4 b) s 43 := by
  refine ⟨4,by norm_num,saturated_four_return b s,saturated_four_displacement b s,?_⟩
  rw [saturated_reversals]
  norm_num [average,E8Substrate.E8Values.Delta,E8Substrate.E8Values.Delta_eq]

theorem saturated_marker_robust {n : ℕ} (b : Bool) (s : OnePacket n) :
    MarkerRateRobust (explicitRule 4 b) s 43 :=
  rate_robustness _ _ (recurrent_saturated b) s

/-- Marker-free static input remains marker-free and keeps its native direction. -/
theorem cleared_trace {n : ℕ} (x : Fin n) (t : ℕ) :
    staticStep^[t] ((x,false),fun _ => false) = (((finRotate n)^[t] x,false),fun _ => false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

theorem cleared_reversals {n : ℕ} (b : Bool) (x : Fin n) (t : ℕ) :
    nativeReversals (explicitRule 0 b) ((x,false),fun _ => false) t = 0 := by
  unfold nativeReversals
  rw [static_packet_step,reversals_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [cleared_trace,cleared_trace]
  rfl

/-- Unlike a raw cycle count, the common-window average has a period-independent 1D bound. -/
theorem native_average_bound {n : ℕ} (f : Rule) (s : OnePacket n) (t : ℕ) (ht : 0 < t) :
    average (nativeReversals f s t) t ≤ 43 := by
  have hr := reversals_le_ticks (packetStep f) (fun a => a.1.2) s t
  have hq : (0 : ℚ) < t := by exact_mod_cast ht
  have he : (nativeReversals f s t : ℚ) ≤ t := by exact_mod_cast hr
  change (43 : ℚ)*(nativeReversals f s t : ℚ)/t ≤ 43
  apply (div_le_iff₀ hq).mpr
  linarith

/-- AND and OR both give the static-marker collision when their scalar guard is retained. -/
theorem and_or_marker_embeddings : ∀ m : Bool,
    RingReceiver.exchange true (m,false) = m ∧ RingReceiver.exchange false (m,true) = m := by decide +kernel

theorem static_receiver_collision : ∀ either a b p,
    (explicitRule 0 false (p,RingReceiver.exchange either (a,b))).1 =
      LocalController.applyGuard (fun _ => RingReceiver.exchange either (a,b)) p := by decide +kernel

/-- In the fixed OR marker chart, AND always bypasses. Its identity collision
fails the frozen-marker clause at marker=1; this is a chart restriction, not a PM selection. -/
theorem and_in_or_chart : ∀ m p,
    LocalController.applyGuard (fun _ => RingReceiver.exchange false (m,false)) p = p := by
  decide +kernel

theorem fixed_or_chart_and_excluded : ¬ Admissible (Equiv.refl Site) := by decide +kernel

/-- Winding at n=43 is unnecessary to exclude mean one for the nonstatic kinds. -/
theorem nonstatic_no_unit_average {n : ℕ} (k : Fin 5) (hk : k ≠ 0) (b : Bool) (s : OnePacket n) :
    ¬ RecursWithAverage (explicitRule k b) s 1 := by
  rintro ⟨t,ht,hc,ha⟩
  fin_cases k
  · exact hk rfl
  · change average (nativeReversals (explicitRule 1 b) s t) t = 1 at ha
    rw [passive_reversals] at ha
    norm_num [average] at ha
  · change average (nativeReversals (explicitRule 2 b) s t) t = 1 at ha
    have he := average_half _ _ ht (closed_half_rate_two b s t hc)
    rw [ha] at he
    norm_num at he
  · change average (nativeReversals (explicitRule 3 b) s t) t = 1 at ha
    have he := average_half _ _ ht (closed_half_rate_three b s t hc)
    rw [ha] at he
    norm_num at he
  · change average (nativeReversals (explicitRule 4 b) s t) t = 1 at ha
    rw [saturated_reversals] at ha
    have hq : (t : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
    norm_num [average,E8Substrate.E8Values.Delta,E8Substrate.E8Values.Delta_eq,hq] at ha

end ParticleSubstrate.ClassicalLimit


namespace ParticleSubstrate.ClassicalLimit

def mirror43 : OnePacket 43 := ((0,false),fun x => decide (x = 0))
def clear43 : OnePacket 43 := ((0,false),fun _ => false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mirror43_return (b : Bool) : (packetStep (explicitRule 0 b))^[86] mirror43 = mirror43 := by
  rw [static_packet_step]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mirror43_minimal (b : Bool) : ∀ t : Fin 86, 0 < t.val →
    (packetStep (explicitRule 0 b))^[t.val] mirror43 ≠ mirror43 := by
  rw [static_packet_step]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mirror43_reversals (b : Bool) : nativeReversals (explicitRule 0 b) mirror43 86 = 2 := by
  unfold nativeReversals
  rw [static_packet_step]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mirror43_rest (b : Bool) : displacement (explicitRule 0 b) mirror43 86 = 0 := by
  unfold displacement
  rw [static_packet_step]
  decide +kernel

theorem mirror43_average (b : Bool) : average (nativeReversals (explicitRule 0 b) mirror43 86) 86 = 1 := by
  rw [mirror43_reversals]
  norm_num [average,E8Substrate.E8Values.Delta,E8Substrate.E8Values.Delta_eq]

theorem remove_mirror : perturbMarker mirror43 0 = clear43 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clear43_observations (b : Bool) :
    (packetStep (explicitRule 0 b))^[43] clear43 = clear43 ∧
    nativeReversals (explicitRule 0 b) clear43 43 = 0 ∧
    displacement (explicitRule 0 b) clear43 43 = 43 := by
  unfold nativeReversals displacement
  rw [static_packet_step]
  decide +kernel

theorem mirror43_resting (b : Bool) : RestingAtRate (explicitRule 0 b) mirror43 1 :=
  ⟨86,by norm_num,mirror43_return b,mirror43_rest b,mirror43_average b⟩

end ParticleSubstrate.ClassicalLimit

namespace ParticleSubstrate.ClassicalLimit.Timed
open ParticleSubstrate.ClassicalLimit
abbrev Phase := Fin 43
abbrev Table := Phase → Rule
abbrev State (n : ℕ) := Phase × ClassicalLimit.State n
abbrev Packet (n : ℕ) := Phase × OnePacket n

def Admissible (r : Table) : Prop := ∀ t, ClassicalLimit.Admissible (r t)

def tick (n : ℕ) (r : Table) : Equiv.Perm (State n) :=
  (Equiv.prodCongrRight fun t => ClassicalLimit.tick n (r t)).trans
    (Equiv.prodCongr (finRotate 43) (Equiv.refl _))

def packetStep {n : ℕ} (r : Table) (s : Packet n) : Packet n :=
  (finRotate 43 s.1,ClassicalLimit.packetStep (r s.1) s.2)

def embed {n : ℕ} (s : Packet n) : State n := (s.1,ClassicalLimit.embed s.2)

theorem realizes_tick {n : ℕ} (r : Table) (h : Admissible r) (s : Packet n) :
    tick n r (embed s) = embed (packetStep r s) := by
  apply Prod.ext
  · rfl
  · exact packetStep_realizes_tick _ (h s.1) s.2

def reversals {n : ℕ} (r : Table) (s : Packet n) (t : ℕ) : ℕ :=
  ClassicalLimit.reversals (packetStep r) (fun s => s.2.1.2) s t

def displacement {n : ℕ} (r : Table) (s : Packet n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if (packetStep r ((packetStep r)^[j] s)).2.1.2 then -1 else 1

/-- Reverse local scattering when the clock reading is negated. -/
def InversePaired (r : Table) : Prop := ∀ t z, r (-t) (r t z) = z

def swapStreams {n : ℕ} (s : ClassicalLimit.State n) : ClassicalLimit.State n :=
  fun x => exchangeStreams (s x)

theorem swapStreams_involutive {n : ℕ} : Function.Involutive (swapStreams (n := n)) := by
  intro s; funext x; rfl

theorem swap_scatter {n : ℕ} (f : Rule) (h : ClassicalLimit.Admissible f) (s : ClassicalLimit.State n) :
    swapStreams (scatter n f s) = scatter n f (swapStreams s) := by
  funext x
  exact (h.2.2.1 (s x)).symm

theorem swap_stream {n : ℕ} (s : ClassicalLimit.State n) :
    swapStreams (stream n s) = (stream n).symm (swapStreams s) := rfl

/-- Chart-corrected time reversal; the phase action is exactly t -> -t. -/
def timeReverse {n : ℕ} (r : Table) (s : State n) : State n :=
  (-s.1,scatter n (r s.1) (swapStreams s.2))

theorem reverse_involutive {n : ℕ} (r : Table) (ha : Admissible r) (hr : InversePaired r) :
    Function.Involutive (timeReverse (n := n) r) := by
  rintro ⟨t,s⟩
  apply Prod.ext
  · simp [timeReverse]
  · change scatter n (r (-t)) (swapStreams (scatter n (r t) (swapStreams s))) = s
    rw [swap_scatter _ (ha t),swapStreams_involutive]
    funext x
    exact hr t (s x)

/-- Exact reversing identity for the native shift/scatter clock update. -/
theorem reverse_tick {n : ℕ} (r : Table) (ha : Admissible r) (hr : InversePaired r) (s : State n) :
    tick n r (timeReverse r (tick n r s)) = timeReverse r s := by
  rcases s with ⟨t,s⟩
  have hp : finRotate 43 (-(finRotate 43 t)) = -t := by
    simp [finRotate_apply,neg_add_rev,add_comm]
  apply Prod.ext
  · exact hp
  · change stream n (scatter n (r (-(finRotate 43 t)))
      (scatter n (r (finRotate 43 t)) (swapStreams (stream n (scatter n (r t) s))))) =
      scatter n (r t) (swapStreams s)
    have hc (u : ClassicalLimit.State n) :
        scatter n (r (-(finRotate 43 t))) (scatter n (r (finRotate 43 t)) u) = u := by
      funext x; exact hr (finRotate 43 t) (u x)
    rw [hc,swap_stream,Equiv.apply_symm_apply,swap_scatter _ (ha t)]

/-- A literal commuting action would already contradict the native phase advance. -/
theorem negation_does_not_commute_with_advance :
    -(finRotate 43 (0 : Phase)) ≠ finRotate 43 (-(0 : Phase)) := by decide +kernel

/-- Explicit marker-independent phase-gate subclass, not the general table space. -/
def gateTable (s : Finset Phase) (t : Phase) : Rule := explicitRule (if t ∈ s then 4 else 1) false

theorem gate_admissible (s : Finset Phase) : Admissible (gateTable s) := by
  intro t; exact explicit_admissible _ _

theorem gate_involutions : ∀ (k : Fin 5), (k = 1 ∨ k = 4) →
    ∀ z, explicitRule k false (explicitRule k false z) = z := by decide +kernel

theorem gate_inverse_paired (s : Finset Phase) (h : ClassicalLimit.PhaseReading.Invariant s) :
    InversePaired (gateTable s) := by
  intro t z
  have hm : -t ∈ s ↔ t ∈ s := (h t).symm
  by_cases ht : t ∈ s
  · simp only [gateTable,ht,hm.mpr ht,ite_true]
    exact gate_involutions 4 (Or.inr rfl) z
  · have hn : -t ∉ s := fun hn => ht (hm.mp hn)
    simp only [gateTable,ht,hn,ite_false]
    exact gate_involutions 1 (Or.inl rfl) z

/-- At every site only the native phase determines the turn, never the marker value. -/
theorem gate_single_output (s : Finset Phase) (t : Phase) (d m : Bool) :
    gateTable s t (single d m) = single (xor d (decide (t ∈ s))) (!m) := by
  by_cases ht : t ∈ s <;> cases d <;> cases m <;>
    simp [gateTable,ht,explicitRule,ruleFunction,single]

/-- Closed form derived from the native site permutation, not a new dynamics assumption. -/
theorem gate_packet_formula {n : ℕ} (g : Finset Phase) (t : Phase) (x : Fin n) (d : Bool)
    (m : Fin n → Bool) :
    packetStep (gateTable g) (t,((x,d),m)) =
      (finRotate 43 t,((move x (xor d (decide (t ∈ g))),xor d (decide (t ∈ g))),
        fun y => if y = x then !m x else m y)) := by
  unfold packetStep ClassicalLimit.packetStep
  rw [gate_single_output]
  rfl

def markerOffset {n : ℕ} (v : Fin n → Bool) (s : Packet n) : Packet n :=
  (s.1,(s.2.1,fun x => xor (s.2.2 x) (v x)))

theorem step_offset {n : ℕ} (g : Finset Phase) (v : Fin n → Bool) (s : Packet n) :
    packetStep (gateTable g) (markerOffset v s) = markerOffset v (packetStep (gateTable g) s) := by
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [markerOffset,gate_packet_formula]
    · funext y
      by_cases hy : y = x <;> cases hm : m x <;> cases hv : v x <;>
        simp [markerOffset,gate_packet_formula,hy,hm,hv]

theorem iterate_offset {n : ℕ} (g : Finset Phase) (v : Fin n → Bool) (s : Packet n) (t : ℕ) :
    (packetStep (gateTable g))^[t] (markerOffset v s) =
      markerOffset v ((packetStep (gateTable g))^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,step_offset,Function.iterate_succ_apply']

end ParticleSubstrate.ClassicalLimit.Timed

namespace ParticleSubstrate.ClassicalLimit.SingleGate
open ParticleSubstrate.ClassicalLimit ParticleSubstrate.ClassicalLimit.Timed

abbrev Phase := ClassicalLimit.Timed.Phase

def gates : Finset Phase := {0}
def rule : Table := gateTable gates

theorem gate_invariant : ClassicalLimit.PhaseReading.Invariant gates := by decide +kernel

theorem native_trial_guard : ∀ t : Phase,
    decide (t ∈ gates) = ClockedRootTrials.fire (true,false) t := by decide +kernel

theorem rule_admissible : ClassicalLimit.Timed.Admissible rule := gate_admissible gates

theorem rule_inverse_paired : InversePaired rule := gate_inverse_paired gates gate_invariant

abbrev Heading := Phase × Bool

def heading {n : ℕ} (s : Packet n) : Heading := (s.1,s.2.1.2)

def headingStep (h : Heading) : Heading := (finRotate 43 h.1,xor h.2 (decide (h.1 = 0)))

theorem heading_step {n : ℕ} (s : Packet n) :
    heading (Timed.packetStep rule s) = headingStep (heading s) := by
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  rw [show rule = gateTable gates from rfl,gate_packet_formula]
  simp [heading,headingStep,gates]
  rfl

theorem heading_iterate {n : ℕ} (s : Packet n) (t : ℕ) :
    heading ((Timed.packetStep rule)^[t] s) = headingStep^[t] (heading s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',heading_step,ih,Function.iterate_succ_apply']

def headingTurns (h : Heading) (t : ℕ) : ℕ := ClassicalLimit.reversals headingStep Prod.snd h t

def headingDisplacement (h : Heading) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if (headingStep^[j+1] h).2 then -1 else 1

theorem native_turns_heading {n : ℕ} (s : Packet n) (t : ℕ) :
    ClassicalLimit.Timed.reversals rule s t = headingTurns (heading s) t := by
  unfold ClassicalLimit.Timed.reversals headingTurns
  rw [ClassicalLimit.reversals_eq_sum,ClassicalLimit.reversals_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (if (heading ((Timed.packetStep rule)^[j+1] s)).2 ≠
    (heading ((Timed.packetStep rule)^[j] s)).2 then 1 else 0) = _
  rw [heading_iterate,heading_iterate]

theorem native_displacement_heading {n : ℕ} (s : Packet n) (t : ℕ) :
    ClassicalLimit.Timed.displacement rule s t = headingDisplacement (heading s) t := by
  unfold ClassicalLimit.Timed.displacement headingDisplacement
  apply Finset.sum_congr rfl
  intro j _
  rw [← Function.iterate_succ_apply' (Timed.packetStep rule) j s]
  change (if (heading ((Timed.packetStep rule)^[j+1] s)).2 then -1 else 1) = _
  rw [heading_iterate]

/-- A bounded native heading potential; its one-step change is the streamed velocity. -/
def positionPotential (h : Heading) : ℤ :=
  if h.2 then (if h.1 = 0 then -43 else -(h.1.val : ℤ))
  else if h.1 = 0 then 0 else (h.1.val : ℤ)-43

theorem potential_bounds : ∀ h : Heading, -43 ≤ positionPotential h ∧ positionPotential h ≤ 0 := by
  decide +kernel

theorem velocity_potential : ∀ h : Heading,
    positionPotential (headingStep h)-positionPotential h =
      (if (headingStep h).2 then -1 else 1) := by decide +kernel

theorem displacement_potential (h : Heading) (t : ℕ) :
    headingDisplacement h t = positionPotential (headingStep^[t] h)-positionPotential h := by
  induction t with
  | zero => simp [headingDisplacement]
  | succ t ih =>
    have hs : headingDisplacement h (t+1) = headingDisplacement h t +
        (if (headingStep^[t+1] h).2 then -1 else 1) := by
      simp only [headingDisplacement,Finset.sum_range_succ]
    have hv := velocity_potential (headingStep^[t] h)
    rw [hs,ih,Function.iterate_succ_apply']
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_heading_certificate : ∀ h : Heading,
    headingStep^[43] h = (h.1,!h.2) ∧ headingStep^[86] h = h ∧
      headingTurns h 43 = 1 ∧ headingTurns h 86 = 2 := by decide +kernel

theorem heading_certificate (h : Heading) :
    headingStep^[43] h = (h.1,!h.2) ∧ headingStep^[86] h = h ∧
    headingTurns h 43 = 1 ∧ headingTurns h 86 = 2 ∧ headingDisplacement h 86 = 0 := by
  have hc := finite_heading_certificate h
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,?_⟩
  rw [displacement_potential,hc.2.1]
  omega

/-- All-time localization on the unwrapped ring, not just zero winding at return. -/
theorem excursion_certificate (h : Heading) (t : ℕ) : |headingDisplacement h t| ≤ 43 := by
  rw [displacement_potential]
  have hi := potential_bounds h
  have hf := potential_bounds (headingStep^[t] h)
  rw [abs_le]
  omega

theorem localization_bound {n : ℕ} (s : Packet n) (t : ℕ) :
    |ClassicalLimit.Timed.displacement rule s t| ≤ 43 := by
  rw [native_displacement_heading]
  exact excursion_certificate _ _

/-- Compact form used for the native finite certificate; equality to Timed.packetStep is proved. -/
def simpleStep {n : ℕ} (s : Packet n) : Packet n :=
  let d := xor s.2.1.2 (decide (s.1 = 0))
  (finRotate 43 s.1,((move s.2.1.1 d,d),fun y => if y = s.2.1.1 then !s.2.2 y else s.2.2 y))

theorem native_simple {n : ℕ} : (Timed.packetStep rule : Packet n → Packet n) = simpleStep := by
  funext s
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  rw [show rule = gateTable gates from rfl,gate_packet_formula]
  simp [simpleStep,gates]
  funext y
  by_cases hy : y = x <;> simp [hy]

def initial (d : Bool) : Packet 43 := (0,((0,d),fun _ => false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zero_return : ∀ d, (Timed.packetStep rule)^[86] (initial d) = initial d := by
  rw [native_simple]
  decide +kernel

/-- Translations and marker XOR offsets preserve the native gate dynamics. -/
def translated {n : ℕ} [NeZero n] (a : Fin n) (s : Packet n) : Packet n :=
  (s.1,((s.2.1.1+a,s.2.1.2),fun y => s.2.2 (y-a)))

theorem step_translate {n : ℕ} [NeZero n] (a : Fin n) (s : Packet n) :
    Timed.packetStep rule (translated a s) = translated a (Timed.packetStep rule s) := by
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp [translated,rule,gate_packet_formula,move,finRotate_apply,finRotate_symm_apply,
        apply_ite,add_assoc,add_comm,sub_eq_add_neg]
    · funext y
      simp [translated,rule,gate_packet_formula,sub_eq_iff_eq_add]

theorem iterate_translate {n : ℕ} [NeZero n] (a : Fin n) (s : Packet n) (t : ℕ) :
    (Timed.packetStep rule)^[t] (translated a s) = translated a ((Timed.packetStep rule)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,step_translate,Function.iterate_succ_apply']

theorem phase_zero_return (s : Packet 43) (hp : s.1 = 0) : (Timed.packetStep rule)^[86] s = s := by
  rcases s with ⟨t,⟨⟨x,d⟩,m⟩⟩
  change t = 0 at hp
  subst t
  have h := congrArg (markerOffset m) (congrArg (translated x) (zero_return d))
  rw [← iterate_translate] at h
  change markerOffset m ((Timed.packetStep (gateTable gates))^[86] (translated x (initial d))) = _ at h
  rw [← iterate_offset] at h
  have hz : markerOffset m (translated x (initial d)) = (0,((x,d),m)) := by
    simp [translated,markerOffset,initial]
  rw [hz] at h
  exact h

theorem native_phase_trace {n : ℕ} (s : Packet n) (t : ℕ) :
    ((Timed.packetStep rule)^[t] s).1 = (finRotate 43)^[t] s.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change finRotate 43 (((Timed.packetStep rule)^[t] s).1) = _
    rw [ih,Function.iterate_succ_apply']

theorem packet_injective {n : ℕ} : Function.Injective (Timed.packetStep rule : Packet n → Packet n) := by
  intro s t h
  have he : ClassicalLimit.Timed.embed (Timed.packetStep rule s) = ClassicalLimit.Timed.embed (Timed.packetStep rule t) := congrArg _ h
  rw [← realizes_tick rule rule_admissible,← realizes_tick rule rule_admissible] at he
  have hz := (ClassicalLimit.Timed.tick n rule).injective he
  apply Prod.ext
  · exact congrArg (fun u : ClassicalLimit.Timed.State n => u.1) hz
  · exact ClassicalLimit.embed_injective (congrArg (fun u : ClassicalLimit.Timed.State n => u.2) hz)

set_option maxRecDepth 100000 in
theorem phase_preimage_zero : ∀ t u : Phase, (finRotate 43)^[t.val] u = t → u = 0 := by decide +kernel

/-- Every phase offset is included, via the native reversible clock update. -/
theorem full_return (s : Packet 43) : (Timed.packetStep rule)^[86] s = s := by
  have hi : Function.Injective ((Timed.packetStep rule : Packet 43 → Packet 43)^[s.1.val]) :=
    packet_injective.iterate s.1.val
  have hs := Finite.surjective_of_injective hi
  obtain ⟨q,hq⟩ := hs s
  have hp : q.1 = 0 := phase_preimage_zero s.1 q.1
    ((native_phase_trace q s.1.val).symm.trans (congrArg Prod.fst hq))
  calc
    (Timed.packetStep rule)^[86] s = (Timed.packetStep rule)^[86] ((Timed.packetStep rule)^[s.1.val] q) := by rw [hq]
    _ = (Timed.packetStep rule)^[s.1.val] ((Timed.packetStep rule)^[86] q) := by
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm]
    _ = s := by rw [phase_zero_return q hp,hq]

theorem unit_cycle (s : Packet 43) :
    (Timed.packetStep rule)^[86] s = s ∧ ClassicalLimit.Timed.reversals rule s 86 = 2 ∧
      ClassicalLimit.Timed.displacement rule s 86 = 0 ∧ average (ClassicalLimit.Timed.reversals rule s 86) 86 = 1 := by
  have hh := heading_certificate (heading s)
  refine ⟨full_return s,?_,?_,?_⟩
  · rw [native_turns_heading]; exact hh.2.2.2.1
  · rw [native_displacement_heading]; exact hh.2.2.2.2
  · rw [native_turns_heading,hh.2.2.2.1]
    norm_num [average,E8Substrate.E8Values.Delta,E8Substrate.E8Values.Delta_eq]

/-- Arbitrary marker perturbations, positions, directions and phase-offset starts are included. -/
theorem marker_phase_robust (s : Packet 43) (m : Fin 43 → Bool) (t : Phase) :
    average (ClassicalLimit.Timed.reversals rule (t,(s.2.1,m)) 86) 86 = 1 := (unit_cycle _).2.2.2

end ParticleSubstrate.ClassicalLimit.SingleGate
