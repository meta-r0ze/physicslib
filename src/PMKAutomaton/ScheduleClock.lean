import PMSubstrate.Vacuum
import PMKAutomaton.ClockPhaseSymmetry

/-!
# Serialized substrate schedules and conditional local observations

ClockPostulates.schedule bounds idle runs and reconstructs their indexed gap
vector. It supplies neither an E8 channel-to-receiver action nor a time-indexed
observable at an occupied site. The schedules below test that missing interface.
They add no per-site clock register. Tick time is an argument of the rule.

All eleven-element gap placements satisfy the existing clock postulates.
The first-eleven placement in e8_clock is an existence witness, not a selection
or an identification of Fin 32 with the machine's channel/root states.
The two exhibited orders below even admit the same finite label reversal,
but that reversal has not been identified with an E8 channel action.
-/
noncomputable section
namespace PMKAutomaton.ScheduleClock
abbrev Label := Fin 32
abbrev Phase := Fin 43
abbrev Observation := Option Label

def phaseOf (n : ℕ) : Phase := ⟨n % 43,Nat.mod_lt _ (by decide)⟩

def gaps (s : Finset Label) : Label → ℕ := fun i => if i ∈ s then 1 else 0

theorem gap_sum (s : Finset Label) : ∑ i, gaps s i = s.card := by
  simp [gaps]

/-- The schedule clause for one GIVEN indexed profile; unlike an existential
ClockPostulates proof, this statement retains the chosen profile. -/
def ScheduleClause (g : Label → ℕ) : Prop :=
  ∃ k : ℕ, (∀ i, g i ≤ k) ∧
    Set.InjOn PMSubstrate.Sectors.obs {g : Label → ℕ | ∀ i, g i ≤ k} ∧
    43 = PMSubstrate.Sectors.period g

theorem placement_clause (s : Finset Label) (hs : s.card = 11) : ScheduleClause (gaps s) := by
  refine ⟨1,?_,?_,?_⟩
  · intro i; simp only [gaps]; split_ifs <;> omega
  · exact (PMSubstrate.Sectors.obs_injOn_iff (by omega) 1).mpr le_rfl
  · simp [PMSubstrate.Sectors.period,gap_sum,hs]

theorem profile_classification (g : Label → ℕ) :
    ScheduleClause g ↔ ∃ s : Finset Label, s.card = 11 ∧ g = gaps s := by
  constructor
  · rintro ⟨k,hb,hi,hp⟩
    have hk := (PMSubstrate.Sectors.obs_injOn_iff (by omega) k).mp hi
    let s : Finset Label := Finset.univ.filter fun i => g i = 1
    have he : g = gaps s := by
      funext i
      have hle := (hb i).trans hk
      simp only [gaps,s,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs with h <;> omega
    refine ⟨s,?_,he⟩
    rw [he] at hp
    simp only [PMSubstrate.Sectors.period,gap_sum] at hp
    omega
  · rintro ⟨s,hs,rfl⟩; exact placement_clause s hs

/-- No placement is selected by the current clock postulates. -/
theorem every_placement_clock (s : Finset Label) (hs : s.card = 11) :
    PMSubstrate.Vacuum.ClockPostulates PMSubstrate.Vacuum.e8 43 := by
  refine ⟨PMSubstrate.Vacuum.e8_clock.plane,?_⟩
  rw [PMSubstrate.Channels.channel_total]
  refine ⟨1,gaps s,?_,?_,?_⟩
  · intro i; simp only [gaps]; split_ifs <;> omega
  · exact (PMSubstrate.Sectors.obs_injOn_iff (by omega) 1).mpr le_rfl
  · simp [PMSubstrate.Sectors.period,gap_sum,hs]

def placements : Finset (Finset Label) := Finset.univ.powersetCard 11

theorem placement_count : placements.card = 129024480 := by
  rw [placements,Finset.card_powersetCard]
  norm_num only [Finset.card_univ,Fintype.card_fin]
  decide +kernel

/-- Serialization chooses the displayed cyclic order on Fin 32. -/
def serialized (s : Finset Label) : List Observation :=
  (List.ofFn (fun i : Label => i)).flatMap fun i =>
    if i ∈ s then [some i,none] else [some i]

def first : Finset Label := Finset.univ.filter fun i => i.val < 11

def spread : Finset Label := {1,3,5,7,9,11,13,15,27,29,31}

theorem example_cards : first.card = 11 ∧ spread.card = 11 := by decide +kernel

/-- These are exactly the gap values used by e8_clock's witness. -/
theorem first_gap : ∀ i : Label, gaps first i = if i.val < 11 then 1 else 0 := by decide +kernel

theorem example_lengths : (serialized first).length = 43 ∧ (serialized spread).length = 43 := by decide +kernel

/-- The origins 11 and 8 put the reflection-fixed idle at phase zero.
Neither origin is selected by ClockPostulates.schedule. -/
def read (s : Finset Label) (origin : Phase) (t : Phase) : Observation :=
  (serialized s).getD (t+origin).val none

def firstRead : Phase → Observation := read first 11
def spreadRead : Phase → Observation := read spread 8

def reverseLabel (c : Label) : Label := 11-c

theorem reverse_label_involutive : Function.Involutive reverseLabel := by
  intro c; simp [reverseLabel]

theorem reverse_label_no_fixed : ∀ c, reverseLabel c ≠ c := by decide +kernel

/-- Covariance of the two TEST words under a supplied Fin-32 label action.
This is not an action of ClockSymmetry.Weyl on substrate channels. -/
theorem example_reversal :
    (∀ t, firstRead (-t) = (firstRead t).map reverseLabel) ∧
    (∀ t, spreadRead (-t) = (spreadRead t).map reverseLabel) := by decide +kernel

theorem zero_is_idle : firstRead 0 = none ∧ spreadRead 0 = none := by decide +kernel

/-- No fixed active label can occupy a reflection-fixed phase under this action. -/
theorem fixed_phase_idle (w : Phase → Observation)
    (h : ∀ t, w (-t) = (w t).map reverseLabel) : w 0 = none := by
  have hz := h 0
  cases hw : w 0 with
  | none => rfl
  | some c =>
    simp only [neg_zero,hw,Option.map_some,Option.some.injEq] at hz
    exact False.elim (reverse_label_no_fixed c hz.symm)

/-- The gap vector is constant in time; its reconstruction does not locate phase. -/
theorem gap_vector_not_phase_reader (g : Label → ℕ) :
    ¬ ∃ decode : (Label → Bool) → Phase,
      ∀ t : Phase, decode (PMSubstrate.Sectors.obs g) = t := by
  rintro ⟨decode,h⟩
  have he : (0 : Phase) = 1 := (h 0).symm.trans (h 1)
  norm_num at he

def window {A : Type*} (w : Phase → A) (length : ℕ) (t : Phase) : Fin length → A :=
  fun j => w (t+phaseOf j.val)

def Reads {A : Type*} (w : Phase → A) (length : ℕ) : Prop :=
  Function.Injective (window w length)

instance {A : Type*} [DecidableEq A] (w : Phase → A) (length : ℕ) :
    Decidable (Reads w length) := inferInstanceAs (Decidable (Function.Injective _))

theorem reads_mono {A : Type*} (w : Phase → A) {m n : ℕ} (hm : m ≤ n)
    (h : Reads w m) : Reads w n := by
  intro t u he
  apply h
  funext j
  exact congrFun he (Fin.castLE hm j)

/-- A single idle cannot identify phase. Two adjacent labelled observations can,
if each active label has one phase and idles never occur consecutively. -/
theorem reads_two_of_unique (w : Phase → Observation)
    (hu : ∀ c t u, w t = some c → w u = some c → t = u)
    (hi : ∀ t, w t = none → w (t+1) ≠ none) : Reads w 2 := by
  intro t u he
  have h0 := congrFun he (0 : Fin 2)
  have h1 := congrFun he (1 : Fin 2)
  change w (t+0) = w (u+0) at h0
  change w (t+1) = w (u+1) at h1
  simp only [add_zero] at h0
  cases ht : w t with
  | some c => exact hu c t u ht (h0.symm.trans ht)
  | none =>
    cases hn : w (t+1) with
    | none => exact False.elim (hi t ht hn)
    | some c => exact add_right_cancel (hu c (t+1) (u+1) hn (h1.symm.trans hn))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem labelled_windows :
    Reads firstRead 2 ∧ ¬ Reads firstRead 1 ∧
    Reads spreadRead 2 ∧ ¬ Reads spreadRead 1 := by decide +kernel

/-- There is no spatial input: the proposed observation must be available
uniformly at the sites visited by the packet. This is the readout admission. -/
theorem observations_along_path {X : Type*} (w : Phase → Observation)
    (path : ℕ → X) (t : Phase) (length : ℕ) :
    (fun j : Fin length => (fun (_ : X) (u : Phase) => w u) (path j.val) (t+phaseOf j.val)) =
      window w length t := rfl

def active (w : Phase → Observation) : Phase → Bool := fun t => (w t).isSome

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem active_windows :
    Reads (active firstRead) 22 ∧ ¬ Reads (active firstRead) 21 ∧
    Reads (active spreadRead) 33 ∧ ¬ Reads (active spreadRead) 32 := by decide +kernel

/-- Active times in the exhibited first-eleven word, with its chosen origin. -/
def labelPhase (c : Label) : Phase := phaseOf (c.val+min c.val 11)-11

theorem own_slot : ∀ c t, firstRead t = some c ↔ t = labelPhase c := by decide +kernel

theorem own_phase_nonzero : ∀ c, labelPhase c ≠ 0 := by decide +kernel

theorem own_phase_reverse : ∀ c, labelPhase (reverseLabel c) = -labelPhase c := by decide +kernel

/-- Adjacent selected gaps distinguish placements under the dihedral action
of the active cyclic order. Arbitrary label permutations need not preserve it. -/
def adjacentGaps (s : Finset Label) : ℕ :=
  (Finset.univ.filter fun i => i ∈ s ∧ i+1 ∈ s).card

theorem examples_differ : adjacentGaps first = 10 ∧ adjacentGaps spread = 0 := by decide +kernel

/-- A rule family needs a channel operation, which the schedule postulate
itself does not supply. Empty slots mean identity LOCAL scattering here. -/
def localRule {A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (t : Phase) : Equiv.Perm A := (w t).elim (Equiv.refl _) operations

/-- Homogeneous, spatially radius-zero scattering; no per-site phase field. -/
def update {X A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (tick : ℕ) : Equiv.Perm (X → A) :=
  Equiv.piCongrRight fun _ => localRule w operations (phaseOf tick)

theorem update_local {X A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (tick : ℕ) (f g : X → A) (x : X) (h : f x = g x) :
    update w operations tick f x = update w operations tick g x := congrArg _ h

theorem update_reversible {X A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (tick : ℕ) : Function.Bijective (update (X := X) w operations tick : (X → A) → (X → A)) :=
  (update w operations tick).bijective

theorem update_periodic {X A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (tick : ℕ) : update (X := X) w operations (tick+43) = update w operations tick := by
  simp [update,phaseOf]

/-- Minimal means that no shorter temporal observation window is injective. -/
def MinimalReads {A : Type*} (w : Phase → A) (length : ℕ) : Prop :=
  Reads w length ∧ ∀ n, n < length → ¬ Reads w n

theorem minimal_of_previous {A : Type*} (w : Phase → A) (length : ℕ)
    (h : Reads w length) (hn : ¬ Reads w (length-1)) : MinimalReads w length := by
  refine ⟨h,?_⟩
  intro n hlt he
  exact hn (reads_mono w (by omega) he)

theorem minimal_labelled : MinimalReads firstRead 2 ∧ MinimalReads spreadRead 2 :=
  ⟨minimal_of_previous _ _ labelled_windows.1 labelled_windows.2.1,
    minimal_of_previous _ _ labelled_windows.2.2.1 labelled_windows.2.2.2⟩

theorem minimal_active : MinimalReads (active firstRead) 22 ∧ MinimalReads (active spreadRead) 33 :=
  ⟨minimal_of_previous _ _ active_windows.1 active_windows.2.1,
    minimal_of_previous _ _ active_windows.2.2.1 active_windows.2.2.2⟩

def pulse (a : Phase) : Phase → Bool := fun t => decide (t = a)

theorem pulse_translation (a t : Phase) (length : ℕ) :
    window (pulse a) length t = window (pulse 0) length (t-a) := by
  funext j
  simp only [window,pulse]
  simp only [show t-a+phaseOf j.val = (t+phaseOf j.val)-a by abel, sub_eq_zero]

theorem pulse_reads_iff (a : Phase) (length : ℕ) : Reads (pulse a) length ↔ Reads (pulse 0) length := by
  constructor
  · intro h t u he
    have hz : window (pulse a) length (t+a) = window (pulse a) length (u+a) := by
      calc
        _ = window (pulse 0) length t := by simpa using pulse_translation a (t+a) length
        _ = window (pulse 0) length u := he
        _ = _ := by simpa using (pulse_translation a (u+a) length).symm
    exact add_right_cancel (h hz)
  · intro h t u he
    have hz := (pulse_translation a t length).symm.trans (he.trans (pulse_translation a u length))
    simpa only [sub_add_cancel] using congrArg (fun v : Phase => v+a) (h hz)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pulse_zero_windows : Reads (pulse 0) 42 ∧ ¬ Reads (pulse 0) 41 := by decide +kernel

def ownObservation (c : Label) : Phase → Bool := fun t => decide (firstRead t = some c)

theorem own_observation_pulse (c : Label) : ownObservation c = pulse (labelPhase c) := by
  funext t
  simp [ownObservation,pulse,own_slot]

theorem minimal_own (c : Label) : MinimalReads (ownObservation c) 42 := by
  rw [own_observation_pulse]
  exact minimal_of_previous _ _ ((pulse_reads_iff _ _).mpr pulse_zero_windows.1)
    (fun h => pulse_zero_windows.2 ((pulse_reads_iff _ _).mp h))

/-- Label renaming cannot change idle positions. Even both existing descending
phase actions leave these two supplied schedules inequivalent. -/
theorem not_relabelled (reverse : Bool) (f : Label → Label) :
    ¬ ∀ t, (firstRead (if reverse then -t else t)).map f = spreadRead t := by
  intro h
  have he := h 2
  have hf : firstRead 2 = none ∧ firstRead (-2) = none ∧ spreadRead 2 = some 7 := by decide +kernel
  cases reverse <;> simp [hf.1,hf.2.1,hf.2.2] at he

/-- A single active channel can flip a local bit once per cycle. This is a
counterexample to confusing period of coefficients with return of state. -/
def flipOperation (c : Label) : Equiv.Perm Bool :=
  if c = 0 then Equiv.swap false true else Equiv.refl _

def bitRun : ℕ → Bool → Bool
  | 0,b => b
  | n+1,b => localRule firstRead flipOperation (phaseOf n) (bitRun n b)

set_option maxRecDepth 100000 in
theorem periodic_rule_not_state_return : bitRun 43 false = true := by decide +kernel

/-- A scheduled operation may preserve the same local vacuum in every slot. -/
theorem local_fixed {A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (a : A) (h : ∀ c, operations c a = a) (t : Phase) : localRule w operations t a = a := by
  unfold localRule
  cases w t with
  | none => rfl
  | some c => exact h c

def runFrom {A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (start : Phase) : ℕ → A → A
  | 0,a => a
  | n+1,a => localRule w operations (start+phaseOf n) (runFrom w operations start n a)

theorem fixed_history {A : Type*} (w : Phase → Observation) (operations : Label → Equiv.Perm A)
    (a : A) (h : ∀ c, operations c a = a) (start : Phase) (n : ℕ) :
    runFrom w operations start n a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runFrom,ih,local_fixed w operations a h]

/-- Even a complete finite local-state history need not reveal the scheduler.
An observable active-label event is additional data, not guaranteed by obs_injOn. -/
theorem no_fixed_history_reader {A : Type*} (w : Phase → Observation)
    (operations : Label → Equiv.Perm A) (a : A) (h : ∀ c, operations c a = a) (length : ℕ) :
    ¬ ∃ decode : (Fin length → A) → Phase, ∀ start,
      decode (fun j => runFrom w operations start j.val a) = start := by
  rintro ⟨decode,hd⟩
  have h0 := hd 0
  have h1 := hd 1
  simp only [fixed_history w operations a h] at h0 h1
  have he : (0 : Phase) = 1 := h0.symm.trans h1
  norm_num at he

/-- A causal two-sample reader uses the previous and current observations,
not a future event and not a run-length counter. -/
def pastTwo (w : Phase → Observation) (t : Phase) : Observation × Observation := (w (t-1),w t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem past_two_readers : Function.Injective (pastTwo firstRead) ∧
    Function.Injective (pastTwo spreadRead) := by decide +kernel

theorem zero_guard_from_past : ∀ t,
    pastTwo firstRead t = (some 5,none) ↔ t = 0 := by decide +kernel

/-- The literal first-eleven word starting with active label zero does NOT
have the clock's origin-fixing time reversal, under any label renaming. -/
theorem unshifted_first_not_reversed (f : Label → Label) :
    ¬ ∀ t, read first 0 (-t) = (read first 0 t).map f := by
  intro h
  have he := h 1
  have hc : read first 0 (-1) = some 31 ∧ read first 0 1 = none := by decide +kernel
  simp [hc.1,hc.2] at he

/-- Full clock-root scalar invariance cannot be imposed on this nonconstant
word. A covariant E8 action on the channel labels is a separate missing map. -/
theorem not_full_root_invariant :
    ¬ ∀ z, firstRead (ClockSites.site (ClockSymmetry.swapWeyl.val z)) =
      firstRead (ClockSites.site z) := by
  intro h
  have he := ClockPhaseSymmetry.full_root_invariance_constant firstRead h 1
  have hc : firstRead 1 = some 6 ∧ firstRead 0 = none := by decide +kernel
  simp [hc.1,hc.2] at he

end PMKAutomaton.ScheduleClock
