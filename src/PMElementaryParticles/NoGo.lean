import PMConstants.ProgramClasses
import PMKAutomaton.ClassicalLimit
import PMSubstrate.ClockScale
import PMElementaryParticles.ReversalEvents
import PMElementaryParticles.GluedExcursions
import PMElementaryParticles.RecordEncoding
import PMElementaryParticles.RecordCoordinates
import PMSubstrate.SpeciesFootprints
import PMSubstrate.DerivedParameters
import PersistenceMechanics.Requirements
import Mathlib.InformationTheory.Hamming

/-!
# Constraints from retired EP constructions

These counterexamples constrain future particle identification. They do not
select the amplitude generator, an energy reference or a particle identity.

The supplied-request ring can carry a preloaded generation code. One shared
reader then recovers it without acquiring fresh information each period.
Equal initial observations cannot reveal unequal generations. The old
ReadableReference and StrongMap predicates below are retained ONLY to state
these countermodels. They are not the current EP persistence contract.

An injective binary encoding does not select a Hamming metric: ordinary and
Gray charts give distances two and one to the same channel pair. A phase
measure of 2*pi is not a whole event count. A singleton ring footprint does
not equal either declared point-quark footprint. Ring predicates do not force
six separately priced pillar slots; equal scalar values do not fix ownership.

Nonzero root keys alone do not force a visit to key zero. Root-word length is
not its modular clock reading. A zero-key lattice point is not a typed packet
or an identified stationary vacuum. These are limits on inference, not a new
vacuum admission. The withdrawn 2026-11-23 flat baseline-Toll lead is not a physical fit to
retry. Its apparent +0.18-sigma agreement failed one common sign rule:
Capacity, Map and regulator signs were wrong; reversing all signs did not
repair Toll/Margin, and Protocol+Governor differed from the proposed muon
feedback by +226 sigma. Six pillar names and a residual supply no missing
charges. These historical comparison notes add no measured source value.

Full cycle parity lives in PMKAutomaton.ClassicalLimit. The one-site
nonclosure and conditional clock-scale counterexamples are retained below. See OVERVIEW's tried-and-retired table for history.
-/
noncomputable section
namespace PMElementaryParticles.NoGo
open PMSubstrate (Generation)
open PMKAutomaton.ClockRing PMKAutomaton.ClockAlignment PMKAutomaton.ClockSites
open PMElementaryParticles.EPSpine PMElementaryParticles.EPLabelGen
open PMElementaryParticles.IsolatedExcitation PMElementaryParticles.ProgramWitness
open PMElementaryParticles.HeavyFlipControl PMElementaryParticles.RingRates
open PMElementaryParticles.ReversalEvents PMConstants.PacketGaugeActions
open PMElementaryParticles.ControlledGluedRegister
open PMKAutomaton PMSubstrate.OccupancyCost PMSubstrate.E8Values
open PMSubstrate.SpeciesFootprints PersistenceMechanics.Requirements

/-- A word may change direction arbitrarily; each increment must be an admitted ring root. -/
theorem word_keeps_generation (z : V) (w : List V)
    (h : ∀ r ∈ w, r ∈ clockAxisRoots) : glueKey (z+w.sum) = glueKey z := by
  induction w generalizing z with
  | nil => simp
  | cons r w ih =>
    rw [List.sum_cons, ← add_assoc]
    exact (ih (z+r) (fun s hs => h s (by simp [hs]))).trans
      (step_keeps_generation z r (h r (by simp)))

theorem word_keeps_internal (z : V) (w : List V)
    (h : ∀ r ∈ w, r ∈ clockAxisRoots) : EPLabel.internalContent (z+w.sum) = EPLabel.internalContent z := by
  induction w generalizing z with
  | nil => simp
  | cons r w ih =>
    rw [List.sum_cons, ← add_assoc]
    exact (ih (z+r) (fun s hs => h s (by simp [hs]))).trans
      (EPLabel.step_keeps_label z r (h r (by simp)))

/-- Conservation is conditional on the root-step execution, not on an arbitrary successor. -/
theorem program_identity_conserved (p : Program) (w : List V)
    (h : ∀ r ∈ w, r ∈ clockAxisRoots) :
    glueKey (genPacket p+w.sum) = p.generation.val ∧
    EPLabel.internalContent (genPacket p+w.sum) = EPLabel.internalContent (genPacket p) :=
  ⟨(word_keeps_generation _ w h).trans (genPacket_key p), word_keeps_internal _ w h⟩

theorem word_label_readout (p : Program) (w : List V)
    (h : ∀ r ∈ w, r ∈ clockAxisRoots) :
    EPLabel.internalContent (genPacket p+w.sum) - EPLabel.internalContent p.packet =
      EPLabel.internalContent (channelE8Gen (PMSubstrate.Generation.index p.generation) p.label) := by
  rw [word_keeps_internal _ w h, genPacket, EPLabel.internalContent_add]
  abel

/-- Reading the existing generation-specific channel placement recovers the same label. -/
theorem word_label_unique (p : Program) (w : List V)
    (h : ∀ r ∈ w, r ∈ clockAxisRoots) (c : Channels)
    (hr : EPLabel.internalContent (genPacket p+w.sum) - EPLabel.internalContent p.packet =
      EPLabel.internalContent (channelE8Gen (PMSubstrate.Generation.index p.generation) c)) : c = p.label := by
  apply channelGen_internalContent_injective (PMSubstrate.Generation.index p.generation)
  exact hr.symm.trans (word_label_readout p w h)

/-- No generation input occurs in the old labelRecord. -/
theorem label_record_generation_blind (c : Channels) (g h : Generation) :
    (fun _ : Generation => labelRecord c) g = (fun _ : Generation => labelRecord c) h := rfl

theorem label_record_cannot_decode_generation (c : Channels) :
    ¬ ∃ decode : Record → Generation, ∀ g : Generation, decode (labelRecord c) = g := by
  rintro ⟨decode, h⟩
  obtain ⟨g, k, hne⟩ : ∃ g k : Generation, g ≠ k := by decide +kernel
  exact hne ((h g).symm.trans (h k))

/-- One common receiver site is available in every generation. -/
theorem root_at_one : ∀ g : Generation,
    ∃ r ∈ rootList, glueKey r = g.val ∧ site r = 1 := by decide +kernel

def rootAtOne (g : Generation) : V := Classical.choose (root_at_one g)

theorem rootAtOne_spec (g : Generation) :
    rootAtOne g ∈ rootList ∧ glueKey (rootAtOne g) = g.val ∧ site (rootAtOne g) = 1 :=
  Classical.choose_spec (root_at_one g)

def quietProgram (g : Generation) (c : Channels) : Program :=
  ⟨c, g, leastRef c, quietEqualRing c, rootAtOne g,
    (rootAtOne_spec g).1, (rootAtOne_spec g).2.1⟩

theorem quiet_x0 (g : Generation) (c : Channels) : (quietProgram g c).x0 = 1 :=
  (rootAtOne_spec g).2.2

theorem quiet_program_pillars (g : Generation) (c : Channels) (hc : PMConstants.ProgramClasses.classOf c ≠ 4) :
    (quietProgram g c).Pillars := quiet_pillars c _ hc

theorem quiet_program_total (g : Generation) (c : Channels) : total (quietProgram g c) = 1 := by
  rw [total_eq_registrations]
  exact quiet_total c _

theorem quiet_footprint_one (g : Generation) (c : Channels) :
    footprint (quietProgram g c) = { events := 1 } := by
  unfold footprint
  rw [quiet_program_total]

theorem quiet_program_cost (g : Generation) (c : Channels) :
    PMSubstrate.OccupancyCost.cost (footprint (quietProgram g c)) = 1 := by
  rw [quiet_footprint_one]
  exact PMSubstrate.OccupancyCost.cost_oneEvent

/-- The old witness pays two physical reversals, not one. -/
theorem old_witness_two (c : Channels) :
    count true ((witness c).firing 0) (witness c).x0 43 +
      count true ((witness c).firing 1) (witness c).x0 43 = 2 := by
  rw [← registrations_eq_reversals, ← registrations_eq_reversals]
  change registrations (witness c) 0 + registrations (witness c) 1 = 2
  rw [witness_registrations, witness_registrations]

/-- Retained carrier labels; class and record bits are read from its channel. -/
abbrev RetainedReference := Generation × Channels × (Fin 4 → ℤ)

def reference (p : Program) : RetainedReference :=
  (p.generation, p.label, EPLabel.internalContent (genPacket p))

/-- The actual Boolean machine state of both rings. No carrier tag is appended. -/
abbrev RingObservation := Fin 2 → PMKAutomaton.RingReceiver.State 43

def initialRing (p : Program) (b : Fin 2) : PMKAutomaton.RingReceiver.State 43 :=
  (0, (p.firing b, (fun _ => false, localizedPortsN 43 p.x0 activePacket)))

def observe (p : Program) (t : ℕ) : RingObservation := fun b =>
  (PMKAutomaton.RingReceiver.tick 43 true)^[t] (initialRing p b)

/-- One shared decoder, applied at every positive period end. -/
def ReadableReference (read : RingObservation → RetainedReference) (p : Program) : Prop :=
  ∀ n : ℕ, read (observe p ((n+1)*43)) = reference p

def StrongMap (read : RingObservation → RetainedReference) (p : Program) : Prop :=
  p.Pillars ∧ ReadableReference read p

/-- A decoder chosen afresh per program would make readability vacuous. -/
theorem per_program_constant_decoder (p : Program) :
    ReadableReference (fun _ => reference p) p := fun _ => rfl

theorem readable_generation (read : RingObservation → RetainedReference) (p : Program)
    (h : ReadableReference read p) (n : ℕ) :
    (read (observe p ((n+1)*43))).1 = p.generation := congrArg Prod.fst (h n)

theorem readable_class_record (read : RingObservation → RetainedReference) (p : Program)
    (h : ReadableReference read p) (n : ℕ) :
    PMConstants.ProgramClasses.classOf (read (observe p ((n+1)*43))).2.1 = PMConstants.ProgramClasses.classOf p.label ∧
    labelRecord (read (observe p ((n+1)*43))).2.1 = labelRecord p.label := by
  have hc := congrArg (fun x : RetainedReference => x.2.1) (h n)
  exact ⟨congrArg PMConstants.ProgramClasses.classOf hc, congrArg labelRecord hc⟩

theorem readable_internal (read : RingObservation → RetainedReference) (p : Program)
    (h : ReadableReference read p) (n : ℕ) :
    (read (observe p ((n+1)*43))).2.2 = EPLabel.internalContent (genPacket p) :=
  congrArg (fun x : RetainedReference => x.2.2) (h n)

theorem quiet_observations_equal (g h : Generation) (c : Channels) (t : ℕ) :
    observe (quietProgram g c) t = observe (quietProgram h c) t := by
  funext b
  change (PMKAutomaton.RingReceiver.tick 43 true)^[t]
      (0, (quietEqualRing c b, (fun _ => false,
        localizedPortsN 43 (quietProgram g c).x0 activePacket))) =
    (PMKAutomaton.RingReceiver.tick 43 true)^[t]
      (0, (quietEqualRing c b, (fun _ => false,
        localizedPortsN 43 (quietProgram h c).x0 activePacket)))
  rw [quiet_x0, quiet_x0]

/-- The present one-reversal witnesses have no common generation-sensitive ring decoder. -/
theorem no_uniform_quiet_decoder (c : Channels) :
    ¬ ∃ read : RingObservation → RetainedReference,
      ∀ g : Generation, ReadableReference read (quietProgram g c) := by
  rintro ⟨read, h⟩
  obtain ⟨g, k, hne⟩ : ∃ g k : Generation, g ≠ k := by decide +kernel
  have hg := h g 0
  have hk := h k 0
  rw [quiet_observations_equal g k c 43] at hg
  exact hne (congrArg Prod.fst (hg.symm.trans hk))

/-- A shared faithful reader cannot simply be added as a consequence of the old pillars. -/
theorem no_decoder_for_all_current_programs (c : Channels) (hc : PMConstants.ProgramClasses.classOf c ≠ 4) :
    ¬ ∃ read : RingObservation → RetainedReference,
      ∀ p : Program, p.Pillars → ReadableReference read p := by
  rintro ⟨read, h⟩
  apply no_uniform_quiet_decoder c
  exact ⟨read, fun g => h (quietProgram g c) (quiet_program_pillars g c hc)⟩


/-- A zero-key word keeps information in the key; it does not make the key unreadable. -/
theorem zero_key_word_preserves (z : V) (w : List V)
    (h : ∀ r ∈ w, glueKey r = 0) : glueKey (z+w.sum) = glueKey z := by
  induction w generalizing z with
  | nil => simp
  | cons r w ih =>
    rw [List.sum_cons, ← add_assoc]
    exact (ih (z+r) (fun s hs => h s (by simp [hs]))).trans
      (FootprintNoGo.zero_key_preserves z r (h r (by simp)))

/-- The valid generalization is about observation collisions, not about step keys. -/
theorem readable_equal_observations (read : RingObservation → RetainedReference)
    (p q : Program) (hp : ReadableReference read p) (hq : ReadableReference read q)
    (n : ℕ) (he : observe p ((n+1)*43) = observe q ((n+1)*43)) : reference p = reference q := by
  exact (hp n).symm.trans ((congrArg read he).trans (hq n))

theorem no_reader_equal_initial_states (p q : Program) (hne : p.generation ≠ q.generation)
    (hinit : ∀ b, initialRing p b = initialRing q b) :
    ¬ ∃ read : RingObservation → RetainedReference,
      ReadableReference read p ∧ ReadableReference read q := by
  rintro ⟨read, hp, hq⟩
  have ho : observe p 43 = observe q 43 := by
    funext b
    exact congrArg ((RingReceiver.tick 43 true)^[43]) (hinit b)
  have he := readable_equal_observations read p q hp hq 0 ho
  exact hne (congrArg Prod.fst he)

/-- Three distinct nonempty requests with the same OR exchange decision. -/
def code (g : Generation) : IsolatedRequests :=
  (![ (true,false), (false,true), (true,true)] : Fin 3 → IsolatedRequests) (PMSubstrate.Generation.index g)

def decode (q : IsolatedRequests) : Generation :=
  if q = (true,false) then PMSubstrate.Generation.key 0
  else if q = (false,true) then PMSubstrate.Generation.key 1
  else PMSubstrate.Generation.key 2

theorem decode_code : ∀ g : Generation, decode (code g) = g := by decide +kernel

def exampleChannel : Channels := .inr (.inr (.inr 1))

/-- The generation is preloaded in a retained request, not acquired during the period. -/
def codedFiring (g : Generation) : Fin 2 → Fin 43 → IsolatedRequests := fun b x =>
  if b = 1 ∧ x = 0 then code g else (false,false)

theorem coded_exchange : ∀ (g : Generation) (b : Fin 2) (x : Fin 43),
    RingReceiver.exchange true (codedFiring g b x) =
      RingReceiver.exchange true (quietEqualRing exampleChannel b x) := by decide +kernel

private theorem portStep_of_exchange {n : ℕ} (r s : Fin n → IsolatedRequests)
    (h : ∀ x, RingReceiver.exchange true (r x) = RingReceiver.exchange true (s x)) :
    RingReceiver.portStep true r = RingReceiver.portStep true s := by
  apply Equiv.ext
  intro P
  funext x
  rw [portStep_apply, portStep_apply, h x]

private theorem sum_of_exchange {n : ℕ} (r s : Fin n → IsolatedRequests)
    (h : ∀ x, RingReceiver.exchange true (r x) = RingReceiver.exchange true (s x))
    (x0 : Fin n) (T : ℕ) : localizedSumN n true r x0 T = localizedSumN n true s x0 T := by
  have hp := portStep_of_exchange r s h
  simp only [localizedSumN, localizedFlagNatN, hp, h]

theorem coded_count (g : Generation) (b : Fin 2) (x0 : Fin 43) :
    localizedSumN 43 true (codedFiring g b) x0 43 =
      if bitOf (labelRecord exampleChannel) b ≠ bitOf (refRecord (leastRef exampleChannel)) b
      then 1 else 0 := by
  rw [sum_of_exchange _ _ (coded_exchange g b)]
  exact quiet_count exampleChannel x0 b

theorem coded_sum (g : Generation) (x0 : Fin 43) :
    localizedSumN 43 true (codedFiring g 0) x0 43 +
      localizedSumN 43 true (codedFiring g 1) x0 43 = 1 := by
  rw [sum_of_exchange _ _ (coded_exchange g 0), sum_of_exchange _ _ (coded_exchange g 1)]
  exact quiet_total exampleChannel x0

def codedProgram (g : Generation) : Program :=
  ⟨exampleChannel, g, leastRef exampleChannel, codedFiring g, rootAtOne g,
    (rootAtOne_spec g).1, (rootAtOne_spec g).2.1⟩

theorem coded_pillars (g : Generation) : (codedProgram g).Pillars := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (coded_sum g _).le.trans (by decide)
  · intro b hd
    change bitOf (labelRecord exampleChannel) b ≠ bitOf (refRecord (leastRef exampleChannel)) b at hd
    change localizedSumN 43 true (codedFiring g b) _ 43 < 43
    rw [coded_count, ite_eq_left hd]
    decide
  · exact (leastRef_hamming exampleChannel).symm.le
  · change PMConstants.ProgramClasses.classOf exampleChannel ≠ 4
    decide +kernel
  · intro b hd
    change bitOf (labelRecord exampleChannel) b ≠ bitOf (refRecord (leastRef exampleChannel)) b at hd
    change 1 ≤ localizedSumN 43 true (codedFiring g b) _ 43
    rw [coded_count, ite_eq_left hd]
  · refine ⟨0, 1, ?_⟩
    change RingReceiver.exchange true (codedFiring g 0 1) = false
    simp [codedFiring, RingReceiver.exchange]

theorem coded_total_one (g : Generation) : total (codedProgram g) = 1 := by
  rw [total_eq_registrations]
  exact coded_sum g _

/-- This same native field is present at every tick, not only the period ends. -/
theorem code_retained (g : Generation) (t : ℕ) :
    ((observe (codedProgram g) t 1).2.1 0) = code g := by
  change (((RingReceiver.tick 43 true)^[t] (initialRing (codedProgram g) 1)).2.1) 0 = code g
  rw [RingReceiver.requests_iterate]
  rfl

def reader (s : RingObservation) : RetainedReference :=
  reference (codedProgram (decode ((s 1).2.1 0)))

theorem coded_readable (g : Generation) : ReadableReference reader (codedProgram g) := by
  intro n
  unfold reader
  rw [code_retained, decode_code]

theorem coded_strong (g : Generation) : StrongMap reader (codedProgram g) :=
  ⟨coded_pillars g, coded_readable g⟩

/-- A single shared reader works for all generations of this preloaded family. -/
theorem preloaded_strong_family :
    ∃ read : RingObservation → RetainedReference, ∃ family : Generation → Program,
      ∀ g, (family g).generation = g ∧ StrongMap read (family g) ∧ total (family g) = 1 :=
  ⟨reader, codedProgram, fun g => ⟨rfl, coded_strong g, coded_total_one g⟩⟩

/-- Neither current predicate links period-end decoding to a new nonzero-key action. -/
theorem readable_with_zero_key_word (g : Generation) (w : List V)
    (h : ∀ r ∈ w, glueKey r = 0) :
    StrongMap reader (codedProgram g) ∧
      glueKey (genPacket (codedProgram g)+w.sum) = g.val :=
  ⟨coded_strong g, (zero_key_word_preserves _ w h).trans (genPacket_key _)⟩

/-- The same readout countermodel coexists with every ring-root word and its conserved label.
The current predicates do not supply an admitted joint interpretation of those two traces. -/
theorem readable_with_ring_word (g : Generation) (w : List V)
    (h : ∀ r ∈ w, r ∈ clockAxisRoots) :
    StrongMap reader (codedProgram g) ∧
      glueKey (genPacket (codedProgram g)+w.sum) = g.val ∧
      EPLabel.internalContent (genPacket (codedProgram g)+w.sum) =
        EPLabel.internalContent (genPacket (codedProgram g)) :=
  ⟨coded_strong g, program_identity_conserved (codedProgram g) w h⟩

/-- Another nonzero key gives a returning route that does not visit zero. -/
theorem other_key_avoids_zero : ∀ k h : PMSubstrate.Glue,
    k ≠ 0 → h ≠ 0 → h ≠ k →
      k+h ≠ 0 ∧ k+h ≠ k ∧ (k+h)+h = k := by decide +kernel

theorem roots_closed_under_negation : ∀ r ∈ rootList, -r ∈ rootList := by decide +kernel

theorem negative_key (r : V) : glueKey (-r) = glueKey r := by
  have h := glueKey_add r (-r)
  rw [add_neg_cancel, show glueKey (0 : V) = 0 by decide +kernel] at h
  apply add_left_cancel (a := glueKey r)
  rw [← h, GluedExcursions.key_double_zero]

/-- A concrete first hop removes the coset root but leaves the placed label vector.
It is a lattice identity, not an identification with a native stationary vacuum. -/
theorem cancelling_first_hop (p : Program) :
    -p.packet ∈ rootList ∧ glueKey (-p.packet) = p.generation.val ∧
      genPacket p+(-p.packet) = channelE8Gen (PMSubstrate.Generation.index p.generation) p.label := by
  refine ⟨roots_closed_under_negation p.packet p.packet_root, ?_, ?_⟩
  · rw [negative_key, p.packet_key]
  · unfold genPacket
    abel

/-- A root and its negative restore the label without passing through zero when h differs from k.
This is a lattice-word statement; no intermediate admission is asserted. -/
theorem returning_pair_avoids_zero (p : Program) (g : Generation) (hg : g.val ≠ p.generation.val) :
    ∃ r ∈ rootList, -r ∈ rootList ∧ glueKey r = g.val ∧
      glueKey (genPacket p+r) ≠ 0 ∧ genPacket p+r+(-r) = genPacket p := by
  obtain ⟨r, hr, hk⟩ := exists_root_of_key g
  refine ⟨r, hr, roots_closed_under_negation r hr, hk, ?_, by abel⟩
  rw [glueKey_add, genPacket_key, hk]
  exact (other_key_avoids_zero _ _ p.generation.property g.property hg).1

/-- One native forward-to-backward turn has a compatible single zero-key position increment. -/
theorem zero_key_turn_at_site (z : V) (hz : site z = 42) :
    ∃ f ∈ clockAxisRoots, glueKey f = 0 ∧ clockReading f = 1 ∧
      glueKey (z+f) = glueKey z ∧ site (z+f) = 0 ∧
      (ReversalEvents.step true (oneFiringN 43 0) (site z, false)).2 = true := by
  obtain ⟨f, hf, h1⟩ := exists_forward
  refine ⟨f, hf, clockAxis_key hf, h1, step_keeps_generation z f hf, ?_, ?_⟩
  · rw [site_add_forward f z h1, hz]
    decide +kernel
  · rw [hz]
    decide +kernel

/-- Word length is not the signed modular reading of its sum. -/
theorem pair_word_length (r s : V) : ([r,s] : List V).length = 2 := rfl

theorem one_event_is_not_two (f r s : V) : ([f] : List V) ≠ [r,s] := by
  intro h
  have hn := congrArg List.length h
  simp at hn

/-- Same-starting-key algebraic excursions still have no typed EP intermediate. -/
theorem zero_key_not_a_program (z : V) (hz : glueKey z = 0) :
    ¬ ∃ p : Program, genPacket p = z := by
  rintro ⟨p, hp⟩
  have hk := genPacket_key p
  rw [hp, hz] at hk
  exact p.generation.property hk.symm

/-- The native admission criterion is exactly one supplied label in each bank.
It does not mention a lattice vector or certify a selected coherent vacuum mode. -/
theorem native_admission_iff (c : Fin 3) (q : OccupiedConfig c) :
    IsolatedExcitation.Admitted q ↔
      ∃ v : VacuumLabel c, ∃ l : PacketLabel, q = occupiedInput c v l := by
  constructor
  · intro h
    obtain ⟨⟨v,l⟩, he⟩ := (PMAction.IndependentRegisters.valid_iff q).mp h
    exact ⟨v, l, he.symm⟩
  · rintro ⟨v,l,rfl⟩
    exact occupiedInput_admitted c v l


/-- Ordinary binary expansion of the EXISTING channelCode: wall, axis high/low, sign. -/
def word (c : Channels) : Fin 4 → Bool :=
  ![(channelCode c).1, decide ((labelIndex c).val / 4 = 1),
    decide (((labelIndex c).val / 2) % 2 = 1), RecordCoordinates.signBit c]

theorem word_injective : Function.Injective word := by decide +kernel

/-- Same information and bit length, a different metric: Rule 2 does not select a chart. -/
def grayWord (c : Channels) : Fin 4 → Bool :=
  ![word c 0, word c 1, xor (word c 1) (word c 2), word c 3]

theorem gray_injective : Function.Injective grayWord := by decide +kernel

theorem encoding_changes_distance :
    let e : Channels := .inr (.inr (.inl 1))
    let d : Channels := .inl (2,1)
    hammingDist (word e) (word d) = 2 ∧ hammingDist (grayWord e) (grayWord d) = 1 := by
  decide +kernel

/-- A fixed reference word cannot give both adjacent wall versions of the
charged lepton unit distance. This concerns this bit chart, not physical mass. -/
theorem no_fixed_word_unit_for_both_walls : ∀ r : Fin 4 → Bool,
    ¬ (hammingDist (word (.inr (.inr (.inl 1)))) r = 1 ∧
       hammingDist (word (.inr (.inr (.inr 1)))) r = 1) := by decide +kernel


/-- Even the magnitude of the proposed phase charge is not a whole event count. -/
theorem phase_measure_not_event_count : ¬ ∃ n : ℕ, (n : ℝ) = 2*Real.pi := by
  rintro ⟨n,hn⟩
  have hlo : (6 : ℝ) < 2*Real.pi := by linarith [Real.pi_gt_three]
  have hhi : 2*Real.pi < (7 : ℝ) := by linarith [Real.pi_lt_d2]
  by_cases h : n ≤ 6
  · have hc : (n : ℝ) ≤ 6 := by exact_mod_cast h
    linarith
  · have hc : (7 : ℝ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
    linarith


/-- The declared point footprints have four events, not the singleton ring event.
This comparison changes neither footprint and derives no physical quark mass. -/
theorem unit_is_not_declared_quark_footprint (g : Generation) (c : Channels) :
    footprint (quietProgram g c) ≠ Quark.upFootprint ∧
      footprint (quietProgram g c) ≠ Quark.downFootprint := by
  have hu := SpacetimeProgram.declared_event_counts.2.2.1
  have hd := SpacetimeProgram.declared_event_counts.2.2.2.1
  rw [quiet_footprint_one]
  constructor
  · intro h; have he := congrArg Footprint.events h
    change 1 = Quark.upFootprint.events at he
    omega
  · intro h; have he := congrArg Footprint.events h
    change 1 = Quark.downFootprint.events at he
    omega


/-- Metadata about the existing six fields, not a new cost reading. -/
def extraCount (f : Footprint) : Pillar → ℤ
  | .capacity => f.capacity
  | .map => f.map
  | .protocol => f.protocol
  | .governor => f.governor
  | .toll => f.toll
  | .margin => f.margin

/-- Expand full cells into their six prices; do not assign events or residuals by fiat. -/
def explicitSlots (f : Footprint) : Finset Pillar :=
  Finset.univ.filter fun p => (f.cells : ℤ)+extraCount f p ≠ 0

/-- Current ring pillars do not imply six separately charged baseline prices. -/
theorem ring_pillars_do_not_force_six_prices (g : PMSubstrate.Generation)
    (c : PMConstants.PacketGaugeActions.Channels) (hc : PMConstants.ProgramClasses.classOf c ≠ 4) :
    (quietProgram g c).Pillars ∧
      explicitSlots (ReversalEvents.footprint (quietProgram g c)) = ∅ := by
  refine ⟨quiet_program_pillars g c hc,?_⟩
  rw [quiet_footprint_one]
  decide +kernel

/-- Numerical equality does not identify a physical pillar or resource ownership. -/
theorem price_support_not_determined_by_value :
    cost { events := chi } = cost { map := 1 } ∧
      explicitSlots { events := chi } ≠ explicitSlots { map := 1 } := by
  constructor
  · norm_num [cost,PMSubstrate.mapTerm,PMSubstrate.baseline]
  · decide +kernel


end PMElementaryParticles.NoGo

/-! Counterexamples retained from the retired receiver comparison. -/
namespace PMElementaryParticles.NoGo
open PMKAutomaton
open PMElementaryParticles.ReversalEvents PMElementaryParticles.RingRates
open PMElementaryParticles.IsolatedExcitation

theorem count_eq_native {n : ℕ} (either : Bool) (r : Fin n → IsolatedRequests)
    (x0 : Fin n) (t : ℕ) : count either r x0 t =
      ClassicalLimit.reversals (step either r) Prod.snd (x0,false) t := by
  rw [ClassicalLimit.reversals_eq_sum]
  simp only [count,reversal,trace,Function.iterate_succ_apply']
  rfl

theorem one_site_not_closed {n : ℕ} (either : Bool) (s x0 : Fin n) :
    (step either (oneFiringN n s))^[n] (x0,false) ≠ (x0,false) := by
  intro hc
  have hr : ClassicalLimit.reversals (step either (oneFiringN n s)) Prod.snd (x0,false) n = 1 := by
    rw [← count_eq_native,← registrations_eq_reversals,one_site_exact]
  exact ClassicalLimit.no_one_reversal_cycle _ _ _ _ hc hr

/-- The statement includes 43; there is no special finite-size exception. -/
theorem ring43_unit_not_closed (s x0 : Fin 43) :
    (step true (oneFiringN 43 s))^[43] (x0,false) ≠ (x0,false) :=
  one_site_not_closed true s x0

end PMElementaryParticles.NoGo

/-! Counterexamples retained from the retired receiver comparison. -/
namespace PMElementaryParticles.NoGo
open PMSubstrate.ClockScale PMElementaryParticles.ProgramWitness

theorem differing_ring_margin_excludes_unit_rate (p : RingProgram) (hm : Margin p)
    (b : Fin 2) (hd : differs p b) :
    perElectronTime legacyUnitTick (registrations p b : ℝ) PMSubstrate.E8Values.Delta ≠ 1 := by
  apply legacy_unit_rate_excludes_margin
  have hr := hm b hd
  have hb : registrations p b ≤ 42 := by omega
  exact_mod_cast hb

/-- The robust at-rest Boolean family fails the old strict per-ring Margin ceiling. -/
theorem saturated_family_exceeds_margin {n : ℕ} (b : Bool)
    (s : PMKAutomaton.ClassicalLimit.OnePacket n) :
    ¬ PMKAutomaton.ClassicalLimit.nativeReversals
      (PMKAutomaton.ClassicalLimit.explicitRule 4 b) s 43 ≤ 42 := by
  rw [PMKAutomaton.ClassicalLimit.saturated_reversals]
  norm_num

end PMElementaryParticles.NoGo
