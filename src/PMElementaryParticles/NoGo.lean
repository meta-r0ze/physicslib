import PersistenceMechanics.LedgerSigns
import PMSubstrate.OccupancyCost
import PMSubstrate.E8Values
import PMConstants.ProgramClasses
import PMKAutomaton.ClassicalLimit
import PMSubstrate.ClockScale
import PMElementaryParticles.ReversalEvents
import PMElementaryParticles.GluedExcursions
import PMElementaryParticles.RecordEncoding
import PMElementaryParticles.RecordCoordinates
import PMSubstrate.DerivedParameters
import PersistenceMechanics.Requirements
import Mathlib.InformationTheory.Hamming

/-!
# Constraints from retired EP constructions

These counterexamples constrain future particle identification. They do not
select the amplitude generator, an energy reference or a particle identity.

An injective binary encoding does not select a Hamming metric: ordinary and
Gray charts give distances two and one to the same channel pair. A phase
measure of 2*pi is not a whole event count. Equal scalar values do not fix
resource ownership. The old label record cannot decode the generation.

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
nonclosure counterexamples are retained below. The supplied-firing ring screen
and its countermodels are retired (git history). See OVERVIEW's tried-and-retired table for history.
-/
noncomputable section
namespace PMElementaryParticles.NoGo
open PMSubstrate (Generation)
open PMKAutomaton.ClockRing PMKAutomaton.ClockAlignment PMKAutomaton.ClockSites
open PMElementaryParticles.ClockWalk PMElementaryParticles.EPLabelGen
open PMElementaryParticles.IsolatedExcitation
open PMElementaryParticles.HeavyFlipControl PMElementaryParticles.RingRates
open PMElementaryParticles.ReversalEvents PMConstants.PacketGaugeActions
open PMElementaryParticles.ControlledGluedRegister
open PMKAutomaton PMSubstrate.OccupancyCost PMSubstrate.E8Values
open PersistenceMechanics.Requirements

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

/-- No generation input occurs in the old labelRecord. -/
theorem label_record_generation_blind (c : Channels) (g h : Generation) :
    (fun _ : Generation => labelRecord c) g = (fun _ : Generation => labelRecord c) h := rfl

theorem label_record_cannot_decode_generation (c : Channels) :
    ¬ ∃ decode : Record → Generation, ∀ g : Generation, decode (labelRecord c) = g := by
  rintro ⟨decode, h⟩
  obtain ⟨g, k, hne⟩ : ∃ g k : Generation, g ≠ k := by decide +kernel
  exact hne ((h g).symm.trans (h k))

/-- A zero-key word keeps information in the key; it does not make the key unreadable. -/
theorem zero_key_word_preserves (z : V) (w : List V)
    (h : ∀ r ∈ w, glueKey r = 0) : glueKey (z+w.sum) = glueKey z := by
  induction w generalizing z with
  | nil => simp
  | cons r w ih =>
    rw [List.sum_cons, ← add_assoc]
    exact (ih (z+r) (fun s hs => h s (by simp [hs]))).trans
      (FootprintNoGo.zero_key_preserves z r (h r (by simp)))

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
