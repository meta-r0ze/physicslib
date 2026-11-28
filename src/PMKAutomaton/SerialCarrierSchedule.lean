import PMKAutomaton.CarrierSlotGeometry
import PMKAutomaton.RootCollisionRoutes

/-!
# What serial polling does and does not select

A frame has 32 distinct carrier slots at distinct phases. This is a
conditional polling interface, not a new identification of a carrier
projection with a root event. A fixed word cannot be equivariant under all
clock-fixing symmetries: a silent reflection fixes phase but moves slots.
A family of words may transform with its retained order. That is different
from an invariant selected word; no order is selected by this construction.

Different carriers cannot be acted on together. Same-carrier packets can
share one activation. Both pass and exchange remain reversible on that
activation. Thus 32 bounds slot activations, not total named packet turns:
a double occupation can turn twice at one slot. The 32-turn bound requires
at most one packet per occupied slot; the two-port bound is 64.
-/
noncomputable section
namespace PMKAutomaton.SerialCarrierSchedule
open PMKAutomaton.ClockRing PMKAutomaton.ClockSymmetry
open PMKAutomaton.CarrierSlotGeometry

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

/-- Another admitted reversing word has the glued class exchange. It must
not be confused with central reversal or an admitted phase action. -/
def reversingGlued : Gpm := reversingElement * includePositive (swapElement false)

theorem reversing_glued_classes (b : Bool) (c : Fin 3) :
    (weights b c).image reversingGlued.val.val = weights b (classSwap b c) := by
  change (weights b c).image (reversingWeyl.val ∘ swapWeyl.val) = _
  rw [← Finset.image_image,glued_generator_classes]
  have hr : (reversingWeyl.val : V → V) = fun v => -v := funext reversing_neg
  rw [hr,negation_classes]

/-- This class-exchanging reversing word has NO action on the native phase
quotient. In particular it cannot supply the requested t -> -t rule. -/
theorem reversing_glued_no_phase_action :
    ¬ ∃ sigma, ClockPhaseSymmetry.Descends reversingGlued.val sigma := by
  rintro ⟨sigma,h⟩
  apply ClockPhaseSymmetry.swap_has_no_phase_action
  refine ⟨ClockPhaseSymmetry.negPhase * sigma,?_⟩
  intro z
  have hz := h z
  change ClockSites.site (reversingWeyl.val (swapWeyl.val z)) = sigma (ClockSites.site z) at hz
  rw [reversing_neg] at hz
  have hn (x : V) : ClockSites.site (-x) = -ClockSites.site x := by
    change toFin (clockReading (-x)) = -toFin (clockReading x)
    rw [clockReading_neg]
    rfl
  rw [hn] at hz
  have he := congrArg (fun t : Fin 43 => -t) hz
  change ClockSites.site (swapWeyl.val z) = -(sigma (ClockSites.site z))
  simpa only [neg_neg] using he

/-- One opportunity per occupied carrier slot. This is not a collision count. -/
def opportunities (occupied : Finset (Fin 32)) : ℕ := occupied.card

theorem opportunities_bound (occupied : Finset (Fin 32)) : opportunities occupied ≤ 32 := by
  exact (Finset.card_le_card (Finset.subset_univ occupied)).trans_eq (by simp)

/-- Counts supplied per-slot turns, with the occupancy restriction explicit. -/
theorem turn_bound (occupied : Finset (Fin 32)) (turns : Fin 32 → ℕ) (perSlot : ℕ)
    (h : ∀ i ∈ occupied, turns i ≤ perSlot) :
    (∑ i ∈ occupied, turns i) ≤ occupied.card * perSlot := by
  calc
    _ ≤ ∑ _i ∈ occupied, perSlot := Finset.sum_le_sum h
    _ = _ := by simp

theorem single_packet_bound (occupied : Finset (Fin 32)) (turns : Fin 32 → ℕ)
    (h : ∀ i ∈ occupied, turns i ≤ 1) : (∑ i ∈ occupied, turns i) ≤ 32 := by
  have hb := turn_bound occupied turns 1 h
  have hc := opportunities_bound occupied
  simp only [mul_one] at hb
  exact hb.trans hc

theorem two_port_bound (occupied : Finset (Fin 32)) (turns : Fin 32 → ℕ)
    (h : ∀ i ∈ occupied, turns i ≤ 2) : (∑ i ∈ occupied, turns i) ≤ 64 := by
  have hb := turn_bound occupied turns 2 h
  have hc := opportunities_bound occupied
  dsimp [opportunities] at hc
  omega

/-- Strict idle identity and per-carrier polling do NOT select a collision.
The input is a carrier-indexed labelled two-port bank, supplied explicitly. -/
def update {A : Type*} (f : Frame) (collision : Bool) (t : Fin 43)
    (bank : V → RootCollisionRoutes.Ports A) : V → RootCollisionRoutes.Ports A :=
  fun c => if Acts f c t then RootCollisionRoutes.update collision true (bank c) else bank c

theorem update_involutive {A : Type*} (f : Frame) (collision : Bool) (t : Fin 43) :
    Function.Involutive (update (A := A) f collision t) := by
  intro bank
  funext c
  simp only [update]
  split_ifs with h
  · exact RootCollisionRoutes.update_involutive collision true (bank c)
  · rfl

def sitePermutation {A : Type*} (f : Frame) (collision : Bool) (t : Fin 43) :
    Equiv.Perm (V → RootCollisionRoutes.Ports A) := (update_involutive f collision t).toPerm _

theorem idle_identity {A : Type*} (f : Frame) (collision : Bool) (t : Fin 43)
    (hidle : ∀ i, f.phase i ≠ t) (bank : V → RootCollisionRoutes.Ports A) :
    update f collision t bank = bank := by
  funext c
  have h : ¬ Acts f c t := by rintro ⟨i,_,hi⟩; exact hidle i hi
  simp [update,h]

/-- Both collision policies have identical one-packet actions. -/
theorem single_packet_action {A : Type*} (f : Frame) (collision : Bool) (t : Fin 43)
    (bank : V → RootCollisionRoutes.Ports A) (c : V) (hc : Acts f c t) (a : A)
    (ha : bank c = (some a,none)) :
    update f collision t bank c = (none,some a) := by
  simp [update,hc,ha,RootCollisionRoutes.update]

/-- Opposing packets share a genuine action iff BOTH are on the active
carrier. Different payload labels are not different carrier slots. -/
theorem shared_activation_iff (f : Frame) (c d : V) (t : Fin 43) :
    (Acts f c t ∧ Acts f d t) ↔ c = d ∧ Acts f c t := by
  constructor
  · intro h; exact ⟨distinct_carriers_serial f c d t h.1 h.2,h.1⟩
  · rintro ⟨rfl,h⟩; exact ⟨h,h⟩

/-- One activated carrier may turn TWO named packets. This refutes the
unqualified 'turns ≤ occupied carrier slots' claim, without a routing choice. -/
theorem one_slot_two_turns :
    CollisionBoundary.namedTurns CollisionBoundary.exampleAB.1
      (RootCollisionRoutes.update true true CollisionBoundary.exampleAB.1) = 2 := by decide +kernel

theorem serial_polling_leaves_collision_choice :
    RootCollisionRoutes.update false true CollisionBoundary.exampleAB.1 ≠
      RootCollisionRoutes.update true true CollisionBoundary.exampleAB.1 := by decide +kernel

/-- The native central negation gives a covariant own-slot guard IF a
trace with that covariance is supplied. It does not exchange glue classes. -/
theorem own_slot_reversal_covariance (w : Fin 43 → Option V)
    (h : ∀ t, w (-t) = (w t).map (fun v => -v)) (v : V) (t : Fin 43) :
    (w (-t) = some (-v)) ↔ w t = some v := by
  rw [h]
  cases w t <;> simp

theorem routing_turn_bound : ∀ r : Equiv.Perm Bool, RootCollisionRoutes.reversals r ≤ 2 := by decide +kernel

theorem full_two_port_bound (routes : Fin 32 → Equiv.Perm Bool) :
    (∑ i, RootCollisionRoutes.reversals (routes i)) ≤ 64 :=
  two_port_bound Finset.univ _ (fun i _ => routing_turn_bound (routes i))

theorem all_exchange_turns :
    (∑ _i : Fin 32, RootCollisionRoutes.reversals RootCollisionRoutes.exchangePorts) = 64 := by
  rw [RootCollisionRoutes.routing_reversals.2]
  norm_num

theorem active_collision_choice (f : Frame) (t : Fin 43)
    (bank : V → RootCollisionRoutes.Ports Bool) (c : V) (hc : Acts f c t)
    (ha : bank c = CollisionBoundary.exampleAB.1) :
    update f false t bank c ≠ update f true t bank c := by
  simp only [update,if_pos hc,ha]
  exact serial_polling_leaves_collision_choice

end PMKAutomaton.SerialCarrierSchedule
