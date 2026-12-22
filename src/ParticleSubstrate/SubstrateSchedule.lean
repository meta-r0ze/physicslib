import E8Constants.ReferenceMaintenanceLedger
import E8Constants.CarrierRepresentation
import E8Action.OtherWallStationary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import E8Action.ReferenceDetuning
import E8Action.PersistentBackground
import E8Action.NativeDetuning
import E8Constants.ReferenceEconomy
import E8Constants.ReferenceFrames
import E8Constants.ReferenceAxis
import ParticleSubstrate.TypedModes
import ParticleSubstrate.RestSchedule
import E8Substrate.ScheduleReconstruction
import E8Substrate.SelectionBridge
import E8Action.GenerationEncoding
import E8Action.GenerationWalls

/-!
# The substrate refresh before reference and particle execution

Within the existing channel-serialization, gap-only reconstruction and
clock-discriminant premises, the refresh has 43 slots, 32 channel services
and 11 idle slots, with no adjacent idle. The active pattern and service
order are not unique. This is the forced numerical base in that model,
not a derivation of its observation model from an unspecified dynamics.

Each of the two D4 sectors has two distinct eight-carrier classes. The
omitted class and the input/output order are free. Service uses finite
addresses for those carriers; the omitted-class coding is exactly
GenerationEncoding. No D4-sector label is identified with a ParticleSubstrate outer wall on full
`Sites`; on the light pair PM-2's two-slice reading identifies them
(`RecordLabels.light_wall_type`, `hop_hypercharge`).
Class permutations below are symmetries of this counting/label model,
not asserted clock-preserving symmetries of the interacting walk.

Fixed or state (2026-12-21). PM-1 Closure bars outside bits from the architecture, not from state.
The idle pattern is state: it is the history that `ScheduleReconstruction.Reconstructible` ranges
over, so its freedom (`refresh_pattern_freedom`) is expected. `Refresh` records one such history and
has no update law. The omitted class is state as well. A sector serves two of its three classes, and
with the sectors read as the two walls (`GenerationWalls`) each class on a wall belongs to one
generation, so no fixed choice serves all three (`no_choice_serves_all`). When both sectors omit the
same class, that class is the generation served (`equal_choice_serves`). Every generation can be
served together with the vector reference (`served_with_reference`). The counts here hold for every
choice.

The ParticleSubstrate symmetric tick still has 48 root factors before its coin. Their
physical durations, resource ownership and parallel realization are absent.
Neither a multi-slot serial tick nor a one-slot parallel tick is selected.
The conditional rate conversion states its clock input explicitly. A
positive timing annotation alone is not an admitted factor execution.

The reference has internal vector class and axis zero. Its stationary
reference-wall state has zero beta detuning. If that detuning uses the
specified lazy beta law, its beta attempt probability is zero. Uniformity,
reserved-frame accounting and cheapest-read pricing still supply no service
ownership, primitive read count or maintenance cadence. A supplied reference
booking fits inside the active slots, but that is conditional accounting,
not a constructed physical reference execution.

The active residual has 32 minus the reference-booked services, with eight
minus its bookings in each selected class. The eleven idle slots remain
idle. Service opportunities do not determine primitive attempt probabilities.
Even after the lazy gap law is imposed on a common clock, every nonnegative
carrier magnitude ratio has scalar witnesses for the same booking; both
positive reciprocal branches remain. This does not admit those witnesses as
physical executions.

The reference booking is no longer free. Under confinement to the vector
class, sector exchange, the axis stabilizer and D services, it is the two
lepton-axis signs in each sector (`VectorChart.least_hop_support`), leaving 2·(6+8)
services (`VectorChart.residual`). Why physical maintenance has those
properties is open. The rest of the joint labelled stochastic execution of
reference and sector (wall/class map, attempt and read law, tick-to-slot
conversion) is also open.

A carrier translation also supplies no rotation path or phase. Flavor's
`GenerationCurrent` changes glue labels by affine shifts. An angle between
endpoint vectors is not an operator holonomy. The internal carrier class
is distinct from the spacetime spin factor in `AlignedSpinLift`. The stream
spectrum in `WallRestPhase` needs a selected mode and an event duration
before it can price a label event's phase. `LinkFlux.flux_cyclic` exposes a
free transport phase; none of these facts selects it. The exact lattice
and unassigned phase-borrowing checks are in `tools/cycle_carrier_phase.py`.

-/
noncomputable section
namespace ParticleSubstrate.SubstrateSchedule
open Matrix E8Substrate E8Substrate.E8Values E8Action

/-- D4 sector, input/output address, and one of eight minimal-carrier addresses.
These are channel service labels, not a physical primitive instruction list. -/
abbrev Service := Fin 2 × Fin 2 × Fin Channels.channelCapacity

/-- The omitted nonzero glue class in each D4 sector; the pair is not selected. In
`GenerationEncoding` this label is the generation. Class relabeling and sector exchange leave one
distinction, equal or unequal (`choiceAction_equal_iff`). -/
abbrev Choice := Fin 2 → Fin 3

def serviceClass (o : Choice) (x : Service) : Fin 3 :=
 (finSuccAboveEquiv (o x.1) x.2.1).val

def classServices (o : Choice) (sector : Fin 2) (c : Fin 3) : Finset Service :=
 Finset.univ.filter fun x => x.1=sector ∧ serviceClass o x=c

theorem service_card : Fintype.card Service=Channels.channelTotal := by
 rw [Channels.channel_total]
 norm_num [Service,Channels.channel_capacity.1]

/-- These addresses have the already proved carrier cardinality; this
supplies a coding bijection, not a preferred physical carrier ordering. -/
theorem carrier_addresses (c : Fin 3) :
 Nonempty (Fin Channels.channelCapacity ≃ CarrierEvents.Carrier c) := by
 exact ⟨Fintype.equivOfCardEq (by simpa [Channels.channel_capacity.1] using (CarrierEvents.carrier_card c).symm)⟩

theorem direction_card : ∀ (sector direction : Fin 2),
 (Finset.univ.filter fun x : Service => x.1=sector ∧ x.2.1=direction).card=8 := by
 decide +kernel

/-- Every selected class receives eight channel services; the omitted one
receives none. Which class is omitted is still the parameter o. -/
theorem class_card : ∀ (o : Choice) (sector : Fin 2) (c : Fin 3),
 (classServices o sector c).card=if c=o sector then 0 else 8 := by
 decide +kernel

theorem pair_relabel (p : Equiv.Perm (Fin 3)) (g : Fin 3) :
 GenerationEncoding.occupiedClasses (p g)=
   (GenerationEncoding.occupiedClasses g).image p := by
 ext c
 simp only [GenerationEncoding.occupiedClasses,Finset.mem_erase,Finset.mem_univ,
   and_true,Finset.mem_image]
 constructor
 · intro hc
   refine ⟨p.symm c,?_,p.apply_symm_apply c⟩
   intro he
   apply hc
   calc
    c=p (p.symm c) := (p.apply_symm_apply c).symm
    _=p g := congrArg p he
 · rintro ⟨x,hx,rfl⟩
   exact fun he => hx (p.injective he)

/-- Independent omitted-class choices in two sectors. Direction names can
also be exchanged; their numerical service counts are unchanged. -/
theorem choice_count : Fintype.card Choice=9 ∧
 Fintype.card {s : Finset (Fin 3) // s.card=2}=3 := by
 constructor
 · norm_num [Choice,Fintype.card_fun]
 · exact GenerationEncoding.pair_types_three

/-- Apply a class relabeling in the two sectors together with a sector
permutation. This is the diagonal class symmetry available in the counting
model; independent class relabelings in the two sectors are not constructed
as E8-preserving symmetries. -/
def choiceAction (p : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 2)) (o : Choice) : Choice :=
  fun s => p (o (σ s))

/-- Diagonal class relabeling and sector exchange preserve equality versus
inequality of the two omitted classes. -/
theorem choiceAction_equal_iff (p : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 2)) (o : Choice) :
    choiceAction p σ o 0 = choiceAction p σ o 1 ↔ o 0 = o 1 := by
  unfold choiceAction
  have hσ : σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases hσ with rfl | rfl
  · simp
  · simp [Equiv.swap_apply_left, Equiv.swap_apply_right, eq_comm]

/-- All equal choices are one diagonal-class orbit. -/
theorem choice_equal_orbit (o o' : Choice) (h : o 0 = o 1) (h' : o' 0 = o' 1) :
    ∃ p : Equiv.Perm (Fin 3), choiceAction p (Equiv.refl (Fin 2)) o = o' := by
  revert o o'
  decide

/-- All unequal choices are one diagonal-class orbit. -/
theorem choice_unequal_orbit (o o' : Choice) (h : o 0 ≠ o 1) (h' : o' 0 ≠ o' 1) :
    ∃ p : Equiv.Perm (Fin 3), choiceAction p (Equiv.refl (Fin 2)) o = o' := by
  revert o o'
  decide

/-- The diagonal class symmetry is not transitive on the nine choices:
equal and unequal pairs are different orbits. -/
theorem choice_not_transitive :
    ¬ ∀ o o' : Choice, ∃ (p : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 2)),
      choiceAction p σ o = o' := by
  intro h
  obtain ⟨p, σ, hpσ⟩ := h (fun _ => (0 : Fin 3))
    (fun s => if s = (0 : Fin 2) then (0 : Fin 3) else 1)
  have heq : (choiceAction p σ (fun _ : Fin 2 => (0 : Fin 3))) 0 =
      (choiceAction p σ (fun _ : Fin 2 => (0 : Fin 3))) 1 := by
    simp [choiceAction]
  have heq' : (fun s : Fin 2 => if s = (0 : Fin 2) then (0 : Fin 3) else 1) 0 =
      (fun s : Fin 2 => if s = (0 : Fin 2) then (0 : Fin 3) else 1) 1 := by
    rw [← hpσ]
    exact heq
  norm_num at heq'

/-- A vector-class reference chart excludes class `0` as omitted, leaving
four of the nine choices; still no unique choice. -/
theorem vector_choice_count : Fintype.card {o : Choice // ∀ s, o s ≠ 0} = 4 := by decide

/-- The two sectors, read as the two walls through `wallSector`, serve both occupied classes of the
packet of generation `g` (`GenerationWalls.side`: class `g + 1` on one wall, `g - 1` on the other). -/
def Serves (o : Choice) (wallSector : Bool → Fin 2) (g : Fin 3) : Prop :=
  ∀ c, c ≠ g → o (wallSector (GenerationWalls.side g c)) ≠ c

instance (o : Choice) (wallSector : Bool → Fin 2) (g : Fin 3) : Decidable (Serves o wallSector g) :=
  inferInstanceAs (Decidable (∀ c, c ≠ g → o (wallSector (GenerationWalls.side g c)) ≠ c))

/-- **No fixed choice serves every generation.** A sector serves two of its three classes, and each
class on a wall belongs to one generation. So a choice fixed once for the whole homogeneous substrate
would bar a generation everywhere: with three generations the omitted class has to vary. -/
theorem no_choice_serves_all : ∀ (o : Choice) (wallSector : Bool → Fin 2),
    ∃ g, ¬ Serves o wallSector g := by decide

/-- **When both sectors omit the same class, that class is the generation served**, and the only
one. -/
theorem equal_choice_serves : ∀ (x g : Fin 3) (wallSector : Bool → Fin 2),
    Serves (fun _ => x) wallSector g ↔ g = x := by decide

/-- Every generation can be served while both sectors keep the vector class of the reference. For
generation `0` the two omitted classes must then differ. -/
theorem served_with_reference : ∀ wallSector : Bool → Fin 2, wallSector true ≠ wallSector false →
    (∀ g, ∃ o : Choice, (∀ s, o s ≠ 0) ∧ Serves o wallSector g) ∧
    ∀ o : Choice, (∀ s, o s ≠ 0) → Serves o wallSector 0 → o 0 ≠ o 1 := by decide

/-- One refresh: a gap pattern and a labelling of its active slots. The pattern is a history, not a
fixed schedule, so none is chosen; results about the substrate hold for every `Refresh`. -/
structure Refresh where
 active : Finset (Fin Delta)
 label : Service ≃ {s : Fin Delta // s∈active}
 gap : NoAdjacentIdle (finRotate Delta) active

theorem refresh_counts (R : Refresh) : R.active.card=32 ∧
 (Finset.univ \ R.active).card=11 ∧ NoAdjacentIdle (finRotate Delta) R.active := by
 have hc := Fintype.card_congr R.label
 have ha : R.active.card=32 := by simpa [Service,Channels.channel_capacity.1] using hc.symm
 refine ⟨ha,?_,R.gap⟩
 have hi := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R.active)
 simp only [Finset.card_univ,Fintype.card_fin,Delta_eq,ha] at hi
 omega

theorem refresh_exists : Nonempty Refresh := by
 obtain ⟨active,ha,hg⟩ := baseline_schedule_exists
 refine ⟨⟨active,Fintype.equivOfCardEq ?_,hg⟩⟩
 simp [Service,Delta_eq,ha,Channels.channel_capacity.1]

/-- Build a labelled refresh on any admissible 32-slot active set. The
labeling is a coding bijection, not a physical carrier ordering. -/
noncomputable def refreshOfActive (A : Finset (Fin Delta))
    (hcard : A.card = 32) (hgap : NoAdjacentIdle (finRotate Delta) A) : Refresh :=
  let hc : Fintype.card Service = Fintype.card {s : Fin Delta // s ∈ A} := by
    rw [show Fintype.card {s : Fin Delta // s ∈ A} = A.card by simp, hcard]
    simp [Service, Channels.channel_capacity.1]
  ⟨A, Fintype.equivOfCardEq hc, hgap⟩

/-- **Many histories fit one refresh.** Two admissible gap patterns are related by no rotation or
reflection of the 43-cycle. The pattern is state, so this is not a missing selection. -/
theorem refresh_pattern_freedom :
    ∃ R S : Refresh, R.active ≠ S.active ∧
      (∀ k : Fin Delta, S.active ≠ R.active.image (fun x => k + x)) ∧
      (∀ k : Fin Delta, S.active ≠ R.active.image (fun x => k - x)) := by
  obtain ⟨hA, hB, hgA, hgB, hrot, href⟩ := E8Substrate.Clock.gap_patterns_freedom
  have hA' : E8Substrate.Clock.gapPatternA.card = 32 := hA
  have hB' : E8Substrate.Clock.gapPatternB.card = 32 := hB
  have hgA' : NoAdjacentIdle (finRotate Delta) E8Substrate.Clock.gapPatternA := hgA
  have hgB' : NoAdjacentIdle (finRotate Delta) E8Substrate.Clock.gapPatternB := hgB
  let R := refreshOfActive E8Substrate.Clock.gapPatternA hA' hgA'
  let S := refreshOfActive E8Substrate.Clock.gapPatternB hB' hgB'
  refine ⟨R, S, ?_, ?_, ?_⟩
  · intro h
    have h' : E8Substrate.Clock.gapPatternB = E8Substrate.Clock.gapPatternA := by
      simpa [R, S, refreshOfActive] using h.symm
    have h0 : E8Substrate.Clock.gapPatternB ≠ E8Substrate.Clock.gapPatternA := by
      simpa using hrot 0
    exact h0 h'
  · intro k hk
    have h' : E8Substrate.Clock.gapPatternB =
        E8Substrate.Clock.gapPatternA.image (fun x => k + x) := by
      simpa [R, S, refreshOfActive] using hk
    exact hrot k h'
  · intro k hk
    have h' : E8Substrate.Clock.gapPatternB =
        E8Substrate.Clock.gapPatternA.image (fun x => k - x) := by
      simpa [R, S, refreshOfActive] using hk
    exact href k h'

/-- Numerical forcing under exactly the existing schedule/candidate premises. -/
theorem forced_refresh {D : ℕ}
 (h : ScheduleReconstruction.Reconstructible Channels.channelTotal D)
 (hc : D∈discriminantCandidates) : D=43 ∧
 ∃ active : Finset (Fin D),active.card=32 ∧
 (Finset.univ \ active).card=11 ∧ NoAdjacentIdle (finRotate D) active := by
 rw [Channels.channel_total] at h
 have hd := ScheduleReconstruction.schedule_selects_43_of_reconstructible h hc
 subst D
 obtain ⟨_,active,_,ha,hg⟩ := ScheduleReconstruction.slot_schedule_of_reconstructible h
 refine ⟨rfl,active,ha,?_,hg⟩
 have hi := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ active)
 simp only [Finset.card_univ,Fintype.card_fin,ha] at hi
 omega

def classSlots (R : Refresh) (o : Choice) (sector : Fin 2) (c : Fin 3) : Finset (Fin Delta) :=
 (classServices o sector c).image fun x => (R.label x).val

theorem class_slots (R : Refresh) (o : Choice) (sector : Fin 2) (c : Fin 3) :
 (classSlots R o sector c).card=if c=o sector then 0 else 8 := by
 have hi : Function.Injective (fun x : Service => (R.label x).val) :=
   fun _ _ h => R.label.injective (Subtype.ext h)
 exact (Finset.card_image_of_injective _ hi).trans (class_card o sector c)

/-- One headline bundle: the selected period, channel services, idle count,
no-idle adjacency, and every unselected class-pair quota. -/
theorem execution_base {D : ℕ}
 (h : ScheduleReconstruction.Reconstructible Channels.channelTotal D)
 (hc : D∈discriminantCandidates) : D=43 ∧
 ∃ R : Refresh,R.active.card=32 ∧ (Finset.univ \ R.active).card=11 ∧
 NoAdjacentIdle (finRotate Delta) R.active ∧
 ∀ (o : Choice) (sector : Fin 2) (c : Fin 3),
 (classSlots R o sector c).card=if c=o sector then 0 else 8 := by
 obtain ⟨R⟩ := refresh_exists
 obtain ⟨ha,hi,hg⟩ := refresh_counts R
 exact ⟨(forced_refresh h hc).1,R,ha,hi,hg,class_slots R⟩

/-- Timing metadata is an open input, not an execution of the 48-factor word. -/
structure Timing where
 slotsPerTick : ℝ
 positive : 0<slotsPerTick

theorem timing_free (tau : ℝ) (ht : 0<tau) :
 ∃ timing : Timing,timing.slotsPerTick=tau := ⟨⟨tau,ht⟩,rfl⟩

/-- p is expected work per ParticleSubstrate tick, under an explicit constant-flux reading.
The supplied tau converts ParticleSubstrate ticks to substrate slots. No event law is selected. -/
theorem rate_conversion (timing : Timing) (p : ℝ) :
 PersistenceMechanics.OperationalClock.tickCount (p/timing.slotsPerTick) Delta=
 (Delta:ℝ)*p/timing.slotsPerTick := by
 unfold PersistenceMechanics.OperationalClock.tickCount
 ring

/-! ## Reference data and the missing execution ownership
The internal vector-class reference and its lepton axis, zero reference-wall
detuning, uniform background results and reserved-frame pricing do not assign
a subset of these D4 channel services. D4 sectors and outer walls are different
labels. Counting alone leaves the booking free (`reference_booking_free`);
`VectorChart.least_hop_support` and `visits_of_fresh_errors` add the maintenance task that selects it. A
zero reserved-cell extra price is not zero read work.
-/

/-- A proposed set of already-active channel services owned by the reference.
Physical interpretation, read/repair gates and durations are not supplied. -/
abbrev Booking := Finset Service

def bookedSlots (R : Refresh) (use : Booking) : Finset (Fin Delta) :=
 use.image fun x => (R.label x).val

theorem booked_card (R : Refresh) (use : Booking) :
 (bookedSlots R use).card=use.card := by
 have hi : Function.Injective (fun x : Service => (R.label x).val) :=
   fun _ _ h => R.label.injective (Subtype.ext h)
 exact Finset.card_image_of_injective _ hi

/-- Any supplied booking fits within the existing active services. This is
conditional resource allocation, not physical admission of that booking. -/
theorem reference_fits (R : Refresh) (use : Booking) :
 bookedSlots R use⊆R.active ∧ (bookedSlots R use).card≤32 := by
 constructor
 · intro s hs
   obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
   exact (R.label x).property
 · rw [booked_card]
   simpa [Service,Channels.channel_capacity.1] using Finset.card_le_univ use

/-- The reference's internal carrier labels are already fixed by TypedModes. -/
theorem reference_labels :
 CarrierEvents.vector TypedModes.internalReference=![2,0,0,0] ∧
 SectorCharge.axis 0 TypedModes.internalReference=0 ∧
 E8Constants.ReferenceEconomy.servedCount .L=2 ∧
 E8Constants.ReferenceEconomy.readCost true=0 := by
 exact ⟨TypedModes.reference_axis.1,TypedModes.reference_axis.2,rfl,rfl⟩

/-- The existing reference-wall stationarity result supplies delta_R=0,
not a slot ownership or read/maintenance cadence. -/
theorem reference_stationary (deltaO : ℝ) (a b : ℂ) (hn : a≠0 ∨ b≠0) :
 ReferenceDetuning.Hw deltaO 0*ᵥ Sum.elim (fun _ => 0) ![0,0,a,b]=0 :=
 (ReferenceDetuning.stationary_iff deltaO 0 a b hn).mpr rfl

/-- If that detuning is identified with this particular lazy beta law,
the reference beta attempt is zero. This says nothing about its other work. -/
theorem reference_beta_zero (p : ℝ) (hp : p<1/2)
 (hdelta : -RootTransferPhase.gap p/2=0) : p=0 := by
 apply (NativeDetuning.gap_zero_iff p hp).mp
 linarith

/-- Counting alone: neither the stationary-vector equations nor the extra
read-price table select a booking (the constrained case is `VectorChart.least_hop_support`). These are alternative accounting annotations, not claims
that a physical reference can omit maintenance or own every service. -/
theorem reference_booking_free (R : Refresh) :
 (bookedSlots R ∅).card=0 ∧ (bookedSlots R Finset.univ).card=32 := by
 rw [booked_card,booked_card]
 simp [Service,Channels.channel_capacity.1]

/-- Reuse the existing reserved-frame account on the actual booked slots.
No map from its 172-cell reference example to these slots is inferred. -/
theorem reference_frame_residual (R : Refresh) (use : Booking) :
 (Finset.univ \ bookedSlots R use).card=43-use.card := by
 rw [E8Constants.ReferenceFrames.payload_count,booked_card]

/-- A nonempty reference booking confined to its vector class would require
that class to be included. The ownership/nonemptiness contract is not derived. -/
theorem reference_class_eligibility (R : Refresh) (o : Choice) (sector : Fin 2)
 (use : Booking) (hn : use.Nonempty)
 (hown : bookedSlots R use⊆classSlots R o sector 0) : o sector≠0 := by
 intro ho
 have hc : (classSlots R o sector 0).card=0 := by simpa [ho] using class_slots R o sector 0
 have he := Finset.card_eq_zero.mp hc
 obtain ⟨x,hx⟩ := hn
 have hm := hown (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
 rw [he] at hm
 simp at hm


/-! ## Charged-sector residual and the lazy-transfer boundary
A service reservation removes that many opportunities. It is not itself an
attempt probability: a serviced channel may execute a lazy identity. The exact
heat_matches theorem maps TWO primitive transfer ticks to one logarithmic heat
unit; it does not identify either tick with a ParticleSubstrate tick or a substrate slot.
The common time scale matters for absolute coefficients, although a common
factor cancels in their ratio.

The remaining missing object is the admitted joint labelled stochastic
execution of reference and sector on the forced refresh. Ownership is
conditionally fixed (`VectorChart.least_hop_support`). It must still give the
D4-class/outer-wall/operator identification, opportunities and their clock,
conditional primitive attempts and the occupied reference response. Only that
object could make a residual quota determine the p used in heat_matches.
-/

def remaining (use : Booking) : Finset Service := Finset.univ \ use

theorem remaining_card (use : Booking) :
 (remaining use).card=32-use.card := by
 rw [remaining,Finset.card_sdiff_of_subset (Finset.subset_univ use)]
 simp [Service,Channels.channel_capacity.1]

/-- The eleven idle slots are not residual active channel opportunities. -/
theorem residual_slots_split (R : Refresh) (use : Booking) :
 (Finset.univ \ bookedSlots R use).card=11+(remaining use).card := by
 rw [reference_frame_residual,remaining_card]
 have hb := (reference_fits R use).2
 rw [booked_card] at hb
 omega

/-- Exact per-class residual: eight minus the reference-owned services for
an occupied class, zero for the omitted class. No probability is assigned. -/
theorem class_residual (o : Choice) (sector : Fin 2) (c : Fin 3) (use : Booking) :
 (classServices o sector c \ use).card+(classServices o sector c ∩ use).card=
   if c=o sector then 0 else 8 := by
 rw [Finset.card_sdiff_add_card_inter]
 exact class_card o sector c

/-- A busy channel census does not by itself require a nonzero attempt. -/
theorem services_allow_lazy_identity (R : Refresh) {n : Type*}
 [Fintype n] [DecidableEq n] (e : Equiv.Perm n) :
 R.active.card=32 ∧ RootTransferPhase.transfer e 0=1 := by
 refine ⟨(refresh_counts R).1,?_⟩
 simp [RootTransferPhase.transfer_eq_sum]

open E8Constants.CarrierRepresentation CarrierEvents

/-- A vector direction and carrier coding per sector. Other services
are left untouched. No preferred ordering of the eight addresses. -/
structure VectorChart (o : Choice) where
  dir : Fin 2 → Fin 2
  code : Fin 2 → V ≃ Fin Channels.channelCapacity
  vectorClass : ∀ s k, serviceClass o (s, dir s, k) = 0

namespace VectorChart
variable {o : Choice} (C : VectorChart o)

def key (x : Fin 2 × V) : Service := (x.1, C.dir x.1, C.code x.1 x.2)

theorem inj : Function.Injective C.key := by
  rintro ⟨s,v⟩ ⟨t,w⟩ h
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl,_,he⟩ := h
  rw [(C.code s).injective he]

def axisBooking : Booking :=
  (Finset.univ ×ˢ (Finset.univ.filter fun v : V => onLepton v = true)).image C.key

theorem axis_card : C.axisBooking.card = D := by
  rw [axisBooking, Finset.card_image_of_injective _ C.inj, Finset.card_product,
    lepton_axis_split.2]
  simp

theorem booked (s : Fin 2) (v : V) :
    C.key (s,v) ∈ C.axisBooking ↔ onLepton v = true := by
  simp [axisBooking, C.inj.eq_iff]

theorem residual : (remaining C.axisBooking).card = 2 * (6 + 8) := by
  rw [remaining_card, axis_card, D_eq]

/-- Additional reserved-read cost only. Maintenance and rest comparison
are separate bills. -/
theorem reserved_bill :
    (∑ _x ∈ C.axisBooking, E8Constants.ReferenceEconomy.readCost true) = 0 := by
  simp [E8Constants.ReferenceEconomy.readCost]

/-- Existence for any choice admitting the vector class. -/
theorem exists_chart (a : Choice) (h : ∀ s, a s ≠ 0) : Nonempty (VectorChart a) := by
  obtain ⟨e⟩ := carrier_addresses 0
  let z := fun s => (⟨0, Ne.symm (h s)⟩ : {i : Fin 3 // i ≠ a s})
  refine ⟨⟨fun s => (finSuccAboveEquiv (a s)).symm (z s), fun _ => e.symm, ?_⟩⟩
  intro s k
  simp [serviceClass,z]

/-- The witness is confined and invariant even under any signed
relabeling preserving axis membership, with either sector order. -/
theorem witness :
    (∀ x ∈ C.axisBooking, serviceClass o x = 0) ∧
    (∀ s t (p : Equiv.Perm V), (∀ v, onLepton (p v) = onLepton v) →
      ∀ v, C.key (s,v) ∈ C.axisBooking ↔ C.key (t,p v) ∈ C.axisBooking) := by
  constructor
  · intro x hx
    obtain ⟨⟨s,v⟩,_,rfl⟩ := Finset.mem_image.mp hx
    exact C.vectorClass s (C.code s v)
  · intro s t p hp v
    rw [booked,booked,hp]

/-- The other eight services are shared in the two channel readings.
Their class is 1 only on the chart omitting 2. -/
theorem channels (s : Fin 2) (h : o s = 2) :
    (Finset.univ.filter fun v : V => C.key (s,v) ∉ C.axisBooking).card +
      (classServices o s 1).card = 14 ∧
    (Finset.univ.filter fun v : V => C.key (s,v) ∈ C.axisBooking).card +
      (classServices o s 1).card = 10 := by
  simp only [booked, Bool.not_eq_true, class_card, h, lepton_axis_split.1, lepton_axis_split.2]
  decide

end VectorChart

open E8Constants GaugeLedgers

/-- Clock-row synchronization is a physical identification of periods.
A choice of phase origin is harmless. The ledger restores one clock
resource of weight 43, not 43 independent channel instructions. -/
theorem clock_account (P : TableConsequences.Premises) (R : Refresh)
    (phase : Equiv.Perm (Fin Delta)) :
    (∀ r, P.f r = .weak ↔ r = .clock) ∧
    ReferenceMaintenance.Restores reqSU2 reqSU2.toList ∧
    reqSU2.toList.length = 1 ∧
    RefreshSchedule.cost weight reqSU2.toList =
      ((R.active.image phase).card : ℝ) +
      (((Finset.univ \ R.active).image phase).card : ℝ) ∧
    (R.active.image phase).card = 32 ∧
    ((Finset.univ \ R.active).image phase).card = 11 := by
  obtain ⟨_,hw,_⟩ := ReferenceMaintenanceLedger.assignment_executable P
  obtain ⟨ha,hi,_⟩ := refresh_counts R
  refine ⟨fun r => ⟨P.weak_confined r, fun h => h.symm ▸ P.clock_weak⟩, hw,
    by simp [reqSU2], ?_⟩
  rw [ReferenceMaintenanceLedger.standard_prices.1,
    Finset.card_image_of_injective _ phase.injective,
    Finset.card_image_of_injective _ phase.injective, ha, hi]
  norm_num

/-- If both signed comparisons must visit both endpoints locally, the
least supporting booking is the axis booking. Neither its size nor a
symmetry of the admitted bookings is assumed. This is a service contract:
a charge difference alone need not cause two physical visits. -/
theorem VectorChart.least_hop_support {o : Choice} (C : VectorChart o) :
    IsLeast {B : Booking | ∀ b : Bool, ∃ v : V, onLepton v = true ∧
      positive v = b ∧ ∀ s, C.key (s,v) ∈ B} C.axisBooking := by
  have one (b : Bool) :
      (Finset.univ.filter fun v : V => onLepton v = true ∧ positive v = b).card = 1 := by
    cases b
    · exact sign_split.2.2.2
    · exact sign_split.2.2.1
  constructor
  · intro b
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [one b]; decide :
      0 < (Finset.univ.filter fun v : V => onLepton v = true ∧ positive v = b).card)
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨v,ha,hb,fun s => (C.booked s v).mpr ha⟩
  · intro B hB x hx
    obtain ⟨⟨s,v⟩,hv,rfl⟩ := Finset.mem_image.mp hx
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).2
    obtain ⟨w,hw,hp,hk⟩ := hB (positive v)
    have he : w = v := Finset.card_le_one.mp (one (positive v)).le
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hp⟩)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,rfl⟩)
    exact he ▸ hk s

/-- Conservation of distinguishability forces each endpoint service
if there are two allowed histories identical on all other inputs
(including prior metadata) that require different repairs. No
independence between all four bits at once is needed. -/
theorem VectorChart.visits_of_fresh_errors {o : Choice} (C : VectorChart o)
    {X A Y : Type*} (B : Booking) (signal : X → Service → A) (repair : X → Y)
    (locality : ∀ x y, (∀ j ∈ B, signal x j = signal y j) → repair x = repair y)
    (fresh : ∀ i ∈ C.axisBooking, ∃ x y, repair x ≠ repair y ∧
      ∀ j, j ≠ i → signal x j = signal y j) :
    C.axisBooking ⊆ B ∧ D ≤ B.card := by
  have sub : C.axisBooking ⊆ B := by
    intro i hi
    obtain ⟨x,y,hne,hagree⟩ := fresh i hi
    by_contra h
    exact hne (locality x y fun j hj => hagree j (by rintro rfl; exact h hj))
  exact ⟨sub, by rw [← C.axis_card]; exact Finset.card_le_card sub⟩

end ParticleSubstrate.SubstrateSchedule
