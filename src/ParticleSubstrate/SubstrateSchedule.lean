import E8Constants.ReferenceMaintenanceLedger
import E8Constants.CarrierRepresentation
import E8Action.OtherWallFlipEvent
import E8Action.ReferenceDetuning
import E8Action.PersistentBackground
import E8Action.NativeDetuning
import E8Constants.ReferenceEconomy
import E8Constants.ReferenceFrames
import E8Constants.ReferenceAxis
import ParticleSubstrate.TypedModes
import ParticleSubstrate.RestSchedule
import E8Substrate.ScheduleReconstruction
import E8Action.GenerationEncoding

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
lepton-axis signs in each sector (`VectorChart.unique`), leaving 2·(6+8)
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

/-- The omitted nonzero glue class in each D4 sector; the pair is not selected. -/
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

/-- A labelled realization of the fixed refresh; no specific pattern is chosen. -/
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

/-- If each factor is a distinct serial slot, a tick needs at least 48
slots before the coin. This does not assume such primitive admission. -/
theorem serial_duration (N : ℕ)
 (slot : Fin (AlignedRootWalk.order++AlignedRootWalk.order.reverse).length → Fin N)
 (h : Function.Injective slot) : 48≤N := by
 have hb := serialization_bound slot h
 simpa only [RestSchedule.root_factor_inventory] using hb

/-- Under that serial model, nonnegative per-tick work has this refresh upper
bound. A parallel implementation and its timing need a separate execution proof. -/
theorem serial_rate_bound (N : ℕ) (hN : 48≤N) (p : ℝ) (hp : 0≤p) :
 (Delta:ℝ)*p/(N:ℝ)≤(Delta:ℝ)*p/48 := by
 have hn : (48:ℝ)≤N := by exact_mod_cast hN
 exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num [Delta_eq]) hp) (by norm_num) hn

/-! ## Reference data and the missing execution ownership
The internal vector-class reference and its lepton axis, zero reference-wall
detuning, uniform background results and reserved-frame pricing do not assign
a subset of these D4 channel services. D4 sectors and outer walls are different
labels. Counting alone leaves the booking free (`reference_booking_free`);
`VectorChart.unique` adds the maintenance constraints that select it. A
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
read-price table select a booking (the constrained case is `VectorChart.unique`). These are alternative accounting annotations, not claims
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
conditionally fixed (`VectorChart.unique`). It must still give the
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

/-- Fix any reference booking and positive small-carrier scale. Every
nonnegative magnitude ratio is still compatible with the scalar lazy law.
This is not an admission theorem for a physical charged-lepton execution. -/
theorem residual_does_not_fix_ratio (R : Refresh) (use : Booking)
 (ratio k : ℝ) (hr : 0≤ratio) (hk : 0<k) :
 ∃ pK pk : ℝ,0≤pK ∧ pK<1/2 ∧ 0<pk ∧ pk<1/2 ∧
 (RootTransferPhase.gap pk/2)=k ∧
 (RootTransferPhase.gap pK/2)/(RootTransferPhase.gap pk/2)=ratio ∧
 (remaining use).card=32-use.card ∧ (bookedSlots R use).card≤32 := by
 let pK := OtherWallFlipEvent.attempt (ratio*k)
 let pk := OtherWallFlipEvent.attempt k
 have hkr : 0≤ratio*k := mul_nonneg hr hk.le
 have hbK : 0≤pK ∧ pK<1/2 := by
  rcases hkr.eq_or_lt with he | he
  · simp [pK,← he,OtherWallFlipEvent.attempt]
  · exact ⟨(OtherWallFlipEvent.attempt_range he).1.le,
      (OtherWallFlipEvent.attempt_range he).2⟩
 have hbk : 0<pk ∧ pk<1/2 := OtherWallFlipEvent.attempt_range hk
 have hK : RootTransferPhase.gap pK/2=ratio*k := by
  have h := OtherWallFlipEvent.attempt_probability (ratio*k)
  change -RootTransferPhase.gap pK/2= -(ratio*k) at h
  linarith
 have hsmall : RootTransferPhase.gap pk/2=k := by
  have h := OtherWallFlipEvent.attempt_probability k
  change -RootTransferPhase.gap pk/2= -k at h
  linarith
 refine ⟨pK,pk,hbK.1,hbK.2,hbk.1,hbk.2,hsmall,?_,remaining_card use,
  (reference_fits R use).2⟩
 rw [hK,hsmall]
 exact mul_div_cancel_right₀ ratio hk.ne'

/-- In the supplied scalar-rate identification a fixed nonnegative ratio
is not a unique branch: positive reciprocals are both allowed. -/
theorem residual_reciprocal_branches (R : Refresh) (use : Booking)
 (ratio k : ℝ) (hr : 0<ratio) (hk : 0<k) :
 (∃ pK pk : ℝ,0≤pK ∧ pK<1/2 ∧ 0<pk ∧ pk<1/2 ∧
 (RootTransferPhase.gap pK/2)/(RootTransferPhase.gap pk/2)=ratio) ∧
 (∃ pK pk : ℝ,0≤pK ∧ pK<1/2 ∧ 0<pk ∧ pk<1/2 ∧
 (RootTransferPhase.gap pK/2)/(RootTransferPhase.gap pk/2)=1/ratio) := by
 constructor
 · obtain ⟨pK,pk,h0,h1,h2,h3,_,he,_,_⟩ := residual_does_not_fix_ratio R use ratio k hr.le hk
   exact ⟨pK,pk,h0,h1,h2,h3,he⟩
 · obtain ⟨pK,pk,h0,h1,h2,h3,_,he,_,_⟩ :=
     residual_does_not_fix_ratio R use (1/ratio) k (by positivity) hk
   exact ⟨pK,pk,h0,h1,h2,h3,he⟩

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

/-- A subgroup of the axis stabilizer suffices. The three rotations
of a spatial vector are distinct, whatever its sign. -/
private def turn : Fin 3 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 2 3 * Equiv.swap 1 2]

private theorem spatial : ∀ v : V, onLepton v = false →
    ∀ i j : Fin 3, permute 0 (turn i) v = permute 0 (turn j) v → i = j := by
  decide +kernel

/-- Confinement, sector symmetry and even just the unsigned axis
stabilizer force the four keys. The size is an input, not a consequence
of eligibility. -/
theorem unique (B : Booking) (size : B.card = D)
    (confined : ∀ x ∈ B, serviceClass o x = 0)
    (swap : ∀ s t v, C.key (s,v) ∈ B → C.key (t,v) ∈ B)
    (symm : ∀ s v (p : Equiv.Perm (Fin 4)), p 0 = 0 →
      C.key (s,v) ∈ B → C.key (s,permute 0 p v) ∈ B) :
    B = C.axisBooking := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [axis_card,size])
  rintro ⟨s,d,k⟩ hx
  have hd : d = C.dir s := by
    apply (finSuccAboveEquiv (o s)).injective
    exact Subtype.ext ((confined _ hx).trans (C.vectorClass s k).symm)
  subst d
  let v := (C.code s).symm k
  have he : C.key (s,v) = (s,C.dir s,k) := by simp [key,v]
  rw [← he] at hx ⊢
  rw [booked]
  by_contra hf
  have hv := spatial v (Bool.eq_false_iff.mpr hf)
  let f := fun x : Fin 2 × Fin 3 => C.key (x.1,permute 0 (turn x.2) v)
  have hi : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨hab,hij⟩ := Prod.mk.inj (C.inj h)
    exact Prod.ext hab (hv i j hij)
  have sub : Finset.univ.image f ⊆ B := by
    intro y hy
    obtain ⟨⟨a,i⟩,_,rfl⟩ := Finset.mem_image.mp hy
    exact symm a v (turn i) (by fin_cases i <;> rfl) (swap s a v hx)
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hi, size] at h
  simp at h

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
