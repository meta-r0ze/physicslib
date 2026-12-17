import ParticleSubstrate.FixedWalk
import ParticleSubstrate.TypedModes
import E8Action.MassCurrency
import E8Action.OtherWallStationary
import E8Action.NativeDetuning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Spectrum
import E8Action.PairedRootFlip
import E8Substrate.ScheduleReconstruction
import E8Substrate.Channels
import PersistenceMechanics.OperationalClock
import E8Action.PersistentBackground

/-!
# Rest-event inventory and a conditional shared-slot budget

A Kind names a requested operation, not an occupied channel or a radian of
phase. The root coefficient is an amplitude-rotation rate, not a count of
executed hops. Eight minimal carriers per class and 32 substrate channels
are state inventories; neither is an instruction to execute one operation
per carrier per refresh. FixedWalk fixes bare root coefficients and the
Wilson point only under its kinetic constraints.

Counts below are supplied whole executions on the two walls, including
reference maintenance and reads. Fits says their total can be serialized
on the 43-cycle with no adjacent idle slots. Its exact criterion is
22 <= total <= 43. Reconstruction justifies that gap rule only under its
specified gap-only observation model. We do not supply the missing counts.
In slot-resource units this is the operational action per tick bound at refresh frequency 1/43;
a slot unit is not OccupancyCost's one-radian phase event.

The physical event list, shared-resource ownership, pulse durations, flag
or attempt sampling, mandatory background response, and amplitude-to-count
map are not present. Thus no unconditional charged-lepton execution fits
by theorem here. For any supplied count profile that fits, the uncoupled
schedule and Economy equations allow every nonnegative carrier magnitude
ratio, and for positive ratios both forward reciprocal branches. This is a non-selection result
about the current constraints, not admission of every profile as physics.
-/
noncomputable section
namespace ParticleSubstrate.RestSchedule
open E8Substrate E8Substrate.E8Values
open scoped BigOperators

/-- Typed operation requests; constructor multiplicity is not an event count. -/
inductive Kind
 | rootHop (wall : Bool) (orbit : Fin 3)
 | wallHop (wall : Bool)
 | betaFlip (wall : Bool)
 | carrierTransfer (wall : Bool) (carrierClass : Fin 3)
 | referenceMaintenance
 | referenceRead
 deriving DecidableEq, Fintype

/-- All slot-sharing sector and reference operations must be counted once.
Neither completeness nor this single shared serial resource is derived. -/
def total (counts : Kind → ℕ) : ℕ := ∑ kind,counts kind

/-- Existence of a shared serial allocation under the stated gap rule. -/
def Fits (counts : Kind → ℕ) : Prop :=
 ∃ active : Finset (Fin Delta),active.card=total counts ∧
   NoAdjacentIdle (finRotate Delta) active

/-- The substrate scheduling rules constrain totals, not carrier amplitudes. -/
theorem fits_iff (counts : Kind → ℕ) :
 Fits counts ↔ total counts≤43 ∧ 43≤2*total counts := by
 exact cyclic_schedule_exists_iff (total counts) Delta

theorem slot_window (counts : Kind → ℕ) :
 Fits counts ↔ 22≤total counts ∧ total counts≤43 := by
 rw [fits_iff];omega

/-- Reuse reconstruction rather than selecting an idle pattern. -/
theorem reconstructed_fits (counts : Kind → ℕ) (hN : 0<total counts) :
 Fits counts ↔ ScheduleReconstruction.Reconstructible (total counts) Delta := by
 exact (ScheduleReconstruction.reconstructible_iff_noAdjacentIdle hN Delta).symm

/-- Individual operations retain their kind and wall/class label. -/
abbrev Event (counts : Kind → ℕ) := Σ kind,Fin (counts kind)

/-- A fitting total gives an actual bijective allocation of the supplied
labelled events to the active slots, not only a cardinality inequality. -/
theorem labelled_execution (counts : Kind → ℕ) (h : Fits counts) :
 ∃ (active : Finset (Fin Delta)) (slot : Event counts → Fin Delta),
 Function.Injective slot ∧
 (∀ event,slot event∈active) ∧
 (∀ s∈active,∃ event,slot event=s) ∧
 active.card=total counts ∧ NoAdjacentIdle (finRotate Delta) active := by
 obtain ⟨active,ha,hg⟩ := h
 have hc : Fintype.card (Event counts)=Fintype.card {s : Fin Delta // s∈active} := by
  calc
   _ = total counts := by simp [Event,total,Fintype.card_sigma]
   _ = active.card := ha.symm
   _ = _ := by simp
 let e : Event counts ≃ {s : Fin Delta // s∈active} := Fintype.equivOfCardEq hc
 refine ⟨active,fun x=>(e x).val,Subtype.val_injective.comp e.injective,
  fun x=>(e x).property,?_,ha,hg⟩
 intro s hs
 obtain ⟨x,hx⟩ := e.surjective ⟨s,hs⟩
 exact ⟨x,congrArg Subtype.val hx⟩

/-- An actual injective event serialization has the same upper budget.
This does not infer such a serialization from a list of amplitudes. -/
theorem serialization_budget (counts : Kind → ℕ)
 (slot : Fin (total counts) → Fin Delta) (hs : Function.Injective slot) :
 total counts≤Delta := serialization_bound slot hs

/-- No-adjacent-idle also bounds the idle population directly. -/
theorem idle_budget (active : Finset (Fin Delta))
 (h : NoAdjacentIdle (finRotate Delta) active) :
 (Finset.univ \ active).card≤active.card := idle_card_le_active _ _ h

/-- c is a nonnegative resource toll per occupied slot, not a phase radian.
All reference operations are included in total. f is refreshes per tick. -/
theorem sector_cKf (counts : Kind → ℕ) (h : Fits counts) (c : ℝ) (hc : 0≤c) :
 PersistenceMechanics.OperationalClock.demand c (total counts) (1/(Delta:ℝ))≤c := by
 have hn : (total counts:ℝ)≤43 := by exact_mod_cast (fits_iff counts).mp h |>.1
 change c*(total counts:ℝ)*(1/43)≤c
 nlinarith [mul_le_mul_of_nonneg_left hn hc]

/-- In normalized slot units the budget is exactly the serialization bound;
the no-idle-alias rule is the additional lower constraint. -/
theorem normalized_cKf_iff (counts : Kind → ℕ) :
 PersistenceMechanics.OperationalClock.demand 1 (total counts) (1/(Delta:ℝ))≤1 ↔
 total counts≤43 := by
 change (1:ℝ)*(total counts:ℝ)*(1/43)≤1 ↔ total counts≤43
 constructor
 · intro h
   have hn : (total counts:ℝ)≤43 := by linarith
   exact_mod_cast hn
 · intro h
   have hn : (total counts:ℝ)≤43 := by exact_mod_cast h
   linarith

/-- State-channel geometry does not supply a per-refresh operation count. -/
theorem channel_inventory : Channels.channelTotal=32 ∧
 Channels.minimalCount 1=8 ∧ Channels.minimalCount 2=8 ∧ Channels.minimalCount 3=8 :=
 ⟨Channels.channel_total,Channels.minimal_vector,Channels.minimal_spinor,Channels.minimal_cospinor⟩

/-- The symmetric aligned tick has this many root factors before its coin.
These are algebraic factors, not yet primitive substrate-slot operations. -/
theorem root_factor_inventory :
 (AlignedRootWalk.order++AlignedRootWalk.order.reverse).length=48 := by
 rw [List.length_append,List.length_reverse,AlignedRootWalk.order_complete.1]

/-- Arbitrary, unspecified sector/reference counts do not automatically fit. -/
theorem overbooked (counts : Kind → ℕ) (h : 43<total counts) : ¬ Fits counts := by
 intro hf
 have hb := (fits_iff counts).mp hf
 omega

end ParticleSubstrate.RestSchedule
