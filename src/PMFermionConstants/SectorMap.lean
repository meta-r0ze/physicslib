import PMFermionConstants.SectorCapacity
import PMElementaryParticles.RecordEncoding
import PersistenceMechanics.ReversibleEncoding
import PersistenceMechanics.LedgerSigns
import PMSubstrate.Impedance

/-!
# Sector Map: reversible coordinates and shared reference provision

Rule 2 preserves full absolute configurations: reference VALUE plus nonself
 differences is an equivalence. The coordinate change saves no states. A
count-only price therefore gives zero credit; operation costs need a separate
mechanism. Dropping the reference is lossy for unrestricted nontrivial group
data. Quotient-only records or restricted configurations are different models.

Map savings here come from an actual parent-maintained reference overlap,
relative to a baseline already paying for the sector's standalone references.
ReferenceCost is additive with nonnegative primitive expenditures. Zero cost
iff empty overlap additionally needs STRICTLY positive singleton prices.
The paid sector remainder and shared overlap are disjoint. Rule 1 service
conservation likewise excludes two full bookings of one positive demand.

N>0 users of one maintained reference pay once; N separately labelled copies
pay N times. Maintenance sharing does not price access, distribution or reads. Local
reference-to-parent offsets must still be retained; parent_reference_encoding
proves reversibility with those offsets, not without them.
The cone supplies a distinguished zero-time origin site, not its stored value,
frame, required readouts or maintenance execution. Required tier reference
sets stay named inputs. VacuumReferenceIdentification names their parent's
cost as the existing vacuum mapTerm; that scalar supplies no reference set.
No particle-specific anchor, ledger target or measured quantity is used.
-/
noncomputable section
namespace PMFermionConstants.SectorMap
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate

/-- Exact state-count neutrality, including the retained reference value. -/
theorem relational_count {I A : Type*} [Fintype I] [Fintype A]
 [DecidableEq I] [AddGroup A] (o : I) :
 Fintype.card (I → A)=Fintype.card (A × ({i : I // i≠o} → A)) :=
 Fintype.card_congr (ReversibleEncoding.relativeEquiv o)

theorem count_only_credit_zero {I A : Type*} [Fintype I] [Fintype A]
 [DecidableEq I] [AddGroup A] (o : I) (price : ℕ → ℝ) :
 price (Fintype.card (I → A))-price (Fintype.card (A × ({i : I // i≠o} → A)))=0 := by
 rw [relational_count o,sub_self]

/-- Rule 2 retains at least a reference value's worth of metadata when all
absolute constant shifts are admitted. Metadata may be internal to the packet. -/
theorem reference_value_floor {I A M : Type*} [AddCommGroup A] [Fintype A]
 [Fintype M] (o : I) (metadata : (I → A) → M)
 (hi : Function.Injective (ReversibleEncoding.encode
   (fun x : I → A => fun i : {i : I // i≠o} => x i-x o) metadata)) :
 Fintype.card A≤Fintype.card M := by
 apply Fintype.card_le_of_injective (fun a : A => metadata (fun _ => a))
 intro a b h
 have he := (ReversibleEncoding.encode_injective_iff _ _).1 hi
   (fun _ => a) (fun _ => b) (by funext i; simp) h
 exact congrFun he o

theorem each_subsystem_needs_reference {J I A : Type*} [AddGroup A] [Nontrivial A]
 (origin : J → I) (j : J) :
 ¬Function.Injective (fun x : I → A => fun i : {i : I // i≠origin j} => x i-x (origin j)) :=
 ReversibleEncoding.differences_without_reference_not_injective (origin j)

/-- One known parent reference supports all workers WITHOUT dropping their
local-reference offsets. Sharing maintenance does not erase this metadata. -/
theorem parent_reference_encoding {J I A : Type*} [AddGroup A]
 (origin : J → I) (parent : A) : Function.Injective
 (fun x : J → I → A => (fun j => x j (origin j)-parent,
   fun j i => x j i-x j (origin j))) := by
 intro x y h
 funext j
 apply ReversibleEncoding.relational_injective (origin j)
 apply Prod.ext
 · exact sub_left_injective (congrFun (congrArg Prod.fst h) j)
 · exact congrFun (congrArg Prod.snd h) j

structure ReferenceCost (α : Type*) [DecidableEq α] where
 value : Finset α → ℝ
 empty : value ∅=0
 additive : ∀ A B,Disjoint A B → value (A∪B)=value A+value B
 primitive_nonneg : ∀ a,0≤value {a}

namespace ReferenceCost
variable {α : Type*} [DecidableEq α] (c : ReferenceCost α)

theorem repr (s : Finset α) : c.value s=∑ a∈s,c.value {a} :=
 LedgerSigns.additive_repr c.value c.empty c.additive s

theorem nonneg (s : Finset α) : 0≤c.value s := by
 rw [c.repr]
 exact sum_nonneg (fun a _ => c.primitive_nonneg a)

theorem mono {s t : Finset α} (h : s⊆t) : c.value s≤c.value t := by
 rw [c.repr,c.repr]
 exact sum_le_sum_of_subset_of_nonneg h (fun a _ _ => c.primitive_nonneg a)

theorem zero_iff_empty (positive : ∀ a,0<c.value {a}) (s : Finset α) :
 c.value s=0 ↔ s=∅ := by
 constructor
 · intro h
   by_contra hs
   obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.2 hs
   have hl := c.mono (singleton_subset_iff.2 ha)
   linarith [positive a]
 · rintro rfl; exact c.empty

/-- The sector's incremental parent cost. The parent is already maintained. -/
def marginal (sector parent : Finset α) : ℝ := c.value (sector∪parent)-c.value parent

theorem marginal_eq (sector parent : Finset α) :
 c.marginal sector parent=c.value sector-c.value (sector∩parent) := by
 rw [marginal,LedgerSigns.union_cost c.value c.empty c.additive]
 ring

/-- Multiple maintained pieces use the existing finite inclusion-exclusion
valuation; their shared structure is charged once, not once per user. -/
theorem family_union {ι : Type*} [DecidableEq ι] (s : Finset ι) (parts : ι → Finset α) :
 c.value (s.biUnion parts)=∑ t : s.powerset.filter (·.Nonempty),
 (-1:ℤ)^(t.val.card+1) • c.value (t.val.inf' (Finset.mem_filter.mp t.property).2 parts) :=
 LedgerSigns.finite_inclusion_exclusion c.value c.empty c.additive s parts

/-- Only the fresh remainder is paid; the overlap is booked to the parent. -/
theorem fresh_cost (sector parent : Finset α) :
 c.value sector=c.value (sector\parent)+c.value (sector∩parent) := by
 have h := c.additive (sector\parent) (sector∩parent) (by
   apply disjoint_left.2; intro a ha hb; simp only [mem_sdiff,mem_inter] at ha hb; exact ha.2 hb.2)
 rw [sdiff_union_inter] at h
 exact h

theorem marginal_is_fresh (sector parent : Finset α) :
 c.marginal sector parent=c.value (sector\parent) := by
 rw [c.marginal_eq,c.fresh_cost sector parent]
 ring

def mapEntry (sector parent : Finset α) : LedgerSigns.Entry :=
 ⟨0,c.value (sector∩parent),le_rfl,c.nonneg _⟩

theorem map_shared_saving (sector parent : Finset α) :
 (c.mapEntry sector parent).net=LedgerSigns.Role.signed .sharedSaving (c.value (sector∩parent)) := by
 simp [mapEntry,LedgerSigns.Entry.net,LedgerSigns.Role.signed]

theorem zero_credit_iff (positive : ∀ a,0<c.value {a}) (sector parent : Finset α) :
 (c.mapEntry sector parent).net=0 ↔ Disjoint sector parent := by
 simp only [mapEntry,LedgerSigns.Entry.net,zero_sub,neg_eq_zero,c.zero_iff_empty positive,
   disjoint_iff_inter_eq_empty]

theorem zero_prices_counterexample : ∃ c : ReferenceCost Unit,
 (c.mapEntry {()} {()}).net=0 ∧ ¬Disjoint ({()}:Finset Unit) {()} := by
 refine ⟨⟨fun _ => 0,rfl,fun _ _ _ => by ring,fun _ => le_rfl⟩,?_,?_⟩
 · simp [mapEntry,LedgerSigns.Entry.net]
 · simp
end ReferenceCost

/-- An Euler valuation obeys the same overlap identity IF actual graded
cells are supplied. This is not a price or a selected cone cell complex. -/
theorem euler_marginal {α : Type*} [DecidableEq α] (degree : α → ℕ)
 (sector parent : Finset α) :
 LedgerSigns.eulerCells degree (sector∪parent)-LedgerSigns.eulerCells degree parent=
 LedgerSigns.eulerCells degree sector-LedgerSigns.eulerCells degree (sector∩parent) := by
 rw [LedgerSigns.euler_union]
 ring

/-- Set ownership supplies no double billing of shared provision. -/
theorem shared_not_sector_paid {α : Type*} [DecidableEq α] (sector parent : Finset α) :
 Disjoint (sector∩parent) (sector\parent) := by
 apply disjoint_left.2
 intro a ha hb
 exact (mem_sdiff.1 hb).2 (mem_inter.1 ha).2

/-- Rule 1 forbids booking a positive reference demand in full to both
owners, IF booked service is the paid maintenance in the common currency. -/
theorem rule1_no_double_payment {price : ℝ} (hp : 0<price)
 {overhead : Bool → ℝ} {service : Unit → Bool → ℝ}
 (allocation : SectorCapacity.RefreshAllocation price overhead service) :
 ¬(service () false=price ∧ service () true=price) := by
 rintro ⟨hs,hp'⟩
 have h := allocation.rule1.serves ()
 simp only [Fintype.sum_bool,hs,hp'] at h
 linarith

/-- One common reference is counted once for any positive number of users. -/
theorem shared_once {α : Type*} [DecidableEq α] (N : ℕ) (hN : 0<N)
 (c : ReferenceCost α) (r : α) :
 c.value ((univ : Finset (Fin N)).biUnion fun _ => {r})=c.value {r} := by
 congr 1
 ext a
 simp only [mem_biUnion,mem_univ,true_and,mem_singleton]
 exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨⟨0,hN⟩,h⟩⟩

theorem unshared_N_times (N : ℕ) (price : ℝ) :
 (∑ _ : Fin N,price)=(N:ℝ)*price := by simp

open PMSubstrate.PersistencePremises.CausalCones

/-- Geometry supplies an origin position at every dimension, not a reference
VALUE or an origin/frame/boundary maintenance set. -/
def origin : (k : ℕ) → Coordinates k
 | 0 => ()
 | k+1 => (0,origin k)

theorem origin_radius (shape : Shape) (k : ℕ) : radius shape (origin k)=0 := by
 induction k with
 | zero => rfl
 | succ k ih => cases shape <;> simp [origin,radius,ih]

theorem cone_origin (shape : Shape) (k : ℕ) :
 (0,origin k)∈cone shape k E8Values.Delta := by
 apply (mem_cone shape k E8Values.Delta 0 _).2
 exact ⟨by norm_num,by rw [origin_radius]⟩

/-- [Named identification] Geometry supplies no required reference hardware
or parent overlap; these sets are application inputs at each tier. -/
structure TierReferences (α : Type*) [DecidableEq α] where
 required : ProtocolDynamics.Tier → Finset α
 parent : Finset α

/-- [Named substrate identification] The vacuum Map term pays the parent's
maintained references. The scalar alone specifies no reference set or overlap. -/
def VacuumReferenceIdentification {α : Type*} [DecidableEq α]
 (c : ReferenceCost α) (parent : Finset α) : Prop := c.value parent=mapTerm baseline

theorem vacuum_parent_nonempty {α : Type*} [DecidableEq α] (c : ReferenceCost α)
 (parent : Finset α) (hv : VacuumReferenceIdentification c parent) : parent.Nonempty := by
 apply Finset.nonempty_iff_ne_empty.2
 intro he
 change c.value parent=mapTerm baseline at hv
 rw [he,c.empty] at hv
 norm_num [mapTerm,baseline] at hv

theorem vacuum_credit_bound {α : Type*} [DecidableEq α] (c : ReferenceCost α)
 (sector parent : Finset α) (hv : VacuumReferenceIdentification c parent) :
 -(mapTerm baseline)≤(c.mapEntry sector parent).net ∧ (c.mapEntry sector parent).net≤0 := by
 have hl := c.mono (inter_subset_right (s₁ := sector) (s₂ := parent))
 have hn := c.nonneg (sector∩parent)
 change c.value parent=mapTerm baseline at hv
 simp only [ReferenceCost.mapEntry,LedgerSigns.Entry.net,zero_sub]
 rw [hv] at hl
 constructor <;> linarith

end PMFermionConstants.SectorMap
