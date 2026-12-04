import PMFermionConstants.RegulationConsequences

/-!
# Nested cones and two execution-accounting contracts

The x=0 embedding puts the lower canonical cone inside the next one, for
both existing norms and any period/dimension. A geometric inclusion is not
a proof that two physical regulation executions share primitive identities.

On baseline upper-cone provision U, a separately executed lower record adds
L; a shared execution provisions L then removes the duplicate, leaving U.
A parent-maintained lower part instead gives a genuine credit U-L, requiring
the separate named funding/ownership identification.
Both ledgers have nonnegative primitives and funded savings. Distinct tagged
copies witness separate ownership, while identical execution maps witness
sharing. NestedOwnershipIdentification names the physical choice, including
whether this correction is required. No choice or numeric correction is made.
-/
noncomputable section
namespace PMFermionConstants.RegulationForcing
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate
open PMSubstrate.PersistencePremises.CausalCones

section Cones
set_option backward.isDefEq.respectTransparency false

def zeroEmbed (k : ℕ) (p : ℕ × Coordinates k) : ℕ × Coordinates (k+1) := (p.1,(0,p.2))

theorem zeroEmbed_injective (k : ℕ) : Function.Injective (zeroEmbed k) := by
 intro a b h
 unfold zeroEmbed at h
 exact Prod.ext
   (congrArg (fun p : ℕ × Coordinates (k+1) => p.1) h)
   (congrArg (fun p : ℕ × Coordinates (k+1) => p.2.2) h)

/-- The lower cone's events, in the common ambient coordinate space. -/
theorem cone_events_nested (shape : Shape) (k period : ℕ) :
 (cone shape k period).image (zeroEmbed k)⊆cone shape (k+1) period := by
 intro p hp
 obtain ⟨⟨t,x⟩,hx,rfl⟩ := mem_image.1 hp
 have h := (mem_cone shape k period t x).1 hx
 apply (mem_cone shape (k+1) period t (0,x)).2
 refine ⟨h.1,?_⟩
 cases shape <;> simpa [radius] using h.2

theorem nested_event_count (shape : Shape) (k period : ℕ) :
 ((cone shape k period).image (zeroEmbed k)).card=(cone shape k period).card :=
 card_image_of_injective _ (zeroEmbed_injective k)
end Cones

inductive NestedBooking | separateExecution | sharedExecution deriving DecidableEq

/-- [Named ownership selection] Actual primitive execution maps, not just
geometric sites, determine whether the lower work is shared or independent. -/
def NestedOwnershipIdentification {Site Op : Type*} [DecidableEq Op]
 (booking : NestedBooking) (lower upper : Site → Op) (old new : Finset Site) : Prop :=
 match booking with
 | .separateExecution => Disjoint (old.image lower) (new.image upper)
 | .sharedExecution => ∀ x∈old,lower x=upper x

/-- [Named funding identification] Parent-paid primitive identities cover
the lower execution. Sharing geometry alone does not establish this payer. -/
def NestedFundingIdentification {Site Op : Type*} [DecidableEq Op]
 (lower : Site → Op) (old : Finset Site) (parentPaid : Finset Op) : Prop :=
 old.image lower⊆parentPaid

section Ledger
variable {Site : Type*} [DecidableEq Site]
 (c : PMFermionConstants.SectorMap.ReferenceCost Site) (old new : Finset Site)

/-- The additive reference valuation is here admitted as an EVENT price for
actual executed work, on the named upper-provision baseline. -/
def nestedLedger (booking : NestedBooking) : LedgerSigns.Ledger Unit where
 baselineName := "upper-cone provision"
 baseline := c.value new
 baseline_nonneg := c.nonneg _
 entry := fun _ => match booking with
 | .separateExecution => ⟨c.value old,0,c.nonneg _,le_rfl⟩
 | .sharedExecution => ⟨c.value old,c.value old,c.nonneg _,c.nonneg _⟩

theorem nested_ledger_values :
 (nestedLedger c old new .separateExecution).value=c.value new+c.value old ∧
 (nestedLedger c old new .sharedExecution).value=c.value new := by
 simp [nestedLedger,LedgerSigns.Ledger.value]

theorem nested_ledgers_consistent (booking : NestedBooking) :
 (∑ i,((nestedLedger c old new booking).entry i).saving)≤
 (nestedLedger c old new booking).baseline+∑ i,((nestedLedger c old new booking).entry i).provision := by
 cases booking <;> simp [nestedLedger] <;> linarith [c.nonneg old,c.nonneg new]

theorem nested_ledger_nonneg (booking : NestedBooking) : 0≤(nestedLedger c old new booking).value :=
 LedgerSigns.primitive_total_nonneg _ (nested_ledgers_consistent c old new booking)

/-- Shared geometric lower structure is credited exactly once under an
additive valuation. Distinct executions instead need the separate contract. -/
theorem shared_union_account (h : old⊆new) :
 (nestedLedger c old new .sharedExecution).value=c.value (old∪new) ∧
 c.value (old∪new)=c.value old+c.value new-c.value (old∩new) := by
 constructor
 · rw [(nested_ledger_values c old new).2,union_eq_right.2 h]
 · exact LedgerSigns.union_cost c.value c.empty c.additive old new

/-- GENUINE parent-funded credit on baseline U, as opposed to removing a
duplicate L charge. Physical use requires NestedFundingIdentification and
matching event prices; subset geometry proves the credit is funded, not owned. -/
def parentCreditLedger : LedgerSigns.Ledger Unit where
 baselineName := "upper-cone provision"
 baseline := c.value new
 baseline_nonneg := c.nonneg _
 entry := fun _ => ⟨0,c.value old,le_rfl,c.nonneg _⟩

theorem parent_credit_value : (parentCreditLedger c old new).value=c.value new-c.value old := by
 simp [parentCreditLedger,LedgerSigns.Ledger.value]

theorem parent_credit_consistent (h : old⊆new) :
 (∑ i,((parentCreditLedger c old new).entry i).saving)≤
 (parentCreditLedger c old new).baseline+∑ i,((parentCreditLedger c old new).entry i).provision := by
 simpa [parentCreditLedger] using c.mono h

theorem parent_credit_nonnegative (h : old⊆new) : 0≤(parentCreditLedger c old new).value :=
 LedgerSigns.primitive_total_nonneg _ (parent_credit_consistent c old new h)

theorem added_vs_credited :
 (nestedLedger c old new .separateExecution).value-(parentCreditLedger c old new).value=2*c.value old := by
 rw [(nested_ledger_values c old new).1,parent_credit_value]
 ring

theorem accounting_difference :
 (nestedLedger c old new .separateExecution).value-(nestedLedger c old new .sharedExecution).value=c.value old := by
 rw [(nested_ledger_values c old new).1,(nested_ledger_values c old new).2]
 ring
end Ledger

/-- Distinct primitive identities make the additive accounting possible. -/
theorem separate_ownership_witness {Site : Type*} [DecidableEq Site] (old new : Finset Site) :
 NestedOwnershipIdentification .separateExecution (fun x => (true,x)) (fun x => (false,x)) old new := by
 apply Finset.disjoint_left.2
 intro x hl hu
 obtain ⟨a,ha,he⟩ := mem_image.1 hl
 obtain ⟨b,hb,hf⟩ := mem_image.1 hu
 have hh := congrArg Prod.fst (he.trans hf.symm)
 simp at hh

theorem shared_ownership_witness {Site : Type*} [DecidableEq Site] (old new : Finset Site) :
 NestedOwnershipIdentification .sharedExecution id id old new := fun _ _ => rfl

end PMFermionConstants.RegulationForcing
