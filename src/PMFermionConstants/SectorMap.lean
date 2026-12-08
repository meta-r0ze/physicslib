import PMFermionConstants.SectorCapacity
import PMElementaryParticles.RecordEncoding
import PersistenceMechanics.ReversibleEncoding
import PersistenceMechanics.LedgerSigns
import PMSubstrate.Impedance
/-!
# Subsystem A: reference cost and Rule 1 sharing

`ReferenceCost`: the cost of maintaining a reference set. `shared_once`, `rule1_no_double_payment`:
a reference the parent maintains is not paid again. `mapEntry`: the Map ledger entry.
-/
noncomputable section
namespace PMFermionConstants.SectorMap
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate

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

def mapEntry (sector parent : Finset α) : LedgerSigns.Entry :=
 ⟨0,c.value (sector∩parent),le_rfl,c.nonneg _⟩

end ReferenceCost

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

open PMSubstrate.PersistencePremises.CausalCones

/-- Geometry supplies an origin position at every dimension, not a reference
VALUE or an origin/frame/boundary maintenance set. -/
def origin : (k : ℕ) → Coordinates k
 | 0 => ()
 | k+1 => (0,origin k)

end PMFermionConstants.SectorMap
