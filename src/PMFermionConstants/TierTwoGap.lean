import PMFermionConstants.BoundaryInterface

/-!
# v2: the isolated tier-two leading term is reopened

The old forced layer is exactly the same boundary family now assigned to C.
Removing that family leaves no fresh A coordinate at two. This proves loss
of the old leading-term derivation, not impossibility of a different held
structure. EconomyUnpricedEmpty applies to actual event increments: empty
labels alone do NOT imply an empty execution (LocalizationEconomy).

CausalCones is a finite event set, with no disk/circle cell-complex realization
or Euler characteristic. Disk Euler=1 and circle Euler=0 need such a realization;
no theorem below asserts them for the actual cone. PersistencePremises calls
its squared count Margin's causal region in its docstring, but its TYPE is a
cardinality equality and does not prohibit a separately admitted Capacity use.
A two-reference funder covers at most two unit-priced services per tick,
not all five configuration wires. Its execution/price interpretation is named.
No tau term or tau prediction is introduced.
-/
noncomputable section
namespace PMFermionConstants.TierTwoGap
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension CorrectionsII BoundaryCredits

def AIncrement (n : ℕ) : Finset Coordinate := earliest n\boundaries

theorem old_layer_is_interface_family : earliest 2=boundaries := P3_fresh_two

theorem A_has_no_fresh_two : fresh channels AIncrement 2=∅ := by decide +kernel

theorem reassigning_old_layer_removes_it : earliest 2\boundaries=∅ := by
 rw [old_layer_is_interface_family,sdiff_self]
 rfl

theorem interface_reassignment {owner : SectorCurrency.Subsystem}
 {support : Bool → ℕ → Finset Coordinate}
 (h : BoundaryInterface.BoundaryStabilizedByInterface owner support) :
 owner=.C ∧ earliest 2\boundaries=∅ ∧ fresh channels AIncrement 2=∅ :=
 ⟨h.in_C,reassigning_old_layer_removes_it,A_has_no_fresh_two⟩

/-- Disjoint A/C ownership cannot keep the same old boundary layer in A. -/
theorem old_layer_cannot_be_disjoint_A {layer : Finset Coordinate}
 (h : layer=earliest 2) : ¬Disjoint layer boundaries := by
 rw [h,old_layer_is_interface_family]
 have hn : boundaries.Nonempty := by decide +kernel
 exact fun hd => hn.ne_empty (disjoint_self.1 hd)

theorem zero_coordinate_admission {price : ℕ → ℝ}
 (h : RegulationForcing.EconomyUnpricedEmpty (fun n => fresh channels AIncrement n) price) : price 2=0 :=
 h 2 A_has_no_fresh_two

/-- Actual execution Economy permits a positive bill despite empty fresh
labels. Thus the requested no-paid-cone inference needs another execution law. -/
theorem empty_labels_not_empty_execution :
 fresh channels AIncrement 2=∅ ∧
 RegulationForcing.EconomyUnpricedEmpty (fun n : ℕ => ({n}:Finset ℕ)) (fun _ => 1) ∧
 (1:ℝ)>0 := by
 refine ⟨A_has_no_fresh_two,?_,by norm_num⟩
 intro n h
 change ({n}:Finset ℕ)=∅ at h
 have hn : n∈({n}:Finset ℕ) := mem_singleton_self n
 rw [h] at hn
 exact False.elim (notMem_empty n hn)

/-- Canonical causal count, with no pillar or price appearing in its type. -/
theorem causal_count_without_price (n : ℕ) :
 (∑ t∈range n,(Icc (-(t:ℤ)) t).card)=n^2 := PersistencePremises.causal_cone_card n

/-- Cheap cellular arithmetic only: the single triangle and its boundary.
Identifying the held event cone with a disk realization remains unproved. -/
theorem triangle_cellular_euler :
 (Fintype.card (Fin 3):ℤ)-Fintype.card (Fin 3)+Fintype.card (Fin 1)=1 ∧
 (Fintype.card (Fin 3):ℤ)-Fintype.card (Fin 3)=0 := by norm_num

theorem C_reference_cannot_fund_all_wires {s : Finset BoundaryCredits.Reference}
 (pricePerTick : ℝ) (hp : pricePerTick=1) :
 (s.card:ℝ)*Delta*pricePerTick≤2*Delta ∧ (2:ℝ)*Delta<(sigma:ℝ)*Delta := by
 have hc : s.card≤2 := by simpa using card_le_univ s
 constructor
 · rw [hp]
   have hh : (s.card:ℝ)≤2 := by exact_mod_cast hc
   norm_num only [Delta_eq,mul_one]
   linarith [hh]
 · norm_num [Delta_eq,sigma_eq]

end PMFermionConstants.TierTwoGap
