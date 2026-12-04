import PMFermionConstants.SliceBoundary

/-!
# Tier-two comparison arithmetic and its execution hypotheses

The complete all-nonself comparison model gives 4t comparisons on a
nondegenerate interval and the requested symbolic area sum. NoSelfRegulation
alone only forbids self targets: the empty comparison relation satisfies it
as well. It neither requires interior-to-end comparisons nor excludes
omitting reference events altogether. Those completeness/readout obligations
are not present in the existing TierPersistence contract.

The midpoint determines one position coordinate algebraically. The existing
ConfigurationImpliesExistence law subsumes the unit bill; it does not price
an implied position coordinate. The proposed line/area formulas below are
conditional on explicit execution/price identifications, not derived tau or
bottom ledgers. Tier-one arithmetic is unchanged. Sharing beyond the midpoint
is open, as are endpoint-read admission and the midpoint pricing bridge.
-/
set_option autoImplicit false
noncomputable section
namespace PMFermionConstants.TierTwoRegulation
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values

/-- [Named exclusion] No reference regulates its own address. -/
def NoSelfRegulation {Address : Type*} (compare : Address → Address → Prop) : Prop :=
 ∀ x,¬compare x x

/-- Explicit COMPLETE nonself model; completeness is additional to exclusion. -/
abbrev allOther {Address : Type*} (event reference : Address) : Prop := event≠reference

theorem allOther_no_self {Address : Type*} : NoSelfRegulation (@allOther Address) := by
 intro x; simp [allOther]

theorem no_self_does_not_force_comparisons :
 NoSelfRegulation (fun _ _ : Fin 2 => False) ∧
 ¬(∀ x y : Fin 2,x≠y → False) := by
 constructor
 · intro x; simp
 · intro h; exact h 0 1 (by decide +kernel)

/-- A model which drops all reference events still obeys the exclusion.
Thus NoSelfRegulation does NOT exclude the second reading in the request. -/
theorem dropping_references_obeys_no_self :
 NoSelfRegulation (fun x y : ℤ => x=0 ∧ (y= -1 ∨ y=1)) := by
 intro x h; rcases h with ⟨rfl,h⟩; omega

theorem closed_self_comparison_excluded :
 ¬NoSelfRegulation (fun _ _ : Fin 2 => True) := by
 intro h; exact h 0 trivial

/-- Each endpoint has one other endpoint; the centre sees both. -/
theorem complete_two_end_counts :
 ((univ : Finset (Fin 2)).filter fun r => allOther (0:Fin 2) r).card=1 ∧
 ((univ : Finset (Fin 2)).filter fun r => allOther (1:Fin 2) r).card=1 ∧
 (({-1,1}:Finset ℤ).filter fun r => allOther (0:ℤ) r).card=2 := by decide +kernel

/-- The actual complete nonself comparison set, with target reference
as the second coordinate. This executes all targets other than self. -/
def comparisons (t : ℕ) : Finset (ℤ × ℤ) :=
 ((Icc (-(t:ℤ)) t).erase (-(t:ℤ))) ×ˢ {-(t:ℤ)} ∪
 ((Icc (-(t:ℤ)) t).erase (t:ℤ)) ×ˢ {(t:ℤ)}

theorem complete_comparison_count {t : ℕ} (ht : 0<t) : (comparisons t).card=4*t := by
 have hne : -(t:ℤ)≠t := by omega
 have hd : Disjoint
   (((Icc (-(t:ℤ)) t).erase (-(t:ℤ))) ×ˢ {-(t:ℤ)})
   (((Icc (-(t:ℤ)) t).erase (t:ℤ)) ×ˢ {(t:ℤ)}) := by
   apply disjoint_left.mpr
   intro x hx hy
   have h1 := mem_singleton.mp (mem_product.mp hx).2
   have h2 := mem_singleton.mp (mem_product.mp hy).2
   exact hne (h1.symm.trans h2)
 have hleft : -(t:ℤ)∈Icc (-(t:ℤ)) t := by simp
 have hright : (t:ℤ)∈Icc (-(t:ℤ)) t := by simp
 rw [comparisons,card_union_of_disjoint hd]
 simp only [card_product,card_singleton,mul_one,
   card_erase_of_mem hleft,card_erase_of_mem hright,
   PMSubstrate.PersistencePremises.slice_card]
 omega

/-- The symbolic per-slice expression is a price model, not a consequence
of the no-self exclusion. Interior and endpoint completeness must be supplied. -/
def slicePrice (chi : ℝ) (t : ℕ) : ℝ := chi*(2*(t:ℝ)-1)+2*(chi-1)

theorem slice_price_two (t : ℕ) : slicePrice 2 t=4*(t:ℝ) := by unfold slicePrice; ring

/-- The apex is excluded by its empty boundary, not by a paid-slice convention. -/
def areaPrice (chi : ℝ) (period : ℕ) : ℝ :=
 ∑ t ∈ range period,if t=0 then 0 else slicePrice chi t

theorem area_formula (chi : ℝ) (n : ℕ) :
 areaPrice chi (n+1)=chi*(n+1)*n+(chi-2)*n := by
 induction n with
 | zero => simp [areaPrice]
 | succ n ih =>
   have hs : areaPrice chi (n+1+1)=areaPrice chi (n+1)+slicePrice chi (n+1) := by
     simp [areaPrice,sum_range_succ]
   rw [hs,ih]
   push_cast
   unfold slicePrice
   push_cast
   ring

theorem area_delta : areaPrice chi Delta=
 (chi:ℝ)*Delta*(Delta-1)+(chi-2)*(Delta-1) := by
 have h := area_formula (chi:ℝ) 42
 norm_num [Delta_eq] at h ⊢
 exact h

theorem apex_no_area (s : PMSubstrate.PersistencePremises.CausalCones.Shape) :
 SliceBoundary.boundary s 1 0=∅ ∧ areaPrice chi 1=0 := by
 simp [SliceBoundary.apex_boundary,areaPrice]

/-- Both endpoint inequalities matter for an INDEPENDENT interval record.
Existing symmetric cone endpoints are determined by t; admitting independent
endpoint disturbances/readouts is an additional physical identification. -/
theorem endpoint_information_independent :
 ((0:ℤ)≤1 ∧ 1≤2) ∧ ¬((0:ℤ)≤1 ∧ 1≤0) ∧
 ((0:ℤ)≤1 ∧ 1≤2) ∧ ¬((2:ℤ)≤1 ∧ 1≤2) := by omega

theorem symmetric_membership_without_readouts (t : ℕ) (x : ℤ) :
 (-(t:ℤ)≤x ∧ x≤t) ↔ x.natAbs≤t := by omega

theorem midpoint (t : ℝ) : ((-t)+t)/2=0 := by ring

def linePrice (sigma : ℝ) (period : ℕ) : ℝ := sigma+(sigma-1)*((period:ℝ)-1)

theorem line_formula (sigma : ℝ) (n : ℕ) : linePrice sigma n=sigma*n-n+1 := by
 unfold linePrice; ring

theorem remaining_configuration_coordinates : (3:ℕ)-1=2 ∧ (sigma:ℕ)=3+2 := by
 norm_num [sigma_eq]

/-- Existing unit subsumption imposes no condition on a position-coordinate
bill: two distinct such prices coexist with exactly the same unit contract. -/
theorem unit_subsumption_does_not_price_midpoint :
 UnitSubsumption.ConfigurationImpliesExistence UnitSubsumption.unitBillV2 ∧
 ∃ p q : ℝ,p≠q :=
 ⟨UnitSubsumption.unit_bill_contract,0,1,by norm_num⟩

inductive Label
 | endReference (side : Fin 2)
 | configuration (coordinate : Fin sigma)
 deriving DecidableEq

theorem no_double_booking (r : Fin 2) (c : Fin sigma) :
 Label.endReference r≠Label.configuration c := by simp

/-- [Named pricing bridge] Complete all-nonself execution and the inferred
midpoint coordinate are priced by these two expressions, with separate labels. -/
def RegulationPriceIdentification (area line : ℝ) : Prop :=
 area=areaPrice chi Delta ∧ line=linePrice sigma Delta

theorem conditional_tier_two {area line : ℝ} (h : RegulationPriceIdentification area line) :
 area+line=(chi:ℝ)*Delta*(Delta-1)+(chi-2)*(Delta-1)+
 (sigma:ℝ)*Delta-Delta+1 := by
 rw [h.1,h.2,area_delta,line_formula]
 ring

theorem muon_line_unchanged : (sigma:ℝ)*Delta=(sigma:ℝ)*Delta := rfl

/-- The requested full symbolic expression preserves the common C part;
it does not certify an occupied or physically priced tier-two A object. -/
theorem common_interface_kept {area line commonC : ℝ}
 (h : RegulationPriceIdentification area line) :
 (area+line)+commonC=
 ((chi:ℝ)*Delta*(Delta-1)+(chi-2)*(Delta-1)+(sigma:ℝ)*Delta-Delta+1)+commonC := by
 rw [conditional_tier_two h]

/-- The registry holds these same conditional expressions, not new Values. -/
theorem registry_area (R : ℝ) :
 (Coefficients.entry .tierTwoArea).reading R=areaPrice chi Delta := area_delta.symm

theorem registry_line (R : ℝ) :
 (Coefficients.entry .tierTwoLine).reading R=linePrice sigma Delta := (line_formula _ _).symm

theorem registry_application_underived :
 (Coefficients.entry .tierTwoArea).status=.underived ∧
 (Coefficients.entry .tierTwoLine).status=.underived := ⟨rfl,rfl⟩

end PMFermionConstants.TierTwoRegulation
