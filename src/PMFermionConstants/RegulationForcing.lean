import PMFermionConstants.SupportDimension
import PMElementaryParticles.Catalogue

/-!
# Regulation forces fresh support at its first eligible tier

SupportedDisplaceable is the named full first-order displacement admission;
TierPersistence restores all admitted displacements using parent, history
and current regulation. Label restoration reuses RegulatoryLabels, including
its missing-label witness. The independent held-count readout is explicit:
it is not a fourth coordinate of the existing scalar hop.

Together with SupportRule and ConeDimensionIdentification these premises
force FRESH support to be exactly the non-parent dimension-n layer. No
coordinate is allowed early, and it cannot be delayed past a tier that must
already restore it. Raw increments may retain old coordinates: only the paid
fresh representation is unique. Physical admission of this forcing model,
its parent, surface and clock identifications remain named inputs.

**Superseded in part.** The chi layer used here as the isolated tier-2
increment is the defect boundary, which `BoundaryInterface` assigns to
Subsystem C. So the tier-2 and termination results below no longer describe
Subsystem A (`TierTwoGap`, `SubsystemAudit`). The generation count is an
upstream input (KA `GenerationClock`), not derived here (`CoefficientPremises`).
-/
noncomputable section
namespace PMFermionConstants.RegulationForcing
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open SupportDimension
open PMConstants.RegulatoryLabels

/-- Admitted displacement support, independent of a proposed regulator. -/
def eligible (dim : Invariant → ℕ) (held : ℕ → ℕ) (n : ℕ) : Finset Coordinate :=
 univ.filter fun c => dim (kind c)≤held n

/-- [Named premise] Every geometrically supported coordinate can suffer an
independent first-order displacement. This does not follow from a count. -/
def SupportedDisplaceable (dim : Invariant → ℕ) (held : ℕ → ℕ) (admitted : Increment) : Prop :=
 ∀ n,eligible dim held n⊆admitted n

def labelRegulation (paid : Finset Coordinate) : Finset Label :=
 univ.filter fun c => Sum.inr c∈paid

/-- Reset the independent unit readout and use the CANONICAL scalar hop
regulation/deviation on its label part. No second scalar hop is defined. -/
def Restores (paid admitted : Finset Coordinate) : Prop :=
 ∀ delta : Coordinate → ℝ,(∀ c,c∉admitted → delta c=0) →
 (if Sum.inl ()∈paid then 0 else delta (Sum.inl ()))=0 ∧
 ∀ hop,deviation (regulate (labelRegulation paid) (fun l => delta (Sum.inr l))) hop=0

theorem restores_iff_coverage (paid admitted : Finset Coordinate) :
 Restores paid admitted ↔ admitted⊆paid := by
 constructor
 · intro h c hc
   by_contra hn
   let delta : Coordinate → ℝ := fun x => if x=c then 1 else 0
   have hd : ∀ x,x∉admitted → delta x=0 := by
     intro x hx
     have hne : x≠c := fun he => hx (he ▸ hc)
     simp [delta,hne]
   have hh := h delta hd
   rcases c with u | l
   · cases u
     simpa [delta,hn] using hh.1
   · have hl : l∉labelRegulation paid := by simpa [labelRegulation] using hn
     have he := hh.2 (hopThrough l)
     have hp : (fun x : Label => delta (Sum.inr x))=(fun x => if x=l then 1 else 0) := by
       funext x; simp [delta]
     rw [hp,missing_label_fails _ _ hl] at he
     norm_num at he
 · intro h delta hd
   have hz (c : Coordinate) : (if c∈paid then 0 else delta c)=0 := by
     by_cases hp : c∈paid
     · simp [hp]
     · have hn : c∉admitted := fun hc => hp (h hc)
       simp [hp,hd c hn]
   refine ⟨hz _,?_⟩
   have hr : regulate (labelRegulation paid) (fun l => delta (Sum.inr l))=0 := by
     funext l
     simpa [regulate,labelRegulation] using hz (Sum.inr l)
   intro hop
   rw [hr]
   simp [deviation]

def covered (parent : Finset Coordinate) (increment : Increment) (n : ℕ) : Finset Coordinate :=
 parent∪history increment n∪increment n

/-- [Named premise] Every tier restores EVERY admitted first-order
 displacement; parent/history maintenance is already available to that tier. -/
def TierPersistence (parent : Finset Coordinate) (increment admitted : Increment) : Prop :=
 ∀ n,Restores (covered parent increment n) (admitted n)

theorem missing_tier_witness {parent : Finset Coordinate} {increment admitted : Increment}
 (n : ℕ) (x : Label) (ha : Sum.inr x∈admitted n) (hm : Sum.inr x∉covered parent increment n) :
 deviation (regulate (labelRegulation (covered parent increment n)) (fun y => if y=x then 1 else 0)) (hopThrough x)=1 ∧
 ¬TierPersistence parent increment admitted := by
 refine ⟨missing_label_fails _ _ (by simpa [labelRegulation] using hm),?_⟩
 intro h
 exact hm ((restores_iff_coverage _ _).1 (h n) ha)

/-- Exact fresh-set forcing. History is the existing nested union; repeated
old coordinates do not constitute new regulation or a second payment. -/
theorem forced_fresh {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 {parent : Finset Coordinate} {increment admitted : Increment}
 (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence parent increment admitted) (n : ℕ) :
 fresh parent increment n=univ.filter (fun c => dim (kind c)=n ∧ c∉parent) := by
 have cov (m : ℕ) : eligible dim held m⊆covered parent increment m :=
   fun c hc => (restores_iff_coverage _ _).1 (hp m) (ha m hc)
 have old (c : Coordinate) (hc : c∈history increment n) : dim (kind c)<n := by
   obtain ⟨m,hm,hc⟩ := mem_biUnion.1 hc
   have hb := (hs m c hc).1
   rw [hd m] at hb
   exact hb.trans_lt (mem_range.1 hm)
 ext c
 simp only [fresh,mem_sdiff,mem_union,not_or,mem_filter,mem_univ,true_and]
 constructor
 · rintro ⟨hc,hnp,hnh⟩
   have hle := (hs n c hc).1
   rw [hd n] at hle
   have hnot : ¬dim (kind c)<n := by
     intro hlt
     have he : c∈eligible dim held (dim (kind c)) := by simp [eligible,hd _]
     have hh := cov _ he
     rcases mem_union.1 hh with hold | hnow
     · rcases mem_union.1 hold with hpar | hist
       · exact hnp hpar
       · exact hnh (history_nested increment hlt.le hist)
     · exact hnh (mem_biUnion.2 ⟨_,mem_range.2 hlt,hnow⟩)
   exact ⟨by omega,hnp⟩
 · rintro ⟨hdim,hnp⟩
   have hnh : c∉history increment n := fun hc => by have := old c hc; omega
   have he : c∈eligible dim held n := by simp [eligible,hd n,hdim]
   have hh := cov n he
   have hn : c∈increment n := by
     rcases mem_union.1 hh with ho | hc
     · rcases mem_union.1 ho with hpar | hist
       · exact False.elim (hnp hpar)
       · exact False.elim (hnh hist)
     · exact hc
   exact ⟨hn,hnp,hnh⟩

theorem typing_unique {dim : Invariant → ℕ} (h : SupportTyping dim) : dim=geometricDimension := by
 funext i
 cases i
 · exact h.1
 · exact h.2.1
 · exact h.2.2.1
 · exact h.2.2.2

lemma dimension_layer (n : ℕ) :
 (univ.filter fun c : Coordinate => geometricDimension (kind c)=n ∧ c∉channels)=earliest n := by
 ext c
 rcases c with u | c
 · cases u
   by_cases h0 : n=0 <;> by_cases h1 : n=1 <;> by_cases h2 : n=2 <;>
     simp_all [earliest,kind,geometricDimension,unitCoordinates,channels,configurations,boundaries,
       LeadingMultiplicity.channelLabels,LeadingMultiplicity.wireLabels,LeadingMultiplicity.boundaryLabels]
   all_goals omega
 · rcases c with c | w | b <;>
     by_cases h0 : n=0 <;> by_cases h1 : n=1 <;> by_cases h2 : n=2 <;>
     simp_all [earliest,kind,geometricDimension,unitCoordinates,channels,configurations,boundaries,
       LeadingMultiplicity.channelLabels,LeadingMultiplicity.wireLabels,LeadingMultiplicity.boundaryLabels]
   all_goals omega

/-- Channels-parent identification is explicit in the theorem's parent.
This proves equality of FRESH representations, not of raw retained records. -/
theorem fresh_eq_earliest {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence channels increment admitted) (n : ℕ) :
 fresh channels increment n=earliest n := by
 have h := forced_fresh hd hs ha hp n
 rw [typing_unique ht,dimension_layer] at h
 exact h

theorem boundary_required_at_two {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence channels increment admitted) :
 (surface 2).isSome=true := by
 let c : Coordinate := Sum.inr (Sum.inr (Sum.inr (0 : Fin 2)))
 have hc : c∈earliest 2 := by decide +kernel
 rw [←fresh_eq_earliest ht hd hs ha hp] at hc
 exact ((hs 2 c (mem_sdiff.1 hc).1).2 rfl).1

theorem lepton_row {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence channels increment admitted) :
 (List.ofFn fun n : Fin 3 => k channels increment n)=[1,sigma,chi] := by
 have he : ∀ n,k channels increment n=(earliest n).card := by
   intro n; rw [k,fresh_eq_earliest ht hd hs ha hp]
 simp only [he]
 decide +kernel

theorem delayed_fails_persistence : ¬TierPersistence channels delayed (eligible geometricDimension id) := by
 apply (missing_tier_witness 1 (Sum.inr (Sum.inl (0 : Fin 5))) ?_ ?_).2
 · decide +kernel
 · decide +kernel

theorem lateBoundary_fails_persistence : ¬TierPersistence channels lateBoundary (eligible geometricDimension id) := by
 apply (missing_tier_witness 2 (Sum.inr (Sum.inr (0 : Fin 2))) ?_ ?_).2
 · decide +kernel
 · decide +kernel

end PMFermionConstants.RegulationForcing
