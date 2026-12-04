import PMConstants.RegulatoryLabels
import PMConstants.ReferenceDirections
import PMFermionConstants.SectorMap
import PMFermionConstants.ColourRecord

/-!
# Multiplicity is an unfixed-displacement count, not a ledger target

RegulatoryLabels supplies first-order additive hop labels, not a map from a
held cone to those labels or from gauge partitions to parent-fixed labels.
ParentChannels is therefore named. ReferenceDirections proves its own
neutral-carrier stabilizer and three-dimensional displacement, not this map.

For parent P and admitted increment support S, k=(S\P).card. The restricted
restoration theorem proves exactly why these labels must be corrected. Nested
records pay their old coordinates once; inclusion-exclusion does not decide
which labels a new cone slice moves. Two assignments below exchange wire and
boundary increments, on the SAME cone nesting and SAME channel-fixed parent.
Both cover all residual labels and obey first-order restoration; their k
values differ. Neither is selected or matched to any particle table.

RecordEncoding.Axes is Fin 4 -> Q, a four-coordinate vector space. An axis count is not a hop-label displacement
count: the typed placement also separates internal axes from hop labels.
Named support maps may be type blind, tier dependent or constant. Explicit
countermodels show the colour/lepton and tier dependences are not fixed.
-/
noncomputable section
namespace PMFermionConstants.LeadingMultiplicity
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMConstants.RegulatoryLabels

/-- Tags, not a fitted multiplicity. -/
def channelLabels : Finset Label := univ.image (fun c : Fin 16 => Sum.inl c)
def wireLabels : Finset Label := univ.image (fun w : Fin 5 => Sum.inr (Sum.inl w))
def boundaryLabels : Finset Label := univ.image (fun b : Fin 2 => Sum.inr (Sum.inr b))

theorem coordinate_partition :
 channelLabels.card=nu ∧ wireLabels.card=sigma ∧ boundaryLabels.card=chi ∧
 Disjoint channelLabels wireLabels ∧ Disjoint channelLabels boundaryLabels ∧
 Disjoint wireLabels boundaryLabels ∧ channelLabels∪wireLabels∪boundaryLabels=univ := by
 decide +kernel

/-- [Named parent identification] Gauge channel counts and mapTerm do not
supply an action on RegulatoryLabels.Label, so they do not prove this. -/
def ParentChannels (parent : Finset Label) : Prop := parent=channelLabels

def multiplicity (parent increment : Finset Label) : ℕ := (increment\parent).card

/-- First-order deviations are admitted only on the supplied support.
One may not silently use all hop labels for an unspecified sector increment. -/
def Repairs (parent paid support : Finset Label) : Prop :=
 ∀ d : Label → ℝ,(∀ x,x∉support → d x=0) →
 ∀ hop,deviation (regulate (parent∪paid) d) hop=0

theorem repairs_iff (parent paid support : Finset Label) :
 Repairs parent paid support ↔ support⊆parent∪paid := by
 constructor
 · intro h x hx
   by_contra hn
   have hd : ∀ z,z∉support → (if z=x then (1:ℝ) else 0)=0 := by
     intro z hz
     split_ifs with he
     · subst z; exact False.elim (hz hx)
     · rfl
   have hh := h (fun z => if z=x then 1 else 0) hd (hopThrough x)
   rw [missing_label_fails (parent∪paid) x hn] at hh
   norm_num at hh
 · intro h d hd hop
   have hz : regulate (parent∪paid) d=0 := by
     funext x
     by_cases hx : x∈support
     · simp [regulate,h hx]
     · by_cases hp : x∈parent∪paid <;> simp [regulate,hp,hd x hx]
   rw [hz]
   simp [deviation]

theorem self_repairs (parent support : Finset Label) : Repairs parent support support :=
 (repairs_iff _ _ _).2 subset_union_right

theorem minimum_paid_labels {parent paid support : Finset Label}
 (h : Repairs parent paid support) : multiplicity parent support≤paid.card := by
 apply card_le_card
 intro x hx
 have hxs := mem_sdiff.1 hx
 have hh := (repairs_iff parent paid support).1 h hxs.1
 exact (mem_union.1 hh).resolve_left hxs.2

theorem residual_repairs (parent support : Finset Label) : Repairs parent (support\parent) support := by
 apply (repairs_iff _ _ _).2
 intro x hx
 by_cases hp : x∈parent
 · exact mem_union_left _ hp
 · exact mem_union_right _ (mem_sdiff.2 ⟨hx,hp⟩)

/-- Generic actual nesting/sharing, independent of any support assignment. -/
theorem nested_reference_cost {α : Type*} [DecidableEq α]
 (c : SectorMap.ReferenceCost α) (old new : Finset α) (h : old⊆new) :
 c.value (old∪new)=c.value old+c.value (new\old) ∧
 c.value (old∪new)=c.value old+c.value new-c.value (old∩new) := by
 constructor
 · rw [union_eq_right.2 h]
   have hu : old∪(new\old)=new := union_sdiff_of_subset h
   have hc := c.additive old (new\old) disjoint_sdiff
   rw [hu] at hc
   exact hc
 · exact LedgerSigns.union_cost c.value c.empty c.additive old new

/-- Which hop labels the increment moves is an application input. Neither
record type nor cone dimension determines this map in the existing tree. -/
inductive RecordKind | lepton | colour deriving DecidableEq
abbrev SupportAssignment := RecordKind → Fin 3 → Finset Label

/-- Countermodel choices: no selection of a physical wire/boundary map. -/
def wireThenBoundary : SupportAssignment := fun _ n =>
 if n=0 then ∅ else if n=1 then wireLabels else boundaryLabels

def boundaryThenWire : SupportAssignment := fun _ n =>
 if n=0 then ∅ else if n=1 then boundaryLabels else wireLabels

def prior (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) : Finset Label :=
 (univ.filter fun j : Fin 3 => j<n).biUnion (assignment kind)

def newMultiplicity (parent : Finset Label) (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) : ℕ :=
 multiplicity (parent∪prior assignment kind n) (assignment kind n)

def cumulative (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) : Finset Label :=
 (univ.filter fun j : Fin 3 => j≤n).biUnion (assignment kind)

theorem new_labels_repair (parent : Finset Label) (assignment : SupportAssignment)
 (kind : RecordKind) (n : Fin 3) :
 Repairs (parent∪prior assignment kind n)
   (assignment kind n\(parent∪prior assignment kind n)) (assignment kind n) := residual_repairs _ _

theorem nested_supports (assignment : SupportAssignment) (kind : RecordKind)
 {i j : Fin 3} (h : i≤j) : cumulative assignment kind i⊆cumulative assignment kind j := by
 intro x hx
 obtain ⟨n,hn,hx⟩ := mem_biUnion.1 hx
 exact mem_biUnion.2 ⟨n,mem_filter.2 ⟨mem_univ _,(mem_filter.1 hn).2.trans h⟩,hx⟩

/-- Both models displace all non-parent labels by the last increment, and
neither charges a coordinate on two increments. They have different k tables. -/
theorem two_consistent_assignments (kind : RecordKind) :
 (∀ n,Repairs channelLabels (wireThenBoundary kind n) (wireThenBoundary kind n)) ∧
 (∀ n,Repairs channelLabels (boundaryThenWire kind n) (boundaryThenWire kind n)) ∧
 cumulative wireThenBoundary kind 2=cumulative boundaryThenWire kind 2 ∧
 (List.ofFn fun n => newMultiplicity channelLabels wireThenBoundary kind n)=[0,sigma,chi] ∧
 (List.ofFn fun n => newMultiplicity channelLabels boundaryThenWire kind n)=[0,chi,sigma] ∧
 wireThenBoundary kind 1≠boundaryThenWire kind 1 := by
 refine ⟨fun n => self_repairs _ _,fun n => self_repairs _ _,?_⟩
 cases kind <;> decide +kernel

theorem countermodel_colour_not_constant :
 ¬∃ k : ℕ,∀ n : Fin 3,newMultiplicity channelLabels wireThenBoundary .colour n=k := by
 rintro ⟨k,h⟩
 have hn : newMultiplicity channelLabels wireThenBoundary .colour 1≠
   newMultiplicity channelLabels wireThenBoundary .colour 2 := by decide +kernel
 exact hn ((h 1).trans (h 2).symm)

/-- Four internal record axes are a different domain from hop coordinates. -/
theorem record_axes : Fintype.card (Fin 4)=D ∧ Module.finrank ℚ RecordEncoding.Axes=4 := by
 constructor
 · norm_num [D_eq]
 · simp [RecordEncoding.Axes]

theorem reference_colour_support :
 (univ.filter fun j : Fin 4 => RecordEncoding.colourSymmetric j≠0).card=3 := by
 decide +kernel

/-- A type-dependent countermodel, not a colour law. -/
def colourAlternative : SupportAssignment := fun kind => match kind with
 | .lepton => wireThenBoundary .lepton
 | .colour => boundaryThenWire .colour

theorem colour_not_forced :
 (List.ofFn fun n => newMultiplicity channelLabels wireThenBoundary .colour n)=[0,sigma,chi] ∧
 (List.ofFn fun n => newMultiplicity channelLabels colourAlternative .colour n)=[0,chi,sigma] ∧
 (∀ n,Repairs channelLabels (colourAlternative .colour n) (colourAlternative .colour n)) := by
 refine ⟨?_,?_,fun n => self_repairs _ _⟩ <;> decide +kernel

/-- Reusing the SAME coordinate identities at later nested tiers contributes
no new labels. A repeated nonzero multiplier needs another identity map. -/
theorem repeated_support_once :
 (List.ofFn fun n : Fin 3 => newMultiplicity channelLabels (fun _ _ => wireLabels) .colour n)=
 [sigma,0,0] := by decide +kernel

/-- The same channel-fixed parent also admits a wholly silent assignment.
Its zero table is another model, not a claimed physical lepton law. -/
theorem silent_assignment :
 (List.ofFn fun n : Fin 3 => newMultiplicity channelLabels (fun _ _ => ∅) .lepton n)=[0,0,0] := by
 decide +kernel

/-- Even with no sector-specific restriction, the template does not select
which labels the parent already fixes. Both can complete full restoration. -/
theorem parent_not_selected :
 channelLabels≠(∅ : Finset Label) ∧
 Repairs channelLabels (univ\channelLabels) univ ∧ Repairs ∅ univ univ := by
 refine ⟨by decide +kernel,residual_repairs _ _,?_⟩
 apply (repairs_iff _ _ _).2
 simp

/-- [Named action identification] Missing link between hop-coordinate
values and the existing electroweak reference action. No action is chosen. -/
def ParentReferenceIdentification (parent : Finset Label) (action : Label → ℝ × ℂ × ℝ) : Prop :=
 ∀ x,x∈parent ↔ PMConstants.ReferenceStabilizer.Fixes
   (PMConstants.ReferenceDirections.gen (action x).1 (action x).2.1 (action x).2.2)
   (PMConstants.ReferenceAnchor.lepton 0)

theorem parent_from_displacement {parent : Finset Label} {action : Label → ℝ × ℂ × ℝ}
 (h : ParentReferenceIdentification parent action) (x : Label) :
 x∈parent ↔ PMConstants.ReferenceDirections.displacement (action x).1 (action x).2.1 (action x).2.2=0 :=
 (h x).trans (PMConstants.ReferenceDirections.fixes_iff _ _ _)

/-- Existing reference facts constrain another space. Identifying those
three real moved directions with any hop support is still named. -/
theorem neutral_reference_displacement : Module.finrank ℝ (ℝ × ℂ)=3 :=
 PMConstants.ReferenceDirections.displacement_dim

end PMFermionConstants.LeadingMultiplicity
