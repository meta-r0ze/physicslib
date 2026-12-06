import PMFermionConstants.LeadingSlots
import PMSubstrate.DerivedParameters

/-!
# Geometric support typing: exclusions are not occupation laws

DerivedParameters proves q=1, configDim(D,q)=(D-q)+2 and the spherical
boundary's Euler characteristic chi. The assignments of support dimensions
0/1/2 to held count/configuration/boundary are NAMED typing, not conclusions
from these cardinalities. RegulatoryLabels has no unit hop coordinate:
Coordinate adds one held-event baseline separately from its existing labels.

The named SupportRule says support dimension <= held-object dimension,
and a boundary invariant additionally needs a supplied closed surface.
It excludes the old boundaryThenWire tier-1 assignment. But it does NOT
force every allowed displacement, all values of a family, or its earliest
occupation. Even requiring one unit at zero, nesting, disjoint fresh support
and full eventual coverage, the examples (unit,sigma,chi) and
(unit,0,sigma+chi) both pass. A delayed boundary also passes at tier 3.
Thus uniqueness, electron/neutrino row equality and an end at tier 2 do
not follow from support dimension alone. No declared multiplicity is used.
-/
noncomputable section
namespace PMFermionConstants.SupportDimension
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open PMConstants.RegulatoryLabels PMSubstrate.ImpedanceTerms
open LeadingMultiplicity

/-- Equalities from the existing signature and boundary postulates. -/
theorem geometric_values {q : Fin 5} {S : ClosedSurface}
 (hG : Derived.SignaturePostulate q) (hH : Derived.BoundaryPostulate S) :
 q.val=1 ∧ sigma=Derived.configDim D q.val ∧
 Derived.configDim D q.val=(D-q.val)+2 ∧ (chi:ℤ)=S.euler := by
 have hq := Derived.one_time hG
 have he := (Derived.boundary_sphere hH).2
 refine ⟨hq,?_,rfl,?_⟩
 · rw [hq]; norm_num [Derived.configDim,D_eq,sigma_eq]
 · rw [he,chi_eq]; norm_num

/-- Project the existing full forcing theorem, with all its original
geometric, economy, sector, clock, signature and boundary premises. -/
theorem forced_support_values {s : Vacuum.Substrate} {period : ℕ} {q : Fin 5} {S : ClosedSurface}
 (hg : Vacuum.Geometric s) (he : Vacuum.Economical s) (hs : Vacuum.SectorPostulates s)
 (hc : Vacuum.ClockPostulates s period) (hG : Derived.SignaturePostulate q) (hH : Derived.BoundaryPostulate S) :
 (Derived.derived s period q S).embeddingDimension=sigma ∧
 (Derived.derived s period q S).eulerCharacteristic=chi := by
 rw [Derived.parameters_forced hg he hs hc hG hH]
 exact ⟨rfl,rfl⟩

/-- Same one-dimensional cone accounting, not a proof of a topological
support assignment or of which record displacements are occupied. -/
theorem cone_slice_accounting (shape : PersistencePremises.CausalCones.Shape) (period : ℕ) :
 (PersistencePremises.CausalCones.cone shape 1 period).card=
 ∑ t∈range period,(Icc (-(t:ℤ)) t).card :=
 (PersistencePremises.CausalCones.cone_one shape period).trans (PersistencePremises.causal_cone_card period).symm

theorem sphere_exactly_euler (S : ClosedSurface) :
 S.euler=2 ↔ S=.orientable 0 := euler_eq_two_iff S

/-- The canonical configuration count ALREADY removes one time direction. -/
theorem time_excluded {q : Fin 5} (hG : Derived.SignaturePostulate q) :
 q.val=1 ∧ Derived.configDim D q.val=(D-1)+2 := by
 have hq := Derived.one_time hG
 exact ⟨hq,by rw [hq]; rfl⟩

/-- Named clock reading: equality of actual clock maps, not an inferred
frequency or a proof of a new clock-coordinate price. -/
def ParentClockIdentification (sectorClock parentClock : ℕ → ℕ) : Prop := sectorClock=parentClock

theorem parent_clock_same (sectorClock parentClock : ℕ → ℕ)
 (h : ParentClockIdentification sectorClock parentClock) (tick : ℕ) :
 sectorClock tick=parentClock tick := congrFun h tick

inductive Invariant | count | channel | configuration | boundary deriving DecidableEq
abbrev Coordinate := Unit ⊕ Label

def kind : Coordinate → Invariant
 | .inl _ => .count
 | .inr (.inl _) => .channel
 | .inr (.inr (.inl _)) => .configuration
 | .inr (.inr (.inr _)) => .boundary

/-- A baseline held event is NOT an extra RegulatoryLabels hop coordinate. -/
def unitCoordinates : Finset Coordinate := {.inl ()}
def channels : Finset Coordinate := channelLabels.image Sum.inr
def configurations : Finset Coordinate := wireLabels.image Sum.inr
def boundaries : Finset Coordinate := boundaryLabels.image Sum.inr

theorem family_counts : unitCoordinates.card=1 ∧ configurations.card=sigma ∧ boundaries.card=chi := by
 decide +kernel

theorem unit_price : OccupancyCost.cost {events := 1}=1 := OccupancyCost.cost_oneEvent

/-- [Named support typing] Cardinalities alone supply no support dimension. -/
def SupportTyping (dimension : Invariant → ℕ) : Prop :=
 dimension .count=0 ∧ dimension .channel=0 ∧ dimension .configuration=1 ∧ dimension .boundary=2

/-- A witness for testing the named typing, not a derivation of physical
support from a register count. -/
def geometricDimension : Invariant → ℕ
 | .count | .channel => 0 | .configuration => 1 | .boundary => 2

theorem typing_witness : SupportTyping geometricDimension := by
 unfold SupportTyping
 decide +kernel

/-- **The support typing from the counts.** A count or a channel is a finite label: it takes no
region (a finite set has dimension 0). The configuration coordinates together span the
configuration space, whose dimension is `configDim D 1 = (D - 1) + 2` (`DerivedParameters.configDim`:
the spatial directions plus the two dimensions of the boundary surface), and there are `sigma` of
them (`family_counts`); so each spans one dimension. The boundary is the sphere (`boundary_sphere`),
dimension 2. So `SupportTyping` is forced, not chosen. -/
theorem support_typing_of_counts (dimension : Invariant → ℕ)
    (hlabel : dimension .count = 0 ∧ dimension .channel = 0)
    (hconf : configurations.card * dimension .configuration = Derived.configDim D 1)
    (hbdry : dimension .boundary = 2) : SupportTyping dimension := by
 have hcard : configurations.card = sigma := family_counts.2.1
 have hcd : Derived.configDim D 1 = sigma := by norm_num [Derived.configDim, D_eq, sigma_eq]
 rw [hcard, hcd] at hconf
 have h1 : sigma * dimension .configuration = sigma * 1 := by rw [hconf, mul_one]
 have hc : dimension .configuration = 1 :=
  Nat.eq_of_mul_eq_mul_left (by rw [sigma_eq]; norm_num) h1
 exact ⟨hlabel.1, hlabel.2, hc, hbdry⟩

abbrev Increment := ℕ → Finset Coordinate

/-- [Named support rule] A supplied surface is closed by its existing type.
No embedding of such a surface into a lattice cone is inferred. -/
def SupportRule (dimension : Invariant → ℕ) (heldDimension : ℕ → ℕ)
 (surface : ℕ → Option ClosedSurface) (increment : Increment) : Prop :=
 ∀ n c,c∈increment n → dimension (kind c)≤heldDimension n ∧
 (kind c=.boundary → (surface n).isSome=true ∧ 2≤heldDimension n)

/-- [Named cone-dimension identification] CausalCones counts points; it has
no topological-dimension or closed-surface realization attached to the set. -/
def ConeDimensionIdentification (heldDimension : ℕ → ℕ) : Prop := ∀ n,heldDimension n=n

/-- [Economy reading] A tier holds the least dimension that supports what it
regulates: no held dimension beyond the largest support dimension it needs. -/
def MinimalHeld (dimension : Invariant → ℕ) (heldDimension : ℕ → ℕ) (increment : Increment) : Prop :=
 ∀ n h,(∀ c∈increment n,dimension (kind c)≤h) → heldDimension n≤h

/-- **The held dimension is the support dimension of what the tier regulates.**
Under SupportRule and Economy minimality, a tier whose regulated coordinates reach
support dimension exactly `m` holds dimension `m`. So `ConeDimensionIdentification`
at tier `n` is the statement that tier `n` regulates a coordinate of support
dimension `n` and none higher; the open item is which coordinate type each
generation must regulate, not a cone rule. -/
theorem held_is_support_dimension {dimension : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option ClosedSurface} {increment : Increment}
 (hs : SupportRule dimension held surface increment) (hm : MinimalHeld dimension held increment)
 {n m : ℕ} (htop : ∃ c∈increment n,dimension (kind c)=m)
 (hbound : ∀ c∈increment n,dimension (kind c)≤m) : held n=m := by
 obtain ⟨c,hc,hd⟩ := htop
 refine le_antisymm (hm n m hbound) ?_
 rw [← hd]
 exact (hs n c hc).1

/-- With the support typing, three coordinate types have support dimensions
0, 1 and 2 (count/channel, configuration, boundary); no type has dimension 3. So a
tier above the boundary tier has no coordinate type to regulate: it is the budget
level (EP `TierLedger`: tier 3 is interface saturation). -/
theorem no_support_dimension_three {dimension : Invariant → ℕ} (ht : SupportTyping dimension) :
 ∀ i : Invariant,dimension i≤2 := by
 obtain ⟨h0,h1,h2,h3⟩ := ht
 intro i
 cases i <;> simp [h0,h1,h2,h3]

def history (increment : Increment) (n : ℕ) : Finset Coordinate :=
 (range n).biUnion increment

def fresh (parent : Finset Coordinate) (increment : Increment) (n : ℕ) : Finset Coordinate :=
 increment n\(parent∪history increment n)

def k (parent : Finset Coordinate) (increment : Increment) (n : ℕ) : ℕ :=
 (fresh parent increment n).card

theorem history_nested (increment : Increment) {i j : ℕ} (h : i≤j) :
 history increment i⊆history increment j := by
 intro c hc
 obtain ⟨n,hn,hc⟩ := mem_biUnion.1 hc
 exact mem_biUnion.2 ⟨n,mem_range.2 ((mem_range.1 hn).trans_le h),hc⟩

theorem chi_not_tier_one {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option ClosedSurface} {increment : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held)
 (hr : SupportRule dim held surface increment) {c : Coordinate} (hc : kind c=.boundary) :
 c∉increment 1 := by
 intro hm
 have hh := (hr 1 c hm).1
 rw [hc,ht.2.2.2,hd 1] at hh
 omega

/-- The old swapped example is ruled out, irrespective of any surface choice. -/
theorem swapped_violates (surface : ℕ → Option ClosedSurface) :
 ¬SupportRule geometricDimension id surface
   (fun n => (boundaryThenWire .lepton ⟨n%3,Nat.mod_lt _ (by norm_num)⟩).image Sum.inr) := by
 intro h
 have hc : Sum.inr (Sum.inr (Sum.inr (0 : Fin 2)))∈
   (boundaryThenWire .lepton 1).image (Sum.inr : Label → Coordinate) := by decide +kernel
 have hh := (h 1 _ hc).1
 norm_num [geometricDimension,kind] at hh

/-- Countermodels, not physical assignments selected by their counts. -/
def earliest : Increment := fun n =>
 if n=0 then unitCoordinates else if n=1 then configurations else if n=2 then boundaries else ∅
def delayed : Increment := fun n =>
 if n=0 then unitCoordinates else if n=2 then configurations∪boundaries else ∅
def lateBoundary : Increment := fun n =>
 if n=0 then unitCoordinates else if n=1 then configurations else if n=3 then boundaries else ∅

def testSurface (n : ℕ) : Option ClosedSurface := if 2≤n then some (.orientable 0) else none

lemma family_dimension {c : Coordinate} :
 (c∈unitCoordinates → geometricDimension (kind c)=0) ∧
 (c∈configurations → geometricDimension (kind c)=1) ∧
 (c∈boundaries → kind c=.boundary) := by
 rcases c with u | c
 · cases u; simp [unitCoordinates,configurations,boundaries,wireLabels,boundaryLabels,kind,geometricDimension]
 · rcases c with c | w | b <;>
     simp [unitCoordinates,configurations,boundaries,wireLabels,boundaryLabels,kind,geometricDimension]

theorem examples_obey_support :
 SupportRule geometricDimension id testSurface earliest ∧
 SupportRule geometricDimension id testSurface delayed ∧
 SupportRule geometricDimension id testSurface lateBoundary := by
 have h (c : Coordinate) := family_dimension (c := c)
 constructor
 · intro n c hc
   simp only [earliest] at hc
   split_ifs at hc with h0 h1 h2
   · subst n; rcases c with u | c <;> simp_all [unitCoordinates,kind,geometricDimension]
   · subst n; rcases c with u | c
     · simp [configurations,wireLabels] at hc
     · rcases c with c | w | b <;> simp_all [configurations,wireLabels,kind,geometricDimension]
   · subst n; have hk := (h c).2.2 hc
     simp [hk,geometricDimension,testSurface]
   · simp at hc
 · constructor
   · intro n c hc
     simp only [delayed] at hc
     split_ifs at hc with h0 h2
     · subst n; rcases c with u | c <;> simp_all [unitCoordinates,kind,geometricDimension]
     · subst n; rcases mem_union.1 hc with hw | hb
       · rcases c with u | c
         · simp [configurations,wireLabels] at hw
         · rcases c with c | w | b <;> simp_all [configurations,wireLabels,kind,geometricDimension]
       · have hk := (h c).2.2 hb
         simp [hk,geometricDimension,testSurface]
     · simp at hc
   · intro n c hc
     simp only [lateBoundary] at hc
     split_ifs at hc with h0 h1 h3
     · subst n; rcases c with u | c <;> simp_all [unitCoordinates,kind,geometricDimension]
     · subst n; rcases c with u | c
       · simp [configurations,wireLabels] at hc
       · rcases c with c | w | b <;> simp_all [configurations,wireLabels,kind,geometricDimension]
     · subst n; have hk := (h c).2.2 hc
       simp [hk,geometricDimension,testSurface]
     · simp at hc

theorem support_not_unique :
 earliest 0=unitCoordinates ∧ delayed 0=unitCoordinates ∧
 history earliest 3=history delayed 3 ∧
 (List.ofFn fun n : Fin 3 => k channels earliest n)=[1,sigma,chi] ∧
 (List.ofFn fun n : Fin 3 => k channels delayed n)=[1,0,sigma+chi] ∧
 earliest 1≠delayed 1 := by
 refine ⟨rfl,rfl,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Even adding a unit origin and identical final support does not make the
row unique under the proposed upper-bound rule. -/
theorem uniqueness_refuted : ¬∀ a b : Increment,
 SupportRule geometricDimension id testSurface a → SupportRule geometricDimension id testSurface b →
 a 0=unitCoordinates → b 0=unitCoordinates → history a 3=history b 3 →
 ∀ n : Fin 3,k channels a n=k channels b n := by
 intro h
 have hr := h earliest delayed examples_obey_support.1 examples_obey_support.2.1
   rfl rfl support_not_unique.2.2.1 1
 have hn : k channels earliest 1≠k channels delayed 1 := by decide +kernel
 exact hn hr

theorem not_forced_end_at_two : k channels lateBoundary 3=chi ∧ 0<k channels lateBoundary 3 := by
 decide +kernel

end PMFermionConstants.SupportDimension
