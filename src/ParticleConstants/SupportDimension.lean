import ParticleConstants.LeadingMultiplicity
import ParticleConstants.SectorLedger
import E8Substrate.DerivedParameters
/-!
# Geometric support typing: exclusions are not occupation laws

DerivedParameters proves q=1, configDim(D,q)=(D-q)+2 and the spherical
boundary's Euler characteristic chi. The assignments of support dimensions
0/1/2 to held count/configuration/boundary are NAMED typing, not conclusions
from these cardinalities. RegulatoryLabels has no unit hop coordinate:
Coordinate adds one held-event baseline separately from its existing labels.

The named SupportRule says support dimension <= held-object dimension,
and a boundary invariant additionally needs a supplied closed surface.
It does NOT
force every allowed displacement, all values of a family, or its earliest
occupation. Even requiring one unit at zero, nesting, disjoint fresh support
and full eventual coverage, the examples (unit,sigma,chi) and
(unit,0,sigma+chi) both pass. A delayed boundary also passes at tier 3.
Thus uniqueness, electron/neutrino row equality and an end at tier 2 do
not follow from support dimension alone. No declared multiplicity is used.
-/
noncomputable section
namespace ParticleConstants.SupportDimension
open ParticleAction
open Finset E8Substrate E8Substrate.E8Values
open E8Constants.RegulatoryLabels E8Substrate.ImpedanceTerms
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

/-- Named clock reading: equality of actual clock maps, not an inferred
frequency or a proof of a new clock-coordinate price. -/
def ParentClockIdentification (sectorClock parentClock : ℕ → ℕ) : Prop := sectorClock=parentClock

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

/-- [Named support typing] Cardinalities alone supply no support dimension. -/
def SupportTyping (dimension : Invariant → ℕ) : Prop :=
 dimension .count=0 ∧ dimension .channel=0 ∧ dimension .configuration=1 ∧ dimension .boundary=2

/-- A witness for testing the named typing, not a derivation of physical
support from a register count. -/
def geometricDimension : Invariant → ℕ
 | .count | .channel => 0 | .configuration => 1 | .boundary => 2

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
level (ParticleAction `TierLedger`: tier 3 is interface saturation). -/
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

/-- Countermodels, not physical assignments selected by their counts. -/
def earliest : Increment := fun n =>
 if n=0 then unitCoordinates else if n=1 then configurations else if n=2 then boundaries else ∅
end ParticleConstants.SupportDimension
